#!/usr/bin/env python3
"""Fault-injection negative test suite for verify.py (optimization-safe under python3 -B -O).

Each test injects a single specific mathematical, formalization, or log fault into an
isolated temporary copy of the bundle and verifies that verify.py rejects it with the
exact expected `[GATE:<name>]` error message.
"""
from __future__ import annotations

import json
import pathlib
import shutil
import sys
import tempfile

import verify

ROOT = pathlib.Path(__file__).resolve().parent


def expect_gate_failure(name: str, expected_gate: str, expected_substr: str, fn) -> None:
    try:
        fn()
    except verify.GateError as exc:
        msg = str(exc)
        if exc.gate != expected_gate:
            raise SystemExit(
                f"NEGATIVE TEST FAILED ({name}): expected gate '{expected_gate}', got '{exc.gate}': {msg}"
            )
        if expected_substr not in msg:
            raise SystemExit(
                f"NEGATIVE TEST FAILED ({name}): expected '{expected_substr}' in '{msg}'"
            )
        print(f"  [REJECTED AS EXPECTED] {name} -> {msg}")
        return
    raise SystemExit(f"NEGATIVE TEST FAILED ({name}): fault was NOT rejected!")


def clone_bundle(dst: pathlib.Path) -> None:
    for sub in ["lean", "logs", "cpp"]:
        shutil.copytree(ROOT / sub, dst / sub)
    shutil.copy2(ROOT / "THEOREM_MAP.json", dst / "THEOREM_MAP.json")


def main() -> int:
    print("Running 17 fault-injection negative tests against verify.py ...")
    with tempfile.TemporaryDirectory(prefix="riesz_neg_") as td:
        base = pathlib.Path(td)

        # 1. Inject `sorry` into a Lean file
        d1 = base / "t1"
        clone_bundle(d1)
        (d1 / "lean/RieszContinuousS/HalfLine40.lean").write_text(
            (d1 / "lean/RieszContinuousS/HalfLine40.lean").read_text() + "\ntheorem bad : False := by sorry\n"
        )
        expect_gate_failure("inject_sorry", "lean_static_audit", "disallowed token 'sorry'",
                            lambda: verify.check_lean_static_audit(d1))

        # 2. Inject `native_decide` into a Lean file
        d2 = base / "t2"
        clone_bundle(d2)
        (d2 / "lean/RieszContinuousS/FastOpsCont.lean").write_text(
            (d2 / "lean/RieszContinuousS/FastOpsCont.lean").read_text() + "\ntheorem bad2 : true = true := by native_decide\n"
        )
        expect_gate_failure("inject_native_decide", "lean_static_audit", "disallowed token 'native_decide'",
                            lambda: verify.check_lean_static_audit(d2))

        # 3. Inject custom `axiom` into a Lean file
        d3 = base / "t3"
        clone_bundle(d3)
        (d3 / "lean/RieszContinuousS/HalfLine40Scalar.lean").write_text(
            (d3 / "lean/RieszContinuousS/HalfLine40Scalar.lean").read_text() + "\naxiom cheat : False\n"
        )
        expect_gate_failure("inject_custom_axiom", "lean_static_audit", "disallowed token 'axiom'",
                            lambda: verify.check_lean_static_audit(d3))

        # 4. Corrupt KernelRfl.lean with addDeclWithoutChecking
        d4 = base / "t4"
        clone_bundle(d4)
        kr = d4 / "lean/RieszContinuousS/KernelRfl.lean"
        kr.write_text(kr.read_text().replace("addDecl", "addDeclWithoutChecking"))
        expect_gate_failure("corrupt_kernel_rfl", "lean_static_audit", "addDeclWithoutChecking",
                            lambda: verify.check_lean_static_audit(d4))

        # 5. Inject disallowed axiom into logs/lean_clean_audit.log
        d5 = base / "t5"
        clone_bundle(d5)
        al = d5 / "logs/lean_clean_audit.log"
        al.write_text(al.read_text().replace("Quot.sound]", "Quot.sound, Lean.ofReduceBool]", 1))
        expect_gate_failure("disallowed_axiom_in_receipt", "lean_static_audit", "Disallowed axiom 'Lean.ofReduceBool'",
                            lambda: verify.check_lean_static_audit(d5))

        # 6. Inject OPEN=1 into [15+25/512, 16] log
        d6 = base / "t6"
        clone_bundle(d6)
        lg6 = d6 / "logs/interval_15_to_16.log"
        lg6.write_text(lg6.read_text().replace("OPEN=0", "OPEN=1"))
        expect_gate_failure("nonzero_open_bridge", "joint8d_logs", "Nonzero OPEN=1",
                            lambda: verify.check_joint8d_logs(d6))

        # 7. Introduce a coverage gap in [16, 40] chain
        d7 = base / "t7"
        clone_bundle(d7)
        lg7 = d7 / "logs/intervals_16_to_40.log"
        lg7.write_text(lg7.read_text().replace("RESULT [18.000000000, 20.000000000]", "RESULT [18.000000000, 19.500000000]"))
        expect_gate_failure("coverage_gap_16_to_40", "joint8d_logs", "Coverage gap",
                            lambda: verify.check_joint8d_logs(d7))

        # 8. Corrupt adversarial test to OPEN=0
        d8 = base / "t8"
        clone_bundle(d8)
        lg8 = d8 / "logs/adversarial_tests.log"
        lg8.write_text(lg8.read_text().replace("OPEN=352", "OPEN=0"))
        expect_gate_failure("adversarial_false_closure", "joint8d_logs", "Adversarial control failed",
                            lambda: verify.check_joint8d_logs(d8))

        # 9. Non-existent Lean declaration in THEOREM_MAP.json
        d9 = base / "t9"
        clone_bundle(d9)
        tm = json.loads((d9 / "THEOREM_MAP.json").read_text())
        tm["theorems"][0]["lean_declarations"][0]["name"] = "RieszContinuousS.HalfLine40.nonexistent_thm"
        (d9 / "THEOREM_MAP.json").write_text(json.dumps(tm))
        expect_gate_failure("nonexistent_theorem_map_decl", "theorem_map", "not found in",
                            lambda: verify.check_theorem_map(d9))

        # 10. Invalid universal ceiling constant (5.39 < M_20(17/200) = 5.4067)
        expect_gate_failure("broken_halfline_ceiling", "halfline_constants", "not < 5.39",
                            lambda: verify.check_halfline_constants(ceiling_override=5.39))

        # 11. Corrupt v4 box Hessian/derivs Arb log with a violation
        d11 = base / "t11"
        clone_bundle(d11)
        arbh = d11 / "logs/arb_check.log"
        arbh.write_text(arbh.read_text().replace("160000 scalar checks (0 skipped), VIOLATIONS=0",
                                                 "160000 scalar checks (0 skipped), VIOLATIONS=1"))
        expect_gate_failure("corrupt_arb_hessian_violation", "arb_log", "v4 Hessian/derivs Arb",
                            lambda: verify.check_arb_log(d11))

        # 12. Delete a required Lean file
        d12 = base / "t12"
        clone_bundle(d12)
        (d12 / "lean/RieszContinuousS/HalfLine40.lean").unlink()
        expect_gate_failure("missing_lean_file", "lean_static_audit", "Expected 45 .lean files",
                            lambda: verify.check_lean_static_audit(d12))

        # 13. Corrupt a hex constant in cpp/rigorous_iv.hpp
        d13 = base / "t13"
        clone_bundle(d13)
        hdr = d13 / "cpp/rigorous_iv.hpp"
        hdr.write_text(hdr.read_text().replace("0x1.5555555555555p-2", "0x1.5555555555559p-2", 1))
        expect_gate_failure("corrupt_cpp_hex_const", "cpp_hex_constants", "does not enclose 1/3",
                            lambda: verify.check_cpp_hex_constants(d13))

        # 14. Corrupt logs/arb_check.log with a violation
        d14 = base / "t14"
        clone_bundle(d14)
        arbl = d14 / "logs/arb_check.log"
        arbl.write_text(arbl.read_text().replace("VIOLATIONS=0", "VIOLATIONS=1", 1))
        expect_gate_failure("corrupt_arb_log", "arb_log", "Elementary Arb violations=1",
                            lambda: verify.check_arb_log(d14))

        # 15. Inject OPEN=1 into Clang 22.1.8 bridge replay log
        d15 = base / "t15"
        clone_bundle(d15)
        clg = d15 / "logs/crosscheck_clang22.log"
        clg.write_text(clg.read_text().replace("OPEN=0", "OPEN=1", 1))
        expect_gate_failure("corrupt_clang22_open", "independent_replays", "Nonzero OPEN=1",
                            lambda: verify.check_independent_replays(d15))

        # 16. Inject VIOLATIONS=1 into 200-bit Arb [15+25/512, 16] replay log
        d16 = base / "t16"
        clone_bundle(d16)
        rlog = d16 / "logs/arb_replay_15_to_16.log"
        rlog.write_text(rlog.read_text().replace("VIOLATIONS=0", "VIOLATIONS=1", 1))
        expect_gate_failure("corrupt_arb_replay_violation", "independent_replays", "Arb replay violations=1",
                            lambda: verify.check_independent_replays(d16))

        # 17. Corrupt Schwartz Lemma 7.9 discrepancy test with false small bound (-1e-5)
        expect_gate_failure("broken_schwartz_lemma79_bound", "schwartz_lemma79_audit", "confirming printed eq. 99 discrepancy",
                            lambda: verify.check_schwartz_lemma79_audit(claimed_bound=-1e-5))

    print("ALL 17/17 FAULT-INJECTION NEGATIVE TESTS REJECTED WITH EXACT EXPECTED GATES.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
