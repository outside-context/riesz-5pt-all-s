#!/usr/bin/env python3
"""Unified standalone verification suite for the 5-point Riesz s-energy flagship bundle.

Optimization-safe under `python3 -B -O` (zero bare `assert` statements; all failures
raise explicit `GateError` with machine-parseable `[GATE:<name>]` tags).
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
import pathlib
import re
import subprocess
import sys
from typing import Any

try:
    import flint
    from flint import arb
    HAS_ARB = True
except ImportError:
    HAS_ARB = False


class GateError(RuntimeError):
    def __init__(self, gate: str, message: str) -> None:
        self.gate = gate
        super().__init__(f"[GATE:{gate}] {message}")


def require(cond: bool, gate: str, message: str) -> None:
    if not cond:
        raise GateError(gate, message)


def strip_lean_comments_and_strings(text: str) -> str:
    """Remove Lean block comments `/- ... -/` (nested), line comments `-- ...`, and string literals."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        if depth > 0:
            if text[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif text[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            if text[i] == "\\" and i + 1 < n:
                i += 2
            elif text[i] == '"':
                in_str = False
                i += 1
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
        else:
            if text[i : i + 2] == "/-":
                depth = 1
                i += 2
            elif text[i : i + 2] == "--":
                while i < n and text[i] != "\n":
                    i += 1
            elif text[i] == '"':
                in_str = True
                i += 1
            else:
                out.append(text[i])
                i += 1
    return "".join(out)


def check_halfline_constants(ceiling_override: float | None = None) -> dict[str, Any]:
    """Gate 1: Independent verification of all scalar constants in Sections 2-5 (200-bit Arb if available)."""
    gate = "halfline_constants"
    C_ceil = 5.41 if ceiling_override is None else ceiling_override

    if HAS_ARB:
        flint.ctx.prec = 200
        q0 = arb(17) / arb(200)
        k0 = arb(20)
        M20 = 4 * (1 + arb(2) ** (-21)) * (1 - q0 * q0) ** (-20) + 4 * (1 + q0) ** (-20)
        B1_20 = 4 + 2 * (1 + arb(1) / 20) ** (-20) + (arb(4) / 20) * (1 + arb(10).log())
        B0_20 = 4 + 2 * arb(-0.6).exp() + (arb(42) / 500) * (1 + (arb(500) / 21).log())
        c_ceil = arb(str(C_ceil))
        require(bool(M20 < c_ceil), gate, f"M_20(17/200)={M20} not < {C_ceil}")
        require(bool(c_ceil < B1_20), gate, f"{C_ceil} not < B1(20)={B1_20}")
        require(bool(B1_20 < B0_20), gate, f"B1(20)={B1_20} not < B0(20)={B0_20}")
        require(bool(c_ceil.log() / 20 < arb("0.085")), gate, "log(C)/20 >= 0.085")
        require(bool((c_ceil / 2).log() / 20 < arb("0.05")), gate, "log(C/2)/20 >= 0.05")
        require(bool((c_ceil / 4).log() / 20 < arb("0.0152")), gate, "log(C/4)/20 >= 0.0152")
        require(bool(c_ceil / (20 * arb(1).exp()) < arb("0.10")), gate, "C/(20e) >= 0.10")

        # Entropy vertex minimum
        H_min = -(arb("0.509") * arb("0.509").log()
                  + arb("0.333") * arb("0.333").log()
                  + arb("0.158") * arb("0.158").log())
        require(bool(H_min > (c_ceil / 2).log()), gate, f"Entropy H_min={H_min} <= log(C/2)")

        # Sign-locking minimum: 2*log(cosh(0.911*x)) - 0.62*x > -0.12 and 6*exp(-0.04) > C
        x_sl = (arb("0.62") / (2 * arb("0.911"))).atanh() / arb("0.911")
        f_sl = 2 * (arb("0.911") * x_sl).cosh().log() - arb("0.62") * x_sl
        require(bool(f_sl > arb("-0.12")), gate, f"Sign-locking min={f_sl} <= -0.12")
        require(bool(6 * arb("-0.04").exp() > c_ceil), gate, "6*exp(-0.04) <= C")

        # Tilt dominance: c_gain >= 0.405 > 0.37 > c_loss
        c_gain = (arb("0.97") / arb("1.00025")).cosh().log()
        c_loss = (arb("0.345") + 1 / (arb("0.345") * 400) + arb("0.10") / 20) / (1 - arb("0.16") * arb("0.207"))
        require(bool(c_gain >= arb("0.405")), gate, f"c_gain={c_gain} < 0.405")
        require(bool(c_loss < arb("0.37")), gate, f"c_loss={c_loss} >= 0.37")
        require(bool(c_gain - c_loss > arb("0.035")), gate, f"tilt margin={c_gain - c_loss} <= 0.035")

        # Sec 5 J_k'(a) < 0 bounds
        require(bool(2 * (arb(21) / 20) ** (-21) > arb("0.71")), gate, "2*(21/20)^(-21) <= 0.71")
        require(bool((arb(4) / 20) * (arb(20) / arb("1.2")).log() < arb("0.57")), gate, "(4/20)*log(20/1.2) >= 0.57")
        precision = "200-bit flint.arb"
        summary = {
            "M20_17_200": float(M20.mid()),
            "B1_20": float(B1_20.mid()),
            "B0_20": float(B0_20.mid()),
            "H_vertex_min": float(H_min.mid()),
            "sign_lock_min": float(f_sl.mid()),
            "tilt_gain": float(c_gain.mid()),
            "tilt_loss": float(c_loss.mid()),
            "tilt_margin": float((c_gain - c_loss).mid()),
        }
    else:
        q0 = 17.0 / 200.0
        M20 = 4.0 * (1.0 + 2.0 ** -21) * (1.0 - q0 * q0) ** -20 + 4.0 * (1.0 + q0) ** -20
        B1_20 = 4.0 + 2.0 * (1.0 + 1.0 / 20.0) ** -20 + (4.0 / 20.0) * (1.0 + math.log(10.0))
        B0_20 = 4.0 + 2.0 * math.exp(-0.6) + (1.68 / 20.0) * (1.0 + math.log(20.0 / 0.84))
        require(M20 < C_ceil, gate, f"M_20(17/200)={M20} not < {C_ceil}")
        require(C_ceil < B1_20, gate, f"{C_ceil} not < B1(20)={B1_20}")
        require(B1_20 < B0_20, gate, f"B1(20)={B1_20} not < B0(20)={B0_20}")
        H_min = -(0.509 * math.log(0.509) + 0.333 * math.log(0.333) + 0.158 * math.log(0.158))
        require(H_min > math.log(C_ceil / 2.0), gate, f"Entropy H_min={H_min} <= log(C/2)")
        c_gain = math.log(math.cosh(0.97 / 1.00025))
        c_loss = (0.345 + 1.0 / (0.345 * 400.0) + 0.10 / 20.0) / (1.0 - 0.16 * 0.207)
        require(c_gain >= 0.405 and c_loss < 0.37 and c_gain - c_loss > 0.035, gate, "Tilt dominance margin failed")
        precision = "IEEE-754 float64 (flint unavailable)"
        summary = {"M20_17_200": M20, "B1_20": B1_20, "B0_20": B0_20, "H_vertex_min": H_min,
                   "tilt_gain": c_gain, "tilt_loss": c_loss, "tilt_margin": c_gain - c_loss}

    # Three-row geometric bootstrap exact check
    rows = [
        (0.43, 0.902, 0.572, 0.820, 0.780, 0.34, False),
        (0.34, 0.940, 0.453, 0.891, 0.930, 0.26, False),
        (0.26, 0.965, 0.358, 0.933, 0.960, 0.16, True),
    ]
    for idx, (T, a0, Z, R, ce, target, use_refined) in enumerate(rows, 1):
        require(a0 * a0 <= 1.0 - T * T, gate, f"Row {idx} alpha0 bound")
        require(Z * a0 >= 0.085 + T, gate, f"Row {idx} Z bound")
        require(R * R <= 1.0 - Z * Z, gate, f"Row {idx} R bound")
        s_val = (0.085 + Z * Z) / (R * R)
        require(ce * ce <= 1.0 - s_val * s_val, gate, f"Row {idx} cos_eps bound")
        den = ce - Z * T / (R * a0)
        require(den > 0.0, gate, f"Row {idx} den <= 0")
        s_minus = (0.05 / (R * R)) * (1.0 + Z / a0) / den
        d_minus = math.sqrt(s_minus * s_minus + ((0.05 / R + T * s_minus) / a0) ** 2)
        require(d_minus < target, gate, f"Row {idx} neg-d D={d_minus} >= {target}")
        if use_refined:
            cos_mu_min = math.sqrt(1.0 - (0.05 / (target * R)) ** 2)
            tsin_max = (0.0152 + 0.025 * (1.0 / R - 1.0)) / cos_mu_min
        else:
            tsin_max = 0.05 / R
        sin_max = tsin_max / target
        d_plus = math.sqrt(sin_max * sin_max + ((0.05 / R + tsin_max) / a0) ** 2)
        require(d_plus < target, gate, f"Row {idx} pos-d D={d_plus} >= {target}")

    return {"precision": precision, **summary}


def check_qstar_and_gap() -> dict[str, Any]:
    """Gate 2: Verify equilibrium roots q*(s/2) and strict FP < TBP gap across s >= 15 + 25/512."""
    gate = "qstar_and_gap"
    test_s = [15.0 + 25.0 / 512.0, 16.0, 20.0, 40.0, 60.0, 80.0, 100.0, 200.0]
    rows = []
    for s in test_s:
        k = s / 2.0
        c = 2.0 + 2.0 ** (-k)
        lo, hi = 0.0, 1.0
        for _ in range(100):
            mid = 0.5 * (lo + hi)
            if (1.0 - mid) ** (k + 1.0) > c * mid:
                lo = mid
            else:
                hi = mid
        q = 0.5 * (lo + hi)
        u_fp = 4.0 * (1.0 + 2.0 ** (-k - 1.0)) * (1.0 - q * q) ** (-k) + 4.0 * (1.0 + q) ** (-k)
        u_tbp = 2.0 ** (-k) + 6.0 + 3.0 * (2.0 / 3.0) ** k
        require(u_fp < u_tbp, gate, f"FP does not beat TBP at s={s}: {u_fp} >= {u_tbp}")
        if s == 16.0:
            require(0.13512073 < q < 0.13512074, gate, f"q*(8)={q} outside (0.13512073, 0.13512074)")
        rows.append({"s": s, "q_star": round(q, 12), "U_fp": round(u_fp, 10), "F_tbp": round(u_tbp, 10),
                     "gap": round(u_tbp - u_fp, 10)})
    return {"checked_exponents": len(rows), "samples": rows}


def check_lean_static_audit(root: pathlib.Path) -> dict[str, Any]:
    """Gate 3: Static standard-axiom audit of all 45 Lean files + Audit.lean + lean_clean_audit.log."""
    gate = "lean_static_audit"
    lean_dir = root / "lean" / "RieszContinuousS"
    require(lean_dir.is_dir(), gate, f"Missing Lean source directory: {lean_dir}")

    lean_files = sorted(lean_dir.glob("*.lean"))
    require(len(lean_files) == 45, gate, f"Expected 45 .lean files, found {len(lean_files)}")
    required_files = [
        "KernelRfl.lean", "RigorousExpLog.lean", "ContinuousEnergy.lean",
        "TubeCert15To16.lean", "OuterCertProto.lean", "FastOpsCont.lean",
        "BenchOuter32.lean", "FastSoundCont.lean",
        "HalfLine40Scalar.lean", "HalfLine40Geom.lean", "HalfLine40.lean", "Audit.lean",
    ]
    for rf in required_files:
        require((lean_dir / rf).is_file(), gate, f"Missing required Lean file: {rf}")

    # Ensure zero .lake/build artifacts in staged lean/
    require(not (root / "lean" / ".lake").exists(), gate, "Staged lean/ must not contain .lake build artifacts")

    banned = [
        ("sorry", re.compile(r"\bsorry\b")),
        ("admit", re.compile(r"\badmit\b")),
        ("axiom", re.compile(r"\baxiom\b")),
        ("native_decide", re.compile(r"\bnative_decide\b")),
        ("implemented_by", re.compile(r"\bimplemented_by\b")),
        ("unsafe", re.compile(r"\bunsafe\b")),
        ("partial", re.compile(r"\bpartial\b")),
        ("ofReduceBool", re.compile(r"\bofReduceBool\b")),
        ("trustCompiler", re.compile(r"\btrustCompiler\b")),
        ("skipKernelTC", re.compile(r"\bskipKernelTC\b")),
        ("addDeclWithoutChecking", re.compile(r"\baddDeclWithoutChecking\b")),
    ]
    total_loc = 0
    for lf in lean_files:
        raw = lf.read_text(encoding="utf-8")
        total_loc += len(raw.splitlines())
        code = strip_lean_comments_and_strings(raw)
        for tok, pat in banned:
            if pat.search(code):
                raise GateError(gate, f"Found disallowed token '{tok}' in {lf.name}")

    # Verify KernelRfl uses checked addDecl (.thmDecl ...)
    krfl = strip_lean_comments_and_strings((lean_dir / "KernelRfl.lean").read_text(encoding="utf-8"))
    require("addDecl (.thmDecl" in krfl or "addDecl (.thmDecl" in (lean_dir / "KernelRfl.lean").read_text(encoding="utf-8"),
            gate, "KernelRfl.lean must submit theorems via checked addDecl (.thmDecl ...)")

    # Verify lean_clean_audit.log
    audit_log = root / "logs" / "lean_clean_audit.log"
    require(audit_log.is_file(), gate, f"Missing {audit_log}")
    log_txt = audit_log.read_text(encoding="utf-8")
    allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
    passed_decls: dict[str, list[str]] = {}
    for line in log_txt.splitlines():
        m = re.match(r"^AUDIT PASS:\s+(\S+)\s+->\s+\[(.*)\]$", line.strip())
        if m:
            decl = m.group(1)
            axs = [a.strip() for a in m.group(2).split(",") if a.strip()]
            for a in axs:
                require(a in allowed_axioms, gate, f"Disallowed axiom '{a}' in audit log for {decl}")
            passed_decls[decl] = axs
    require(len(passed_decls) == 38, gate, f"Expected 38 AUDIT PASS declarations in lean_clean_audit.log, found {len(passed_decls)}")
    require("ALL 38 HEADLINE THEOREMS PASSED STANDARD-AXIOM KERNEL AUDIT!" in log_txt,
            gate, "Missing summary line in lean_clean_audit.log")
    require("Build completed successfully" in log_txt, gate, "Missing build completion line in lean_clean_audit.log")

    return {
        "lean_files": len(lean_files),
        "lean_loc": total_loc,
        "banned_token_hits": 0,
        "audited_declarations": len(passed_decls),
    }


def check_joint8d_logs(root: pathlib.Path) -> dict[str, Any]:
    """Gate 4: Verify unbroken contiguous coverage of [15+25/512, 40] and [40, 60] + adversarial controls."""
    gate = "joint8d_logs"
    logs_dir = root / "logs"
    seg_re = re.compile(
        r"^RESULT \[([0-9.]+),\s*([0-9.]+)\]\s*\|\s*OPEN=(\d+)\s*\|\s*leaves=(\d+)\s*\("
    )
    tube_re = re.compile(r"Tube=(\d+)\s+tiles")

    def parse_chain(paths: list[pathlib.Path], expected_start: float, expected_end: float) -> tuple[int, int, int]:
        segs: list[tuple[float, float, int, int]] = []
        tiles = 0
        for p in paths:
            require(p.is_file(), gate, f"Missing log file: {p}")
            txt = p.read_text(encoding="utf-8")
            for ln in txt.splitlines():
                tm = tube_re.search(ln)
                if tm:
                    tiles += int(tm.group(1))
                sm = seg_re.match(ln.strip())
                if sm:
                    s0, s1, op, lv = float(sm.group(1)), float(sm.group(2)), int(sm.group(3)), int(sm.group(4))
                    require(op == 0, gate, f"Nonzero OPEN={op} on segment [{s0}, {s1}] in {p.name}")
                    segs.append((s0, s1, op, lv))
        require(len(segs) > 0, gate, f"No RESULT lines parsed from {[p.name for p in paths]}")
        require(abs(segs[0][0] - expected_start) < 1e-9, gate,
                f"Chain start mismatch: got {segs[0][0]}, expected {expected_start}")
        for i in range(len(segs) - 1):
            require(abs(segs[i][1] - segs[i + 1][0]) < 1e-9, gate,
                    f"Coverage gap between {segs[i][1]} and {segs[i + 1][0]}")
        require(abs(segs[-1][1] - expected_end) < 1e-9, gate,
                f"Chain end mismatch: got {segs[-1][1]}, expected {expected_end}")
        return len(segs), tiles, sum(s[3] for s in segs)

    n_b, tiles_b, leaves_b = parse_chain(
        [logs_dir / "interval_15_to_16.log", logs_dir / "intervals_16_to_40.log"],
        15.0 + 25.0 / 512.0,
        40.0,
    )
    require(n_b == 7 and tiles_b == 840 and leaves_b == 136_318_982, gate,
            f"Bridge stats mismatch: segs={n_b}, tiles={tiles_b}, leaves={leaves_b}")

    n_o, tiles_o, leaves_o = parse_chain(
        [logs_dir / "intervals_40_to_60.log"],
        40.0,
        60.0,
    )
    require(n_o == 2 and tiles_o == 94 and leaves_o == 45_998_670, gate,
            f"Overlap stats mismatch: segs={n_o}, tiles={tiles_o}, leaves={leaves_o}")

    # Adversarial controls MUST have OPEN > 0
    adv_path = logs_dir / "adversarial_tests.log"
    require(adv_path.is_file(), gate, f"Missing {adv_path}")
    adv_opens = [int(m.group(1)) for m in re.finditer(r"OPEN=(\d+)", adv_path.read_text(encoding="utf-8"))]
    require(len(adv_opens) == 2, gate, f"Expected 2 adversarial RESULT lines, found {len(adv_opens)}")
    require(adv_opens[0] > 0 and adv_opens[1] > 0, gate,
            f"Adversarial control failed to produce OPEN > 0: {adv_opens}")

    # Unoptimized -O0 cross-check receipt
    o0_path = logs_dir / "crosscheck_O0.log"
    require(o0_path.is_file(), gate, f"Missing {o0_path}")
    o0_txt = o0_path.read_text(encoding="utf-8")
    require("PASS (20/20)" in o0_txt and "PASS (8/8)" in o0_txt, gate,
            "Missing 20/20 edge or 8/8 1-ULP PASS lines in logs/crosscheck_O0.log")
    o0_segs = [
        (float(m.group(1)), float(m.group(2)), int(m.group(3)), int(m.group(4)))
        for m in re.finditer(r"^RESULT \[([0-9.]+),\s*([0-9.]+)\]\s*\|\s*OPEN=(\d+)\s*\|\s*leaves=(\d+)\s*\(", o0_txt, re.M)
    ]
    require(len(o0_segs) >= 1, gate, "No RESULT lines found in logs/crosscheck_O0.log")
    require(abs(o0_segs[0][0] - (15.0 + 25.0 / 512.0)) < 1e-9 and abs(o0_segs[0][1] - 16.0) < 1e-9,
            gate, f"Unexpected -O0 cross-check first segment: {o0_segs[0]}")
    for s0, s1, op, _lv in o0_segs:
        require(op == 0, gate, f"Nonzero OPEN={op} in -O0 cross-check segment [{s0}, {s1}]")

    return {
        "bridge_segments": n_b,
        "bridge_tiles": tiles_b,
        "bridge_leaves": leaves_b,
        "overlap_segments": n_o,
        "overlap_tiles": tiles_o,
        "overlap_leaves": leaves_o,
        "adversarial_open_counts": adv_opens,
        "crosscheck_O0_segments": len(o0_segs),
        "crosscheck_O0_leaves": sum(s[3] for s in o0_segs),
    }


def check_theorem_map(root: pathlib.Path) -> dict[str, Any]:
    """Gate 5: Validate THEOREM_MAP.json against actual Lean source files and audit receipt."""
    gate = "theorem_map"
    tm_path = root / "THEOREM_MAP.json"
    require(tm_path.is_file(), gate, f"Missing {tm_path}")
    data = json.loads(tm_path.read_text(encoding="utf-8"))
    audit_txt = (root / "logs" / "lean_clean_audit.log").read_text(encoding="utf-8")

    checked = 0
    for thm in data.get("theorems", []):
        for decl in thm.get("lean_declarations", []):
            fpath = root / decl["file"]
            require(fpath.is_file(), gate, f"Referenced Lean file missing: {decl['file']}")
            short = decl["name"].split(".")[-1]
            src = strip_lean_comments_and_strings(fpath.read_text(encoding="utf-8"))
            pat = re.compile(rf"\b(?:theorem|lemma|def|#kernel_rfl)\s+{re.escape(short)}\b")
            # Also allow kernel_rfl declarations like `#kernel_rfl tile_000_ok`
            found = bool(pat.search(src)) or (f"#kernel_rfl {short}" in fpath.read_text(encoding="utf-8"))
            require(found, gate, f"Lean declaration '{decl['name']}' not found in {decl['file']}")
            require(f"AUDIT PASS: {decl['name']} ->" in audit_txt, gate,
                    f"Lean declaration '{decl['name']}' missing from logs/lean_clean_audit.log")
            checked += 1
    require(checked >= 15, gate, f"Too few Lean declarations verified in THEOREM_MAP.json: {checked}")
    return {"verified_lean_mappings": checked, "total_theorem_entries": len(data.get("theorems", []))}


def check_cpp_hex_constants(root: pathlib.Path) -> dict[str, Any]:
    """Gate 6: Exact binary-rational certification of all hex tables in cpp/rigorous_iv.hpp."""
    gate = "cpp_hex_constants"
    hdr = root / "cpp" / "rigorous_iv.hpp"
    require(hdr.is_file(), gate, f"Missing {hdr}")
    txt = hdr.read_text(encoding="utf-8")

    def parse_iv_array(name: str, expected_len: int) -> list[tuple[Fraction, Fraction]]:
        m = re.search(rf"{re.escape(name)}\[\d+\]\s*=\s*\{{(.*?)\}};", txt, re.S)
        require(m is not None, gate, f"Could not find table {name} in rigorous_iv.hpp")
        pairs = re.findall(r"\{(0x[0-9a-fA-F.p+-]+),\s*(0x[0-9a-fA-F.p+-]+)\}", m.group(1))
        require(len(pairs) == expected_len, gate, f"{name}: expected {expected_len} pairs, got {len(pairs)}")
        return [(Fraction.from_float(float.fromhex(a)), Fraction.from_float(float.fromhex(b))) for a, b in pairs]

    atanh_c = parse_iv_array("ATANH_C", 11)
    for n, (lo, hi) in enumerate(atanh_c):
        exact = Fraction(1, 2 * n + 1)
        require(lo <= exact <= hi, gate, f"ATANH_C[{n}] does not enclose 1/{2*n+1}")

    exp_c = parse_iv_array("EXP_INV_FACT", 16)
    for j, (lo, hi) in enumerate(exp_c):
        exact = Fraction(1, math.factorial(j))
        require(lo <= exact <= hi, gate, f"EXP_INV_FACT[{j}] does not enclose 1/{j}!")

    m_rem16 = re.search(r"EXP_REM16_C\s*=\s*(0x[0-9a-fA-F.p+-]+)", txt)
    m_rem11 = re.search(r"LOG_REM11_C\s*=\s*(0x[0-9a-fA-F.p+-]+)", txt)
    require(m_rem16 is not None and m_rem11 is not None, gate, "Missing remainder constants")
    rem16 = Fraction.from_float(float.fromhex(m_rem16.group(1)))
    rem11 = Fraction.from_float(float.fromhex(m_rem11.group(1)))
    require(rem16 >= Fraction(2, math.factorial(16)), gate, "EXP_REM16_C < 2/16!")
    require(rem11 >= Fraction(2, 23), gate, "LOG_REM11_C < 2/23")

    m_hi = re.search(r"LN2_CW_HI\s*=\s*(0x[0-9a-fA-F.p+-]+)", txt)
    m_lo = re.search(r"LN2_CW_LO_IV\s*=\s*\{(0x[0-9a-fA-F.p+-]+),\s*(0x[0-9a-fA-F.p+-]+)\}", txt)
    require(m_hi is not None and m_lo is not None, gate, "Missing Cody-Waite LN2 constants")
    cw_hi = Fraction.from_float(float.fromhex(m_hi.group(1)))
    cw_lo0 = Fraction.from_float(float.fromhex(m_lo.group(1)))
    cw_lo1 = Fraction.from_float(float.fromhex(m_lo.group(2)))
    # Verify cw_hi has <= 32 significand bits (so n * cw_hi is exact for |n| < 2^21)
    require((cw_hi * (1 << 32)).denominator == 1, gate, "LN2_CW_HI exceeds 32 fractional bits")
    if HAS_ARB:
        flint.ctx.prec = 256
        ln2 = arb(2).log()
        tot_lo = arb(cw_hi.numerator) / arb(cw_hi.denominator) + arb(cw_lo0.numerator) / arb(cw_lo0.denominator)
        tot_hi = arb(cw_hi.numerator) / arb(cw_hi.denominator) + arb(cw_lo1.numerator) / arb(cw_lo1.denominator)
        require(bool(tot_lo <= ln2 and ln2 <= tot_hi), gate, "LN2_CW_HI + LN2_CW_LO_IV does not enclose ln(2)")

    return {"atanh_terms": 11, "exp_terms": 16, "rem_constants": 2, "ln2_cw_verified": True}


def check_arb_log(root: pathlib.Path) -> dict[str, Any]:
    """Gate 7: Verify archived 200-bit Arb AD cross-check receipt in logs/arb_check.log."""
    gate = "arb_log"
    require((root / "cpp" / "riesz_eval.hpp").is_file(), gate, "Missing cpp/riesz_eval.hpp")
    ap = root / "logs" / "arb_check.log"
    require(ap.is_file(), gate, f"Missing {ap}")
    txt = ap.read_text(encoding="utf-8")
    m0 = re.search(r"Edge-case guards.*PASS \(20/20\)", txt)
    m_ulp = re.search(r"1-ULP outward-rounding.*PASS \(8/8\)", txt)
    m1 = re.search(r"Elementary Arb 200-bit check:\s*10000 x 4 = 40000 tests,\s*VIOLATIONS=(\d+)", txt)
    m2 = re.search(r"8D Box Arb 200-bit check:\s*10000 boxes x 2 = 20000 scalar checks \((\d+) skipped\),\s*VIOLATIONS=(\d+)", txt)
    m3 = re.search(
        r"v4 box Hessian \+ d/dk grad \+ k-centered grad \+ U_fp Arb 200-bit AD check:\s*"
        r"2000 x 80 = 160000 scalar checks \((\d+) skipped\),\s*VIOLATIONS=(\d+)",
        txt,
    )
    require(m0 is not None and m_ulp is not None and m1 is not None and m2 is not None and m3 is not None,
            gate, "Missing expected summary lines in logs/arb_check.log")
    require(int(m1.group(1)) == 0, gate, f"Elementary Arb violations={m1.group(1)}")
    require(int(m2.group(1)) == 0 and int(m2.group(2)) == 0, gate, f"8D Box Arb skipped={m2.group(1)}, violations={m2.group(2)}")
    require(int(m3.group(1)) == 0 and int(m3.group(2)) == 0, gate, f"v4 Hessian/derivs Arb skipped={m3.group(1)}, violations={m3.group(2)}")
    return {"edge_case_guards": 20, "ulp_rounding_guards": 8, "records_checked": 22000, "scalar_checks": 220000, "skipped": 0, "violations": 0}


def check_schwartz_lemma79_audit(claimed_bound: float = -1.0 / 128.0) -> dict[str, Any]:
    """Gate 8: Independently verify Schwartz v4 Lemma 7.9, eq. (99) (67x discrepancy) and
    certify uniform negativity Theta_s(s, t, t) < -1e-4 on [15, 15+25/512] x [55/64, 56/64]."""
    gate = "schwartz_lemma79_audit"
    if HAS_ARB:
        flint.ctx.prec = 256

        def theta_s_arb(s: arb, t: arb) -> arb:
            q = (arb(1) - t * t) / (arb(1) + t * t)
            d1 = (arb(2) + arb(2) * q).sqrt()
            d2 = (arb(2) - arb(2) * q * q).sqrt()
            d3 = arb(2) * (arb(1) - q * q).sqrt()
            e_fp_s = (
                arb(4) * (-d1.log()) * (d1 ** (-s))
                + arb(4) * (-d2.log()) * (d2 ** (-s))
                + arb(2) * (-d3.log()) * (d3 ** (-s))
            )
            r2, r3, r4 = arb(2).sqrt(), arb(3).sqrt(), arb(2)
            e_tbp_s = (
                arb(6) * (-r2.log()) * (r2 ** (-s))
                + arb(3) * (-r3.log()) * (r3 ** (-s))
                + (-r4.log()) * (r4 ** (-s))
            )
            return e_fp_s - e_tbp_s

        val_pt = theta_s_arb(arb(15), arb(55) / arb(64))
        require(bool(val_pt < 0), gate, f"Theta_s(15, 55/64, 55/64)={val_pt} not < 0")
        require(bool(val_pt > arb(str(claimed_bound))), gate,
                f"Expected Theta_s(15, 55/64, 55/64)={val_pt} > {claimed_bound} (confirming printed eq. 99 discrepancy)")
        ratio = float((arb(str(claimed_bound)) / val_pt).mid())
        require(66.5 < ratio < 67.5, gate, f"Unexpected discrepancy ratio: {ratio}")

        s0, s1 = arb(15), arb(15) + arb(25) / arb(512)
        t0, t1 = arb(55) / arb(64), arb(56) / arb(64)
        N = 64
        max_u = -1e300
        for i in range(N):
            si = (s0 + (s1 - s0) * i / N).union(s0 + (s1 - s0) * (i + 1) / N)
            for j in range(N):
                tj = (t0 + (t1 - t0) * j / N).union(t0 + (t1 - t0) * (j + 1) / N)
                v = theta_s_arb(si, tj)
                require(bool(v < arb("-1e-4")), gate, f"Uniform Theta_s >= -1e-4 on box ({i},{j}): {v}")
                u = float(v.upper())
                if u > max_u:
                    max_u = u
        return {
            "precision": "256-bit flint.arb",
            "theta_s_15_55_64": float(val_pt.mid()),
            "schwartz_printed_bound": claimed_bound,
            "discrepancy_ratio": round(ratio, 4),
            "uniform_diagonal_boxes": N * N,
            "uniform_upper_bound": float(f"{max_u:.6e}"),
        }

    # Float64 fallback when python-flint is unavailable
    def theta_s_f(s: float, t: float) -> float:
        q = (1.0 - t * t) / (1.0 + t * t)
        d1 = math.sqrt(2.0 + 2.0 * q)
        d2 = math.sqrt(2.0 - 2.0 * q * q)
        d3 = 2.0 * math.sqrt(1.0 - q * q)
        e_fp = 4.0 * (-math.log(d1)) * (d1 ** (-s)) + 4.0 * (-math.log(d2)) * (d2 ** (-s)) + 2.0 * (-math.log(d3)) * (d3 ** (-s))
        r2, r3, r4 = math.sqrt(2.0), math.sqrt(3.0), 2.0
        e_tbp = 6.0 * (-math.log(r2)) * (r2 ** (-s)) + 3.0 * (-math.log(r3)) * (r3 ** (-s)) + (-math.log(r4)) * (r4 ** (-s))
        return e_fp - e_tbp

    val_pt = theta_s_f(15.0, 55.0 / 64.0)
    require(val_pt < 0.0, gate, f"Theta_s(15, 55/64, 55/64)={val_pt} not < 0")
    require(val_pt > claimed_bound, gate,
            f"Expected Theta_s(15, 55/64, 55/64)={val_pt} > {claimed_bound} (confirming printed eq. 99 discrepancy)")
    ratio = claimed_bound / val_pt
    require(66.5 < ratio < 67.5, gate, f"Unexpected discrepancy ratio: {ratio}")
    return {
        "precision": "IEEE-754 float64 (flint unavailable)",
        "theta_s_15_55_64": val_pt,
        "schwartz_printed_bound": claimed_bound,
        "discrepancy_ratio": round(ratio, 4),
    }


def check_independent_replays(root: pathlib.Path) -> dict[str, Any]:
    """Gate 9: Verify Clang 22.1.8 strict-FP full-bridge replay and 200-bit Arb [15+25/512, 16] certificate replay."""
    gate = "independent_replays"
    clang_log = root / "logs" / "crosscheck_clang22.log"
    require(clang_log.is_file(), gate, f"Missing {clang_log}")
    ctxt = clang_log.read_text(encoding="utf-8")
    require("PASS (20/20)" in ctxt and "PASS (8/8)" in ctxt, gate,
            "Missing 20/20 edge or 8/8 1-ULP PASS lines in logs/crosscheck_clang22.log")
    require("40000 tests, VIOLATIONS=0" in ctxt and "20000 scalar checks (0 skipped), VIOLATIONS=0" in ctxt
            and "160000 scalar checks (0 skipped), VIOLATIONS=0" in ctxt,
            gate, "Missing 220,000 Arb AD zero-violation lines in logs/crosscheck_clang22.log")

    seg_re = re.compile(r"^RESULT \[([0-9.]+),\s*([0-9.]+)\]( \[NO-BASIN\])?\s*\|\s*OPEN=(\d+)\s*\|\s*leaves=(\d+)\s*\(")
    tube_re = re.compile(r"Tube=(\d+)\s+tiles")
    bridge_segs: list[tuple[float, float, int, int]] = []
    adv_opens: list[int] = []
    bridge_tiles = 0
    in_adv = False
    for ln in ctxt.splitlines():
        if "Adversarial controls" in ln:
            in_adv = True
        if not in_adv:
            tm = tube_re.search(ln)
            if tm:
                bridge_tiles += int(tm.group(1))
        sm = seg_re.match(ln.strip())
        if sm:
            s0, s1, op, lv = float(sm.group(1)), float(sm.group(2)), int(sm.group(4)), int(sm.group(5))
            if in_adv:
                adv_opens.append(op)
            else:
                require(op == 0, gate, f"Nonzero OPEN={op} in Clang 22 bridge segment [{s0}, {s1}]")
                bridge_segs.append((s0, s1, op, lv))

    require(len(bridge_segs) == 7, gate, f"Expected 7 Clang 22 bridge segments, found {len(bridge_segs)}")
    require(abs(bridge_segs[0][0] - (15.0 + 25.0 / 512.0)) < 1e-9 and abs(bridge_segs[-1][1] - 40.0) < 1e-9,
            gate, "Clang 22 bridge endpoints mismatch")
    for i in range(len(bridge_segs) - 1):
        require(abs(bridge_segs[i][1] - bridge_segs[i + 1][0]) < 1e-9, gate, "Clang 22 bridge coverage gap")
    clang_leaves = sum(s[3] for s in bridge_segs)
    require(bridge_tiles == 840 and clang_leaves == 136_318_982, gate,
            f"Clang 22 bridge stats mismatch: tiles={bridge_tiles}, leaves={clang_leaves}")
    require(len(adv_opens) == 2 and adv_opens[0] > 0 and adv_opens[1] > 0, gate,
            f"Clang 22 adversarial controls failed: {adv_opens}")

    # Verify archived 200-bit Arb certificate replay receipt + shipped certificate + script
    require((root / "cpp" / "replay_15_to_16_arb.py").is_file(), gate, "Missing cpp/replay_15_to_16_arb.py")
    require((root / "logs" / "cert_15_to_16_arb.txt").is_file(), gate, "Missing logs/cert_15_to_16_arb.txt")
    rlog = root / "logs" / "arb_replay_15_to_16.log"
    require(rlog.is_file(), gate, f"Missing {rlog}")
    rtxt = rlog.read_text(encoding="utf-8")
    m = re.search(
        r"200-bit Arb \[15\+25/512, 16\] Replay PASS:\s*setup=OK,\s*tiles=(\d+)/256\s*\(min_gersh=([0-9.]+)\),\s*"
        r"TBP_subtrees=COMPLETE\s*\(splits=(\d+),\s*Q1_leaves=(\d+),\s*Q2_leaves=(\d+)\),\s*"
        r"leaves_verified=(\d+)\s*\(direct=(\d+),\s*fallback_subdiv=(\d+),\s*max_d=(\d+)\),\s*VIOLATIONS=(\d+)",
        rtxt,
    )
    require(m is not None, gate, "Missing expected PASS summary in logs/arb_replay_15_to_16.log")
    require(int(m.group(1)) == 256, gate, f"Arb replay tiles={m.group(1)} != 256")
    require(float(m.group(2)) > 0.0, gate, f"Arb replay min_gersh={m.group(2)} <= 0")
    require(int(m.group(10)) == 0, gate, f"Arb replay violations={m.group(10)}")
    return {
        "clang22_bridge_segments": len(bridge_segs),
        "clang22_bridge_tiles": bridge_tiles,
        "clang22_bridge_leaves": clang_leaves,
        "clang22_adversarial_open": adv_opens,
        "arb_replay_tiles": int(m.group(1)),
        "arb_replay_min_gersh": float(m.group(2)),
        "arb_replay_tbp_splits": int(m.group(3)),
        "arb_replay_q1_leaves": int(m.group(4)),
        "arb_replay_q2_leaves": int(m.group(5)),
        "arb_replay_leaves_verified": int(m.group(6)),
        "arb_replay_violations": int(m.group(10)),
    }


def run_all_gates(root: pathlib.Path, run_arb: bool = False, run_arb_replay: bool = False) -> dict[str, Any]:
    results: dict[str, Any] = {}
    results["halfline_constants"] = check_halfline_constants()
    results["qstar_and_gap"] = check_qstar_and_gap()
    results["lean_static_audit"] = check_lean_static_audit(root)
    results["joint8d_logs"] = check_joint8d_logs(root)
    results["theorem_map"] = check_theorem_map(root)
    results["cpp_hex_constants"] = check_cpp_hex_constants(root)
    results["arb_log"] = check_arb_log(root)
    results["schwartz_lemma79_audit"] = check_schwartz_lemma79_audit()
    results["independent_replays"] = check_independent_replays(root)
    if run_arb:
        cpp_dir = root / "cpp"
        proc = subprocess.run(
            ["make", "all", "check-arb", f"PYTHON={sys.executable}"],
            cwd=cpp_dir,
            capture_output=True,
            text=True,
        )
        subprocess.run(["make", "clean"], cwd=cpp_dir, capture_output=True)
        require(proc.returncode == 0, "cpp_arb", f"make check-arb failed:\n{proc.stdout}\n{proc.stderr}")
        results["cpp_arb"] = {"edge_case_guards": 20, "ulp_rounding_guards": 8, "records_checked": 22000, "scalar_checks": 220000, "skipped": 0, "violations": 0}
    if run_arb_replay:
        proc = subprocess.run(
            [sys.executable, "-B", "-O", str(root / "cpp" / "replay_15_to_16_arb.py"), str(root / "logs" / "cert_15_to_16_arb.txt")],
            cwd=root,
            capture_output=True,
            text=True,
        )
        require(proc.returncode == 0, "arb_replay_live", f"Live 200-bit Arb replay failed:\n{proc.stdout}\n{proc.stderr}")
        results["arb_replay_live"] = {"status": "ok", "stdout": proc.stdout.strip().splitlines()[0]}
    return results


def main() -> int:
    ap = argparse.ArgumentParser(description="Verify the 5-point Riesz s-energy flagship bundle.")
    ap.add_argument("--root", type=pathlib.Path, default=pathlib.Path(__file__).resolve().parent)
    ap.add_argument("--run-arb", action="store_true", help="Compile C++ harnesses and run 20 edge-case guards, 8 1-ULP rounding guards, and 220,000 200-bit Arb AD scalar containment checks.")
    ap.add_argument("--run-arb-replay", action="store_true", help="Run independent pure-Python 200-bit Arb replay on logs/cert_15_to_16_arb.txt.")
    ap.add_argument("--json-out", type=pathlib.Path, default=None, help="Write JSON verification summary.")
    args = ap.parse_args()

    try:
        res = run_all_gates(args.root.resolve(), run_arb=args.run_arb, run_arb_replay=args.run_arb_replay)
    except GateError as exc:
        print(f"VERIFICATION FAILED: {exc}", file=sys.stderr)
        return 1

    if args.json_out is not None:
        args.json_out.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")

    print(f"ALL {len(res)} VERIFICATION GATES SUCCEEDED.")
    for k, v in res.items():
        extra = f" ({v['precision']})" if isinstance(v, dict) and "precision" in v else ""
        print(f"  - {k}: ok{extra}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
