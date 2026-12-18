# Square-Pyramid Optimality for the Five-Point Riesz Energy on the Two-Sphere for All Exponents $`s \ge 15 + 25/512`$

**Paper:** [paper/main.pdf](paper/main.pdf) (36 pp.) · **Verification:** Lean `v4.36.0` Tail (`0 sorry`) + `FE_UPWARD` C++ / 200-bit Arb Bridge · **License:** MIT

This archive proves that for every real exponent $`s \ge 15 + 25/512`$, the unique global minimizer of the five-point Riesz $`s`$-energy on $`S^2`$ (modulo $`O(3) \times S_5`$) is the four-point-base square pyramid $`\mathrm{FP}(q^*(s/2))`$. Combining a Lean-formalized analytic tail on $`[40, \infty)`$ with a dual-compiler, 200-bit-Arb-checked computer-assisted bridge on $`[15 + 25/512, 40]`$ closes the entire large-exponent regime.

![Five-point Riesz energy phase diagram and verification layers](assets/overview.png)
**Figure 1** ([paper/main.pdf](paper/main.pdf)): (a) Normalized five-point Riesz energies of the triangular bipyramid (TBP) and optimal square pyramid (FP) across $`s \in [12, 80]`$; (b) partition of $`(0, \infty)`$ across Schwartz's external preprint, the joint 8D bridge, the Lean-proved analytic tail, and the Lean local uniqueness tube.

## Main Results

| Result | Exponent Range | Verification Layer & Summary |
|---|---|---|
| **Theorem 1.1** | $`[40, \infty)`$ | **Layer 1 (Lean `v4.36.0` kernel):** Self-contained analytic proof via quantitative confinement, midpoint-tilt dominance, and log-convexity (no spatial branch-and-bound). Formalized end-to-end under strictly `[propext, Classical.choice, Quot.sound]`. |
| **Theorem 1.2** | $`[15 + \frac{25}{512}, 40]`$ | **Layer 2 (Computer-assisted bridge):** Upward-rounded (`FE_UPWARD`) joint 8D branch-and-bound across 7 contiguous segments (`136,318,982` leaves, `840` inner-basin tiles, `0` unresolved boxes), plus a $`[40, 60]`$ overlap check and two adversarial controls. |
| **Proposition 6.3** | $`[15 + \frac{25}{512}, 16]`$ | **Layer 1 (Lean `v4.36.0` kernel):** Supporting uniform $`2^{-16}`$-radius local uniqueness tube around the optimal square-pyramid curve (`TubeCert15To16.lean`). |
| **Corollary 1.3 & Remark 1.4** | $`(0, \infty)`$ | **Conditional on Layer 3:** Combines Theorems 1.1–1.2 with Schwartz (`arXiv:2301.05090v4`, Thm. 1.1). Remark 1.4 documents the printed discrepancy in Schwartz v4 Lemma 7.9 eq. (99) and certifies $`\Theta_s(s,t,t) < -10^{-4} < 0`$ in 256-bit `flint.arb`. |

The main theorem certified across Layers 1 and 2 establishes global optimality and uniqueness for all $`s \ge 15 + 25/512`$ (with equality iff $`P`$ is congruent to $`\mathrm{FP}(q^*(s/2))`$ modulo $`O(3) \times S_5`$):

```math
E_s\bigl(\mathrm{FP}(q^*(s/2))\bigr) \;\le\; E_s(P) := \sum_{0 \le i < j < 5} \lVert p_i - p_j \rVert_2^{-s} \qquad \bigl(\forall\, P \in (S^2)^5,\; s \ge 15 + \tfrac{25}{512}\bigr).
```

See [THEOREM_MAP.json](THEOREM_MAP.json) for full declaration-level mappings and [paper/main.pdf](paper/main.pdf) Sections 2–6 for complete proofs.

## Quick Start / Reproduce

Requires Python 3 (optional `python-flint` for live Arb replay), a C++17 compiler with IEEE-754 directed rounding, and `elan` / Lean `v4.36.0` (pinned Mathlib `fc4f59e577`).

```bash
# 1. Verify bundle checksums
sha256sum -c SHA256SUMS.txt

# 2. Run verification gates (+ optional live Arb & replay) and 17 negative tests
python3 -B -O verify.py --run-arb --run-arb-replay --json-out verify_results.out.json
python3 -B -O test_verify_negative.py

# 3. Compile C++ prover, run 220,000 200-bit Arb AD checks, and replay [15+25/512, 16] cert
cd cpp && make all check-arb replay-arb

# 4. Build Lean v4.36.0 package and run 38-declaration axiom audit
cd ../lean && lake build RieszContinuousS.Audit
```

Expected outcome (recorded in [BUILD_RECEIPT.log](BUILD_RECEIPT.log)): `11/11` verification gates pass (`verify.py --run-arb --run-arb-replay`), `17/17` fault-injection tests are rejected (`test_verify_negative.py`), and `RieszContinuousS.Audit` certifies all 38 declarations under standard axioms only.

## Repository Layout

- `paper/main.tex`, `paper/main.pdf`, `paper/figs/fig1..fig4.pdf` — 36-page manuscript and 4 vector PDF figures (`make_figs.py`).
- `assets/overview.png` — Preview rendering of Figure 1 (`paper/figs/fig1_phase_diagram.pdf`).
- `lean/` — Standalone Lean `v4.36.0` package `RieszContinuousS` (45 `.lean` files, pinned Mathlib `fc4f59e577`, 38-declaration `Audit.lean`).
- `cpp/` — Directed-rounding C++ prover (`joint8d_riesz.cpp`, `riesz_eval.hpp`, `rigorous_iv.hpp`), AD test harnesses, and pure-Python 200-bit `flint.arb` certificate replayer (`replay_15_to_16_arb.py`).
- `logs/` — Bridge execution logs, Clang 22.1.8 & GCC `-O0` cross-checks, 200-bit Arb AD/replay logs, Lean audit log, and exported hex certificate (`cert_15_to_16_arb.txt`).
- `verify.py`, `test_verify_negative.py`, `verify_results.json` — Verification suite (`-B -O`-safe) and 17-case fault-injection suite.
- `THEOREM_MAP.json`, `BUILD_RECEIPT.log`, `MANIFEST.json`, `SHA256SUMS.txt` — Theorem map, build receipt, inventory, and checksums.

## Verification Scope & Trust Boundary

- **Layer 1 — Lean `v4.36.0` kernel (`RieszContinuousS`):** Machine-checks Theorem 1.1 on $`[40, \infty)`$ (`HalfLine40.riesz_S2_halfline_40_to_infty_unscaled_{optimal,unique}`) and Proposition 6.3's $`2^{-16}`$-radius local tube on $`[15 + 25/512, 16]`$ (`TubeCert15To16.lean`) with `0 sorry`, `0 native_decide`, and strictly `[propext, Classical.choice, Quot.sound]`.
- **Layer 2 — Multi-backend bridge (`[15 + 25/512, 40]`):** Replayed bit-for-bit across all 7 segments under **Clang 22.1.8** (`#pragma STDC FENV_ACCESS ON`, `logs/crosscheck_clang22.log`) and GCC `-O0` (`logs/crosscheck_O0.log`), checked by `220,000` 200-bit `flint.arb` AD evaluations, and replayed in pure-Python 200-bit `flint.arb` on $`[15 + 25/512, 16]`$ (`256/256` tube tiles, `min_gersh = 0.042907 > 0`, `20,080` leaves, `0` violations).
- **Layer 3 — External dependency (Corollary 1.3 only):** Theorems 1.1 and 1.2 are 100% independent of Schwartz (`arXiv:2301.05090v4`); Corollary 1.3 is explicitly conditional on Schwartz's classification on $`(0, 15 + 25/512)`$. See [THEOREM_MAP.json](THEOREM_MAP.json).

## Citation & Provenance

```bibtex
@misc{whetstone2026riesz5pt,
  author = {Whetstone Math},
  title  = {Square-Pyramid Optimality for the Five-Point Riesz Energy on the Two-Sphere for All Exponents $s \ge 15 + 25/512$: Formalized Analytic Tail and Computer-Assisted Bridge},
  year   = {2026},
  month  = dec,
  note   = {Companion archive riesz-5pt-all-s-v5; contact: whetstone@outside-context.dev}
}
```

**Authorship and AI Assistance:** The analytic estimates, Lean 4 formalization, C++ solver, independent `Arb` replayer, and manuscript text were generated primarily by AI mathematical-reasoning and formal-verification workflows under human direction and review. Every load-bearing claim is structured for independent machine verification via the commands above.

Released under the MIT License.
