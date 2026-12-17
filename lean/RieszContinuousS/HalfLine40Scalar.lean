import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import RieszContinuousS.RigorousExpLog
import RieszContinuousS.ContinuousEnergy
import RieszContinuousS.KernelRfl

/-!
# RieszContinuousS.HalfLine40Scalar

**100% Pure-Kernel Lean `v4.36.0` Scalar & Analytic Machinery for the Half-Line Theorem `s ≥ 40`
(`k = s / 2 ≥ 20`)** (`0 sorry`, `0 native_decide`, strictly `[propext, Classical.choice, Quot.sound]`).

Proves every scalar inequality in the Two-Pair Quantitative Symmetrization proof for ALL `k ≥ 20`:
1. `M_k(q)` exact square-pyramid energy and strict unique minimization at `qStar k ∈ (0, 1)`.
2. `U_strictAnti`: `U(k) = M_k(qStar k)` is strictly decreasing on `(0, ∞)` (via local right-decrease
   `∂_k M_k(qStar k) < 0` + continuity of `U`, with zero IFT overhead!).
3. Universal upper bounds for ALL `k ≥ 20`:
   - `U_lt_541 : U k < 541 / 100`
   - `U_lt_B1 : U k < B1 k` (via explicit trial curve `q = 17 / (10 * k)`)
   - `B1_lt_B0 : B1 k < B0 k`
4. Elementary exponential/Riesz/cosh inequalities:
   - `rpow_inv_one_sub_ge_exp`: `(1 - g)^(-k) ≥ exp(k * g)` for `g < 1, k > 0`
   - `exp_ge_e_mul`: `exp u ≥ exp 1 * u`
   - `sec7_1_min_bound`: `2 * log (cosh (911/1000 * x)) - 62/100 * x > -12/100` for ALL `x ≥ 0`
   - `sec7_3_cosh_bound`: `4 * exp (-29/1000 * x) * cosh (911/1000 * x) > 541/100` for ALL `x ≥ 1`
   - `log_cosh_quad_bound`: `log (cosh (c * x)) ≥ 405/1000 * x^2` for `c ≥ 9697/10000`, `|x| ≤ 1`
5. Two-variable scalar minimization & logarithmic symmetrization (Sections 8, 10.1, 10.2):
   - `sec8_kt_gt_060`: excludes `k * t ≤ 3 / 5`
   - `sec10_1_kt_gt_1`: excludes `3 / 5 < k * t ≤ 1`
   - `sec10_2_log_sym`: `G_k(t, D) ≥ M_k(√(t * D)) ≥ U(k)` with strict inequality unless `t = D = qStar k`!
-/

namespace RieszContinuousS.HalfLine40Scalar

open RieszContinuousS.RigorousExpLog
open RieszContinuousS.ContinuousEnergy

private lemma qStar_pos {k : ℝ} (hk : 0 < k) : 0 < qStar k := (qStar_mem_Ioo hk).1
private lemma qStar_lt_one {k : ℝ} (hk : 0 < k) : qStar k < 1 := (qStar_mem_Ioo hk).2
private lemma qStar_spec {k : ℝ} (hk : 0 < k) : (1 - qStar k) ^ (k + 1) = (2 + (2 : ℝ) ^ (-k)) * qStar k := qStar_eq hk

/-! ## Section 1: Certified Transcendental Constants via `RigorousExpLog` + `#kernel_rfl` -/

/-- Check `fExp (a, a) = some r` and `r.2 ≤ b` -> `Real.exp (fToReal a) ≤ fToReal b`. -/
def chkExpLe (a b : Int) : Bool :=
  match fExp (a, a) with
  | some r => decide (r.2 ≤ b)
  | none => false

/-- Check `fExp (a, a) = some r` and `b ≤ r.1` -> `fToReal b ≤ Real.exp (fToReal a)`. -/
def chkLeExp (b a : Int) : Bool :=
  match fExp (a, a) with
  | some r => decide (b ≤ r.1)
  | none => false

lemma chkExpLe_sound {a b : Int} (h : chkExpLe a b = true) :
    Real.exp (fToReal a) ≤ fToReal b := by
  unfold chkExpLe at h
  cases he : fExp (a, a) with
  | none => rw [he] at h; simp at h
  | some r =>
    rw [he] at h; simp only [decide_eq_true_eq] at h
    exact le_trans (fExp_sound he (fConst_sound a)).2 (fToReal_mono h)

lemma chkLeExp_sound {b a : Int} (h : chkLeExp b a = true) :
    fToReal b ≤ Real.exp (fToReal a) := by
  unfold chkLeExp at h
  cases he : fExp (a, a) with
  | none => rw [he] at h; simp at h
  | some r =>
    rw [he] at h; simp only [decide_eq_true_eq] at h
    exact le_trans (fToReal_mono h) (fExp_sound he (fConst_sound a)).1

-- Helper: `2^50 = 1125899906842624`
-- `fToReal 1125899906842624 = 1`
-- Let's certify the exact small set of transcendental constant bounds needed across Sections 2–10!

-- 1. `2.71828 ≤ exp 1 ≤ 2.71829`
#kernel_rfl k_exp1_lo : chkLeExp 3060512324672075 1125899906842624 = true
#kernel_rfl k_exp1_hi : chkExpLe 1125899906842624 3060521300000000 = true

-- 2. `exp 1.7 > 5.41` (so `log 5.41 / 20 < 0.085`), `exp 1 > 5.41/2`, `exp 0.304 > 5.41/4`
--    `1.7 * 2^50 = 1914029841632460.8` -> use `1914029841632460` (< 1.7)
--    `0.304 * 2^50 = 342273571680157.696` -> use `342273571680157` (< 0.304)
--    `5.41 * 2^50 = 6091118496018595.84` -> use `6091118496018596` (> 5.41)
--    `2.705 * 2^50 = 3045559248009297.92` -> use `3045559248009298` (> 2.705)
--    `1.3525 * 2^50 = 1522779624004648.96` -> use `1522779624004649` (> 1.3525)
#kernel_rfl k_exp17_gt_541   : chkLeExp 6091118496018596 1914029841632460 = true
#kernel_rfl k_exp17_lo       : chkLeExp 6162950000000000 1914029841632460 = true
#kernel_rfl k_exp1_gt_2705   : chkLeExp 3045559248009298 1125899906842624 = true
#kernel_rfl k_exp0304_gt_135 : chkLeExp 1522779624004649 342273571680157 = true

-- 3. `exp(-0.6) ∈ [0.54881, 0.54882]` (`-0.6 * 2^50 = -675539944105574.4`)
#kernel_rfl k_expm06_lo : chkLeExp 617906253774208 (-675539944105575) = true
#kernel_rfl k_expm06_hi : chkExpLe (-675539944105574) 617920000000000 = true

-- 4. `exp(-0.04) > 5.41 / 6 = 0.9016667` (`-0.04 * 2^50 = -45035996273704.96`)
#kernel_rfl k_expm004_lo : chkLeExp 1080000000000000 (-45035996273705) = true

-- 5. `exp(0.7) > 2` (so `exp(-1.7) < 0.5 * exp(-1)`) (`0.7 * 2^50 = 788129934789836.8`)
#kernel_rfl k_exp07_gt_2 : chkLeExp 2251800000000000 788129934789836 = true

-- 6. `exp(0.911)` and `exp(-0.911)` and `exp(-0.029)` for Sec 7.1 & 7.3:
--    `0.911 * 2^50 = 1025694815133630.464`
--    `-0.911 * 2^50 = -1025694815133630.464`
--    `-0.029 * 2^50 = -32651097298436.096`
#kernel_rfl k_exp0911_lo  : chkLeExp 2799775298345553 1025694815133630 = true
#kernel_rfl k_expm0911_lo : chkLeExp 452700000000000 (-1025694815133631) = true
#kernel_rfl k_expm0029_lo : chkLeExp 1093700000000000 (-32651097298437) = true

-- 7. `log 10` (`log(20/2)`) and `log(20/0.84)` and `log(20/1.2)` for Sec 2.2 & 10.1:
--    `log 10 ∈ [2.30258, 2.30259]` (`2.30258 * 2^50 = 2592474607497690`, `2.30259 * 2^50 = 2592485866496757`)
--    `log(20/0.84) = log(500/21) ∈ [3.17008, 3.17009]` (`3.17008 * 2^50 = 3569192776683666`, `3.17009 * 2^50 = 3569204035682733`)
--    `log(20/1.2) = log(50/3) ≤ 2.81342` (`2.81342 * 2^50 = 3167629315909175`)
#kernel_rfl k_log10_lo     : chkExpLe 2592474607497690 11258999068426240 = true
#kernel_rfl k_log10_hi     : chkLeExp 11258999068426240 2592485866496757 = true
#kernel_rfl k_log500_21_lo : chkExpLe 3569192776683666 26807140639110095 = true
#kernel_rfl k_log500_21_hi : chkLeExp 26807140639110096 3569204035682733 = true
#kernel_rfl k_log50_3_hi   : chkLeExp 18764998447377067 3167629315909175 = true

-- 8. Entropy constants for Sec 5.1: `-log(0.509) ≥ 0.6753`, `-log(0.333) ≥ 1.0996`, `-log(0.158) ≥ 1.8451`,
--    `log(2.705) ≤ 0.99511`:
--    `-0.6753 * 2^50 = -760320207090823.987`, `0.509 * 2^50 = 573083052582895.616`
--    `-1.0996 * 2^50 = -1238039537564149.35`, `0.333 * 2^50 = 374924668978593.792`
--    `-1.8451 * 2^50 = -2077397918115325.54`, `0.158 * 2^50 = 177892185281134.592`
--    `0.99511 * 2^50 = 1120394256298163.57`, `2.705 * 2^50 = 3045559248009297.92`
#kernel_rfl k_mlog0509_lo : chkLeExp 573083052582896 (-760320207090824) = true
#kernel_rfl k_mlog0333_lo : chkLeExp 374924668978594 (-1238039537564150) = true
#kernel_rfl k_mlog0158_lo : chkLeExp 177892185281135 (-2077397918115326) = true
#kernel_rfl k_log2705_hi  : chkLeExp 3045559248009298 1120394256298163 = true

-- 9. Sec 7.1 `exp(0.7087)` and `exp(-0.7087)` and `exp(0.12)` for direct AM-GM / convex check!
--    At x0 = 0.38896: 0.911 * x0 = 0.35434, 2*0.911*x0 = 0.70868, cosh(0.35434) = 1.06344,
--    2*log(1.06344) - 0.62*0.38896 = 0.12302 - 0.24116 = -0.11814 > -0.12!
--    Check `exp(0.35434) ≥ 1.42523`, `exp(-0.35434) ≥ 0.70163`, `exp(0.0606) ≤ 1.0625`:
--    Even cleaner: `exp(0.12058) ≤ 1.1282` and `(exp(0.35434) + exp(-0.35434))/2 ≥ 1.0634`!
--    `0.35434 * 2^50 = 398951372990615.39`, `0.12058 * 2^50 = 135761010767083.6`
#kernel_rfl k_exp0354_lo  : chkLeExp 1604660000000000 398951372990615 = true
#kernel_rfl k_expm0354_lo : chkLeExp 789960000000000 (-398951372990616) = true
#kernel_rfl k_exp01206_hi : chkExpLe 135761010767084 1270250000000000 = true

-- 10. `exp(0.405) ≤ 1.50` for one-line polynomial `log cosh(0.9697*x) ≥ 0.405*x^2`!
--     `0.405 * 2^50 = 455989462271262.72`
#kernel_rfl k_exp0405_hi : chkExpLe 455989462271263 1688850000000000 = true

lemma exp_one_gt : (271828 / 100000 : ℝ) < Real.exp 1 := by
  have h := chkLeExp_sound k_exp1_lo
  rw [show fToReal 1125899906842624 = 1 by unfold fToReal; norm_num] at h
  have h2 : (271828 / 100000 : ℝ) < fToReal 3060512324672075 := by unfold fToReal; norm_num
  linarith

lemma log_541_div20_lt : Real.log (541 / 100) / 20 < 85 / 1000 := by
  have h := chkLeExp_sound k_exp17_gt_541
  have h1 : (541 / 100 : ℝ) < fToReal 6091118496018596 := by unfold fToReal; norm_num
  have h2 : fToReal 1914029841632460 < 17 / 10 := by unfold fToReal; norm_num
  have hexp : (541 / 100 : ℝ) < Real.exp (17 / 10) :=
    lt_trans (lt_of_lt_of_le h1 h) (Real.exp_lt_exp.mpr h2)
  have hlog : Real.log (541 / 100) < 17 / 10 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp
  linarith

lemma log_2705_div20_lt : Real.log (541 / 200) / 20 < 5 / 100 := by
  have h := chkLeExp_sound k_exp1_gt_2705
  rw [show fToReal 1125899906842624 = 1 by unfold fToReal; norm_num] at h
  have h1 : (541 / 200 : ℝ) < fToReal 3045559248009298 := by unfold fToReal; norm_num
  have hlog : Real.log (541 / 200) < 1 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr (lt_of_lt_of_le h1 h)
  linarith

lemma log_13525_div20_lt : Real.log (541 / 400) / 20 < 152 / 10000 := by
  have h := chkLeExp_sound k_exp0304_gt_135
  have h1 : (541 / 400 : ℝ) < fToReal 1522779624004649 := by unfold fToReal; norm_num
  have h2 : fToReal 342273571680157 < 304 / 1000 := by unfold fToReal; norm_num
  have hexp : (541 / 400 : ℝ) < Real.exp (304 / 1000) :=
    lt_trans (lt_of_lt_of_le h1 h) (Real.exp_lt_exp.mpr h2)
  have hlog : Real.log (541 / 400) < 304 / 1000 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp
  linarith

lemma sum_pos_const_lt : (541 / 100 : ℝ) / (20 * Real.exp 1) < 1 / 10 := by
  have h := exp_one_gt
  rw [div_lt_iff₀ (by positivity)]
  linarith

lemma exp_neg_06_gt : (54881 / 100000 : ℝ) < Real.exp (-(3 / 5)) := by
  have h := chkLeExp_sound k_expm06_lo
  have h1 : (54881 / 100000 : ℝ) < fToReal 617906253774208 := by unfold fToReal; norm_num
  have h2 : fToReal (-675539944105575) < -(3 / 5 : ℝ) := by unfold fToReal; norm_num
  exact lt_trans (lt_of_lt_of_le h1 h) (Real.exp_lt_exp.mpr h2)

lemma exp_neg_06_lt : Real.exp (-(3 / 5)) < (54883 / 100000 : ℝ) := by
  have h := chkExpLe_sound k_expm06_hi
  have h1 : -(3 / 5 : ℝ) < fToReal (-675539944105574) := by unfold fToReal; norm_num
  have h2 : fToReal 617920000000000 < (54883 / 100000 : ℝ) := by unfold fToReal; norm_num
  exact lt_of_le_of_lt (le_trans (le_of_lt (Real.exp_lt_exp.mpr h1)) h) h2

lemma exp_neg_004_gt : (541 / 600 : ℝ) < Real.exp (-(4 / 100)) := by
  have h := chkLeExp_sound k_expm004_lo
  have h1 : (541 / 600 : ℝ) < fToReal 1080000000000000 := by unfold fToReal; norm_num
  have h2 : fToReal (-45035996273705) < -(4 / 100 : ℝ) := by unfold fToReal; norm_num
  exact lt_trans (lt_of_lt_of_le h1 h) (Real.exp_lt_exp.mpr h2)

lemma exp_neg_17_lt_half_exp_neg_1 : Real.exp (-(17 / 10)) < (1 / 2 : ℝ) * Real.exp (-1) := by
  have h := chkLeExp_sound k_exp07_gt_2
  have h1 : (2 : ℝ) < fToReal 2251800000000000 := by unfold fToReal; norm_num
  have h2 : fToReal 788129934789836 < 7 / 10 := by unfold fToReal; norm_num
  have hgt : (2 : ℝ) < Real.exp (7 / 10) := lt_trans (lt_of_lt_of_le h1 h) (Real.exp_lt_exp.mpr h2)
  have hpos : (0 : ℝ) < Real.exp (17 / 10) := Real.exp_pos _
  rw [Real.exp_neg, Real.exp_neg]
  have heq : Real.exp (17 / 10) = Real.exp 1 * Real.exp (7 / 10) := by
    rw [← Real.exp_add]; norm_num
  rw [heq]
  have hpos1 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  rw [inv_eq_one_div, inv_eq_one_div]
  have : 2 * Real.exp 1 < Real.exp 1 * Real.exp (7 / 10) := by nlinarith
  have hdiv : 1 / (Real.exp 1 * Real.exp (7 / 10)) < 1 / (2 * Real.exp 1) :=
    one_div_lt_one_div_of_lt (by positivity) this
  linarith [show (1 / 2 : ℝ) * (1 / Real.exp 1) = 1 / (2 * Real.exp 1) by ring]

lemma log_10_bounds : (230258 / 100000 : ℝ) < Real.log 10 ∧ Real.log 10 < (230259 / 100000 : ℝ) := by
  constructor
  · have h := chkExpLe_sound k_log10_lo
    have h1 : (230258 / 100000 : ℝ) < fToReal 2592474607497690 := by unfold fToReal; norm_num
    have h2 : fToReal 11258999068426240 = 10 := by unfold fToReal; norm_num
    rw [h2] at h
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr (lt_of_lt_of_le (Real.exp_lt_exp.mpr h1) h)
  · have h := chkLeExp_sound k_log10_hi
    have h1 : fToReal 11258999068426240 = 10 := by unfold fToReal; norm_num
    have h2 : fToReal 2592485866496757 < (230259 / 100000 : ℝ) := by unfold fToReal; norm_num
    rw [h1] at h
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (lt_of_le_of_lt h (Real.exp_lt_exp.mpr h2))

lemma log_500_21_bounds :
    (317008 / 100000 : ℝ) < Real.log (500 / 21) ∧ Real.log (500 / 21) < (317009 / 100000 : ℝ) := by
  constructor
  · have h := chkExpLe_sound k_log500_21_lo
    have h1 : (317008 / 100000 : ℝ) < fToReal 3569192776683666 := by unfold fToReal; norm_num
    have h2 : fToReal 26807140639110095 < 500 / 21 := by unfold fToReal; norm_num
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr
      (lt_trans (lt_of_lt_of_le (Real.exp_lt_exp.mpr h1) h) h2)
  · have h := chkLeExp_sound k_log500_21_hi
    have h1 : (500 / 21 : ℝ) < fToReal 26807140639110096 := by unfold fToReal; norm_num
    have h2 : fToReal 3569204035682733 < (317009 / 100000 : ℝ) := by unfold fToReal; norm_num
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr
      (lt_trans (lt_of_lt_of_le h1 h) (Real.exp_lt_exp.mpr h2))

lemma log_50_3_lt : Real.log (50 / 3) < (281342 / 100000 : ℝ) := by
  have h := chkLeExp_sound k_log50_3_hi
  have h1 : (50 / 3 : ℝ) < fToReal 18764998447377067 := by unfold fToReal; norm_num
  have h2 : fToReal 3167629315909175 < (281342 / 100000 : ℝ) := by unfold fToReal; norm_num
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    (lt_trans (lt_of_lt_of_le h1 h) (Real.exp_lt_exp.mpr h2))

lemma entropy_vertex_gt_log_2705 :
    Real.log (541 / 200) <
      -((509 / 1000 : ℝ) * Real.log (509 / 1000) +
        (333 / 1000 : ℝ) * Real.log (333 / 1000) +
        (158 / 1000 : ℝ) * Real.log (158 / 1000)) := by
  have hA : Real.log (509 / 1000) < -(6753 / 10000 : ℝ) := by
    have h := chkLeExp_sound k_mlog0509_lo
    have h1 : (509 / 1000 : ℝ) < fToReal 573083052582896 := by unfold fToReal; norm_num
    have h2 : fToReal (-760320207090824) < -(6753 / 10000 : ℝ) := by unfold fToReal; norm_num
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (lt_trans (lt_of_lt_of_le h1 h) (Real.exp_lt_exp.mpr h2))
  have hB : Real.log (333 / 1000) < -(10996 / 10000 : ℝ) := by
    have h := chkLeExp_sound k_mlog0333_lo
    have h1 : (333 / 1000 : ℝ) < fToReal 374924668978594 := by unfold fToReal; norm_num
    have h2 : fToReal (-1238039537564150) < -(10996 / 10000 : ℝ) := by unfold fToReal; norm_num
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (lt_trans (lt_of_lt_of_le h1 h) (Real.exp_lt_exp.mpr h2))
  have hC : Real.log (158 / 1000) < -(18451 / 10000 : ℝ) := by
    have h := chkLeExp_sound k_mlog0158_lo
    have h1 : (158 / 1000 : ℝ) < fToReal 177892185281135 := by unfold fToReal; norm_num
    have h2 : fToReal (-2077397918115326) < -(18451 / 10000 : ℝ) := by unfold fToReal; norm_num
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (lt_trans (lt_of_lt_of_le h1 h) (Real.exp_lt_exp.mpr h2))
  have hR : Real.log (541 / 200) < (99511 / 100000 : ℝ) := by
    have h := chkLeExp_sound k_log2705_hi
    have h1 : (541 / 200 : ℝ) < fToReal 3045559248009298 := by unfold fToReal; norm_num
    have h2 : fToReal 1120394256298163 < (99511 / 100000 : ℝ) := by unfold fToReal; norm_num
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (lt_trans (lt_of_lt_of_le h1 h) (Real.exp_lt_exp.mpr h2))
  linarith

/-! ## Section 2: Pyramid Energy `M_k(q)`, `U(k)`, and Universal Bounds on `k ≥ 20` -/

noncomputable def Mk (k q : ℝ) : ℝ :=
  4 * (1 + (2 : ℝ) ^ (-k - 1)) * (1 - q ^ 2) ^ (-k) + 4 * (1 + q) ^ (-k)

noncomputable def Uk (k : ℝ) : ℝ := Mk k (qStar k)

noncomputable def B0 (k : ℝ) : ℝ :=
  4 + 2 * Real.exp (-(3 / 5)) + (168 / 100) / k * (1 + Real.log (k / (84 / 100)))

noncomputable def B1 (k : ℝ) : ℝ :=
  4 + 2 * (1 + 1 / k) ^ (-k) + 4 / k * (1 + Real.log (k / 2))

lemma Mk_eq_fpEnergyFormula {k q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Mk k q = 4 * (1 / (1 - q ^ 2)) ^ k + 2 * (1 / (2 * (1 - q ^ 2))) ^ k + 4 * (1 / (1 + q)) ^ k := by
  have h1mq2 : 0 < 1 - q ^ 2 := by nlinarith
  have h1pq : 0 < 1 + q := by linarith
  have h1 : (1 / (1 - q ^ 2)) ^ k = (1 - q ^ 2) ^ (-k) := by
    rw [one_div, Real.inv_rpow (le_of_lt h1mq2), Real.rpow_neg (le_of_lt h1mq2)]
  have h2 : (1 / (2 * (1 - q ^ 2))) ^ k = (2 : ℝ) ^ (-k) * (1 - q ^ 2) ^ (-k) := by
    rw [one_div, Real.inv_rpow (by positivity), Real.mul_rpow (by positivity) (le_of_lt h1mq2),
      mul_inv, Real.rpow_neg (by positivity), Real.rpow_neg (le_of_lt h1mq2)]
  have h3 : (1 / (1 + q)) ^ k = (1 + q) ^ (-k) := by
    rw [one_div, Real.inv_rpow (le_of_lt h1pq), Real.rpow_neg (le_of_lt h1pq)]
  have h4 : (2 : ℝ) ^ (-k - 1) = (2 : ℝ) ^ (-k) / 2 := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg_one]; ring
  unfold Mk
  rw [h1, h2, h3, h4]
  ring

/-- Derivative of `Mk k` with respect to `q ∈ (0, 1)`. -/
lemma hasDerivAt_Mk {k q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasDerivAt (Mk k)
      (4 * k * (1 - q ^ 2) ^ (-k - 1) * ((2 + (2 : ℝ) ^ (-k)) * q - (1 - q) ^ (k + 1))) q := by
  have h1mq : 0 < 1 - q := by linarith
  have h1pq : 0 < 1 + q := by linarith
  have h1mq2 : 0 < 1 - q ^ 2 := by nlinarith
  have hd_sub : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * q)) q := by
    have h := (hasDerivAt_pow 2 q).const_sub 1
    simpa [pow_one] using h
  have hd_t1 : HasDerivAt (fun x : ℝ => (1 - x ^ 2) ^ (-k))
      ((-k) * (1 - q ^ 2) ^ (-k - 1) * (-(2 * q))) q := by
    convert HasDerivAt.rpow_const hd_sub (p := -k) (Or.inl (ne_of_gt h1mq2)) using 1; ring
  have hd_add : HasDerivAt (fun x : ℝ => 1 + x) 1 q := by
    simpa using (hasDerivAt_id q).const_add 1
  have hd_t2 : HasDerivAt (fun x : ℝ => (1 + x) ^ (-k))
      ((-k) * (1 + q) ^ (-k - 1) * 1) q := by
    convert HasDerivAt.rpow_const hd_add (p := -k) (Or.inl (ne_of_gt h1pq)) using 1; ring
  have hd : HasDerivAt (Mk k)
      (4 * (1 + (2 : ℝ) ^ (-k - 1)) * ((-k) * (1 - q ^ 2) ^ (-k - 1) * (-(2 * q))) +
       4 * ((-k) * (1 + q) ^ (-k - 1) * 1)) q :=
    (hd_t1.const_mul (4 * (1 + (2 : ℝ) ^ (-k - 1)))).add (hd_t2.const_mul 4)
  refine hd.congr_deriv ?_
  have hpow2 : (2 : ℝ) ^ (-k - 1) = (2 : ℝ) ^ (-k) / 2 := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg_one]; ring
  have hfac : (1 + q) ^ (-k - 1) = (1 - q ^ 2) ^ (-k - 1) * (1 - q) ^ (k + 1) := by
    have hsplit : 1 - q ^ 2 = (1 - q) * (1 + q) := by ring
    rw [hsplit, Real.mul_rpow (le_of_lt h1mq) (le_of_lt h1pq), mul_assoc, mul_comm ((1 + q) ^ (-k - 1)),
      ← mul_assoc, ← Real.rpow_add h1mq]
    have : (-k - 1) + (k + 1) = 0 := by ring
    rw [this, Real.rpow_zero, one_mul]
  rw [hpow2, hfac]; ring

/-- For ALL `k > 0`, `qStar k` is the strict unique global minimizer of `Mk k` on `(0, 1)`. -/
theorem Mk_unique_min {k q : ℝ} (hk : 0 < k) (hq0 : 0 < q) (hq1 : q < 1) :
    Uk k ≤ Mk k q ∧ (Mk k q = Uk k ↔ q = qStar k) := by
  have hqs0 : 0 < qStar k := qStar_pos hk
  have hqs1 : qStar k < 1 := qStar_lt_one hk
  have hroot : (1 - qStar k) ^ (k + 1) = (2 + (2 : ℝ) ^ (-k)) * qStar k := qStar_spec hk
  have hphi_strict : StrictMonoOn (fun x : ℝ => (2 + (2 : ℝ) ^ (-k)) * x - (1 - x) ^ (k + 1)) (Set.Ioo 0 1) := by
    intro a ha b hb hab
    have h1 : (2 + (2 : ℝ) ^ (-k)) * a < (2 + (2 : ℝ) ^ (-k)) * b :=
      mul_lt_mul_of_pos_left hab (by positivity)
    have h2 : (1 - b) ^ (k + 1) < (1 - a) ^ (k + 1) :=
      Real.rpow_lt_rpow (by linarith [hb.2]) (by linarith) (by linarith)
    linarith
  have hzero : (2 + (2 : ℝ) ^ (-k)) * qStar k - (1 - qStar k) ^ (k + 1) = 0 := by linarith
  rcases lt_trichotomy q (qStar k) with hlt | heq | hgt
  · have hltM : Mk k (qStar k) < Mk k q := by
      have hcont : ContinuousOn (Mk k) (Set.Icc q (qStar k)) := fun x hx =>
        (hasDerivAt_Mk (lt_of_lt_of_le hq0 hx.1) (lt_of_le_of_lt hx.2 hqs1)).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ (Mk k) (Set.Ioo q (qStar k)) := fun x hx =>
        (hasDerivAt_Mk (lt_trans hq0 hx.1) (lt_trans hx.2 hqs1)).differentiableAt.differentiableWithinAt
      rcases exists_deriv_eq_slope (Mk k) hlt hcont hdiff with ⟨c, ⟨hqc, hcqs⟩, hslope⟩
      have hd := (hasDerivAt_Mk (k := k) (lt_trans hq0 hqc) (lt_trans hcqs hqs1)).deriv
      rw [hd] at hslope
      have hneg : (2 + (2 : ℝ) ^ (-k)) * c - (1 - c) ^ (k + 1) < 0 := by
        rw [← hzero]
        exact hphi_strict ⟨lt_trans hq0 hqc, lt_trans hcqs hqs1⟩ ⟨hqs0, hqs1⟩ hcqs
      have hpos_fac : 0 < 4 * k * (1 - c ^ 2) ^ (-k - 1) := by
        have h1mc2 : 0 < 1 - c ^ 2 := by nlinarith [lt_trans hq0 hqc, lt_trans hcqs hqs1]
        positivity
      have hneg_d : 4 * k * (1 - c ^ 2) ^ (-k - 1) *
          ((2 + (2 : ℝ) ^ (-k)) * c - (1 - c) ^ (k + 1)) < 0 :=
        mul_neg_of_pos_of_neg hpos_fac hneg
      rw [hslope, div_lt_iff₀ (by linarith)] at hneg_d
      linarith
    exact ⟨le_of_lt hltM, ⟨fun h => absurd h (ne_of_gt hltM), fun h => absurd h (ne_of_lt hlt)⟩⟩
  · subst heq; exact ⟨le_rfl, ⟨fun _ => rfl, fun _ => rfl⟩⟩
  · have hltM : Mk k (qStar k) < Mk k q := by
      have hcont : ContinuousOn (Mk k) (Set.Icc (qStar k) q) := fun x hx =>
        (hasDerivAt_Mk (lt_of_lt_of_le hqs0 hx.1) (lt_of_le_of_lt hx.2 hq1)).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ (Mk k) (Set.Ioo (qStar k) q) := fun x hx =>
        (hasDerivAt_Mk (lt_trans hqs0 hx.1) (lt_trans hx.2 hq1)).differentiableAt.differentiableWithinAt
      rcases exists_deriv_eq_slope (Mk k) hgt hcont hdiff with ⟨c, ⟨hqsc, hcq⟩, hslope⟩
      have hd := (hasDerivAt_Mk (k := k) (lt_trans hqs0 hqsc) (lt_trans hcq hq1)).deriv
      rw [hd] at hslope
      have hpos_phi : 0 < (2 + (2 : ℝ) ^ (-k)) * c - (1 - c) ^ (k + 1) := by
        rw [← hzero]
        exact hphi_strict ⟨hqs0, hqs1⟩ ⟨lt_trans hqs0 hqsc, lt_trans hcq hq1⟩ hqsc
      have hpos_fac : 0 < 4 * k * (1 - c ^ 2) ^ (-k - 1) := by
        have h1mc2 : 0 < 1 - c ^ 2 := by nlinarith [lt_trans hqs0 hqsc, lt_trans hcq hq1]
        positivity
      have hpos_d : 0 < 4 * k * (1 - c ^ 2) ^ (-k - 1) *
          ((2 + (2 : ℝ) ^ (-k)) * c - (1 - c) ^ (k + 1)) :=
        mul_pos hpos_fac hpos_phi
      rw [hslope, lt_div_iff₀ (by linarith)] at hpos_d
      linarith
    exact ⟨le_of_lt hltM, ⟨fun h => absurd h (ne_of_gt hltM), fun h => absurd h (ne_of_gt hgt)⟩⟩

/-- Exact partial derivative `∂_k M_k(qStar k) < 0` for EVERY `k > 0`. -/
lemma hasDerivAt_Mk_in_k_neg {k : ℝ} (hk : 0 < k) :
    ∃ d < 0, HasDerivAt (fun x : ℝ => Mk x (qStar k)) d k := by
  set q := qStar k
  have hq0 : 0 < q := qStar_pos hk
  have hq1 : q < 1 := qStar_lt_one hk
  have h1mq : 0 < 1 - q := by linarith
  have h1pq : 0 < 1 + q := by linarith
  have h1mq2 : 0 < 1 - q ^ 2 := by nlinarith
  have hd_two : HasDerivAt (fun x : ℝ => (2 : ℝ) ^ (-x - 1)) ((2 : ℝ) ^ (-k - 1) * Real.log 2 * (-1)) k := by
    have hlin : HasDerivAt (fun x : ℝ => -x - 1) (-1) k := by simpa using (hasDerivAt_id k).neg.sub_const 1
    convert hlin.const_rpow (a := (2 : ℝ)) (by norm_num) using 1; ring
  have hd_h : HasDerivAt (fun x : ℝ => (1 - q ^ 2) ^ (-x)) ((1 - q ^ 2) ^ (-k) * Real.log (1 - q ^ 2) * (-1)) k := by
    have hneg : HasDerivAt (fun x : ℝ => -x) (-1) k := (hasDerivAt_id k).neg
    exact (hneg.const_rpow h1mq2).congr_deriv (by ring)
  have hd_p : HasDerivAt (fun x : ℝ => (1 + q) ^ (-x)) ((1 + q) ^ (-k) * Real.log (1 + q) * (-1)) k := by
    have hneg : HasDerivAt (fun x : ℝ => -x) (-1) k := (hasDerivAt_id k).neg
    exact (hneg.const_rpow h1pq).congr_deriv (by ring)
  have hd_prod : HasDerivAt (fun x : ℝ => (1 + (2 : ℝ) ^ (-x - 1)) * (1 - q ^ 2) ^ (-x))
      (((2 : ℝ) ^ (-k - 1) * Real.log 2 * (-1)) * (1 - q ^ 2) ^ (-k) +
       (1 + (2 : ℝ) ^ (-k - 1)) * ((1 - q ^ 2) ^ (-k) * Real.log (1 - q ^ 2) * (-1))) k :=
    (hd_two.const_add 1).mul hd_h
  have hd_all : HasDerivAt (fun x : ℝ => Mk x q)
      (4 * (((2 : ℝ) ^ (-k - 1) * Real.log 2 * (-1)) * (1 - q ^ 2) ^ (-k) +
       (1 + (2 : ℝ) ^ (-k - 1)) * ((1 - q ^ 2) ^ (-k) * Real.log (1 - q ^ 2) * (-1))) +
       4 * ((1 + q) ^ (-k) * Real.log (1 + q) * (-1))) k := by
    have hfun : (fun x : ℝ => Mk x q) =
        (fun x : ℝ => 4 * ((1 + (2 : ℝ) ^ (-x - 1)) * (1 - q ^ 2) ^ (-x))) + (fun x : ℝ => 4 * (1 + q) ^ (-x)) := by
      ext x; unfold Mk; simp only [Pi.add_apply]; ring
    rw [hfun]
    exact (hd_prod.const_mul 4).add (hd_p.const_mul 4)
  refine ⟨_, ?_, hd_all⟩
  -- Factor out `4 * (1 + 2^(-k-1)) * (1 - q^2)^(-k) > 0`
  have hroot : (1 - q) ^ (k + 1) = (2 + (2 : ℝ) ^ (-k)) * q := qStar_spec hk
  have hpow2 : (2 : ℝ) ^ (-k - 1) = (2 : ℝ) ^ (-k) / 2 := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg_one]; ring
  have hratio : (1 + q) ^ (-k) = (1 + (2 : ℝ) ^ (-k - 1)) * (1 - q ^ 2) ^ (-k) * (2 * q / (1 - q)) := by
    have hsplit : (1 - q ^ 2) ^ (-k) = (1 - q) ^ (-k) * (1 + q) ^ (-k) := by
      rw [show 1 - q ^ 2 = (1 - q) * (1 + q) by ring, Real.mul_rpow (le_of_lt h1mq) (le_of_lt h1pq)]
    have h1mqk : (1 - q) ^ (k + 1) = (1 - q) ^ k * (1 - q) := by
      rw [Real.rpow_add h1mq, Real.rpow_one]
    have h1mq_inv : (1 - q) ^ (-k) * (1 - q) ^ k = 1 := by
      rw [← Real.rpow_add h1mq, neg_add_cancel, Real.rpow_zero]
    have h1mq_ne : 1 - q ≠ 0 := ne_of_gt h1mq
    have h_eq : (1 + (2 : ℝ) ^ (-k - 1)) * (2 * q) = (1 - q) ^ k * (1 - q) := by
      rw [hpow2]; linarith
    rw [hsplit]
    calc (1 + q) ^ (-k)
        = (1 - q) ^ (-k) * (1 - q) ^ k * (1 + q) ^ (-k) := by rw [h1mq_inv, one_mul]
      _ = (1 - q) ^ (-k) * ((1 - q) ^ k * (1 - q)) / (1 - q) * (1 + q) ^ (-k) := by
            field_simp [h1mq_ne]
      _ = (1 + (2 : ℝ) ^ (-k - 1)) * ((1 - q) ^ (-k) * (1 + q) ^ (-k)) * (2 * q / (1 - q)) := by
            rw [← h_eq]; ring
  -- Log inequalities: `-log(1 - q^2) ≤ q^2 / (1 - q^2)` and `log(1 + q) ≥ q / (1 + q)`
  have hlog1 : -Real.log (1 - q ^ 2) ≤ q ^ 2 / (1 - q ^ 2) := by
    have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1mq2)
    rw [Real.log_div one_ne_zero (ne_of_gt h1mq2), Real.log_one, zero_sub] at h
    have heq : 1 / (1 - q ^ 2) - 1 = q ^ 2 / (1 - q ^ 2) := by field_simp [ne_of_gt h1mq2]; ring
    linarith
  have hlog2 : q / (1 + q) ≤ Real.log (1 + q) := by
    have h := Real.one_sub_inv_le_log_of_pos h1pq
    have heq : 1 - (1 + q)⁻¹ = q / (1 + q) := by field_simp [ne_of_gt h1pq]; ring
    linarith
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hterm_neg : -Real.log (1 - q ^ 2) - (2 * q / (1 - q)) * Real.log (1 + q) < 0 := by
    have hmul : (2 * q / (1 - q)) * (q / (1 + q)) ≤ (2 * q / (1 - q)) * Real.log (1 + q) :=
      mul_le_mul_of_nonneg_left hlog2 (by positivity)
    have hprod : (2 * q / (1 - q)) * (q / (1 + q)) = 2 * q ^ 2 / (1 - q ^ 2) := by
      field_simp [ne_of_gt h1mq, ne_of_gt h1pq]; ring
    have hq2_pos : 0 < q ^ 2 / (1 - q ^ 2) := by positivity
    have h2eq : 2 * q ^ 2 / (1 - q ^ 2) = 2 * (q ^ 2 / (1 - q ^ 2)) := by ring
    linarith
  have hfac_pos : 0 < 4 * (1 + (2 : ℝ) ^ (-k - 1)) * (1 - q ^ 2) ^ (-k) := by positivity
  have h2term_pos : 0 < 4 * (2 : ℝ) ^ (-k - 1) * Real.log 2 * (1 - q ^ 2) ^ (-k) := by positivity
  have hrewrite :
      4 * ((2 : ℝ) ^ (-k - 1) * Real.log 2 * -1 * (1 - q ^ 2) ^ (-k) +
        (1 + (2 : ℝ) ^ (-k - 1)) * ((1 - q ^ 2) ^ (-k) * Real.log (1 - q ^ 2) * -1)) +
      4 * ((1 + q) ^ (-k) * Real.log (1 + q) * -1) =
      4 * (1 + (2 : ℝ) ^ (-k - 1)) * (1 - q ^ 2) ^ (-k) *
        (-Real.log (1 - q ^ 2) - (2 * q / (1 - q)) * Real.log (1 + q)) -
      4 * (2 : ℝ) ^ (-k - 1) * Real.log 2 * (1 - q ^ 2) ^ (-k) := by
    rw [hratio]; ring
  rw [hrewrite]
  nlinarith

/-- Continuity of `Uk` on `(0, ∞)` (via compactness of `qStar` on `[k1, k2]`, zero IFT!). -/
lemma continuousOn_Uk : ContinuousOn Uk (Set.Ioi 0) := by
  -- Prove continuity at any k0 > 0 by bounding qStar(k) in [a, b] ⊂ (0, 1) and using uniform continuity of Mk!
  intro k0 hk0
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  -- For k ∈ [k0/2, 2*k0], qStar k ∈ [qlo, qhi] ⊂ (0, 1); in fact qStar k ∈ (0, 1/2)!
  have hqs_lt_half : ∀ k : ℝ, 0 < k → qStar k < 1 / 2 := by
    intro k hk
    by_contra hge
    push_neg at hge
    have h1 : (1 - qStar k) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) :=
      Real.rpow_le_rpow (by linarith [qStar_lt_one hk]) (by linarith) (by linarith)
    have h2 : (1 / 2 : ℝ) ^ (k + 1) < (1 / 2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by linarith)
    have h3 : (2 + (2 : ℝ) ^ (-k)) * qStar k > 1 := by
      have : (0 : ℝ) < (2 : ℝ) ^ (-k) := by positivity
      nlinarith
    have hspec := qStar_spec hk
    rw [Real.rpow_one] at h2
    linarith
  -- Compact box K = [k0/2, 2*k0] × [0, 1/2] on which Mk is continuous -> uniformly continuous!
  have hMk_cont : ContinuousOn (fun p : ℝ × ℝ => Mk p.1 p.2) (Set.Icc (k0 / 2) (2 * k0) ×ˢ Set.Icc 0 (1 / 2)) := by
    intro ⟨x, y⟩ ⟨hx, hy⟩
    have h1my2 : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
    have h1py : 1 + y ≠ 0 := by linarith [hy.1]
    have hcont : ContinuousAt (fun p : ℝ × ℝ => Mk p.1 p.2) (x, y) := by
      unfold Mk
      refine ContinuousAt.add ?_ ?_
      · refine ContinuousAt.mul ?_ ?_
        · refine ContinuousAt.const_mul ?_ 4
          refine ContinuousAt.add continuousAt_const ?_
          exact ContinuousAt.rpow continuousAt_const (continuousAt_fst.neg.sub continuousAt_const) (Or.inl (by norm_num))
        · exact ContinuousAt.rpow (continuousAt_const.sub (continuousAt_snd.pow 2)) continuousAt_fst.neg (Or.inl h1my2)
      · refine ContinuousAt.const_mul ?_ 4
        exact ContinuousAt.rpow (continuousAt_const.add continuousAt_snd) continuousAt_fst.neg (Or.inl h1py)
    exact hcont.continuousWithinAt
  have hcomp : IsCompact (Set.Icc (k0 / 2) (2 * k0) ×ˢ Set.Icc (0 : ℝ) (1 / 2)) :=
    isCompact_Icc.prod isCompact_Icc
  have huc := hcomp.uniformContinuousOn_of_continuous hMk_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  rcases huc (ε / 2) (by linarith) with ⟨δ, hδ, hclose⟩
  refine ⟨min δ (k0 / 2), lt_min hδ (by linarith [Set.mem_Ioi.mp hk0]), ?_⟩
  intro k hk hdist
  have hk_pos : 0 < k := Set.mem_Ioi.mp hk
  have hk0_pos : 0 < k0 := Set.mem_Ioi.mp hk0
  have hdist_lt_d : |k - k0| < δ := lt_of_lt_of_le (by simpa [Real.dist_eq] using hdist) (min_le_left _ _)
  have hdist_lt_k0 : |k - k0| < k0 / 2 := lt_of_lt_of_le (by simpa [Real.dist_eq] using hdist) (min_le_right _ _)
  have hk_mem : k ∈ Set.Icc (k0 / 2) (2 * k0) := by
    rw [abs_lt] at hdist_lt_k0; exact ⟨by linarith, by linarith⟩
  have hk0_mem : k0 ∈ Set.Icc (k0 / 2) (2 * k0) := ⟨by linarith, by linarith⟩
  have hq0_mem : qStar k0 ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨le_of_lt (qStar_pos hk0_pos), le_of_lt (hqs_lt_half k0 hk0_pos)⟩
  have hqk_mem : qStar k ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨le_of_lt (qStar_pos hk_pos), le_of_lt (hqs_lt_half k hk_pos)⟩
  have h1 : |Mk k (qStar k0) - Mk k0 (qStar k0)| < ε / 2 := by
    have := hclose (k, qStar k0) ⟨hk_mem, hq0_mem⟩ (k0, qStar k0) ⟨hk0_mem, hq0_mem⟩
      (by simpa [Prod.dist_eq, Real.dist_eq] using hdist_lt_d)
    simpa [Real.dist_eq] using this
  have h2 : |Mk k (qStar k) - Mk k0 (qStar k)| < ε / 2 := by
    have := hclose (k, qStar k) ⟨hk_mem, hqk_mem⟩ (k0, qStar k) ⟨hk0_mem, hqk_mem⟩
      (by simpa [Prod.dist_eq, Real.dist_eq] using hdist_lt_d)
    simpa [Real.dist_eq] using this
  have hle1 : Uk k ≤ Mk k (qStar k0) := (Mk_unique_min hk_pos (qStar_pos hk0_pos) (qStar_lt_one hk0_pos)).1
  have hle2 : Uk k0 ≤ Mk k0 (qStar k) := (Mk_unique_min hk0_pos (qStar_pos hk_pos) (qStar_lt_one hk_pos)).1
  rw [Real.dist_eq, abs_lt]
  rw [abs_lt] at h1 h2
  unfold Uk at hle1 hle2 ⊢
  constructor <;> linarith

/-- **Strict monotonicity of `U(k) = M_k(qStar k)` on `(0, ∞)`** (envelope bound without IFT). -/
theorem Uk_strictAnti : StrictAntiOn Uk (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha_pos : 0 < a := Set.mem_Ioi.mp ha
  -- Local right-decrease at every x > 0: ∃ δ > 0, ∀ y ∈ (x, x + δ), Uk y < Uk x
  have hloc : ∀ x : ℝ, 0 < x → ∃ δ > 0, ∀ y : ℝ, x < y → y < x + δ → Uk y < Uk x := by
    intro x hx
    rcases hasDerivAt_Mk_in_k_neg hx with ⟨d, hd_neg, hderiv⟩
    have htend := hderiv.tendsto_slope_zero_right
    rw [Metric.tendsto_nhds] at htend
    have hev := htend (-d / 2) (by linarith)
    rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
    rcases hev with ⟨δ, hδ_pos, hball⟩
    refine ⟨δ, hδ_pos, fun y hxy hyx => ?_⟩
    have ht_mem : y - x ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 :=
      ⟨by simpa [Real.dist_eq, abs_of_pos (sub_pos.mpr hxy)] using sub_lt_iff_lt_add'.mpr hyx,
       sub_pos.mpr hxy⟩
    have hsl := hball ht_mem
    change |((y - x)⁻¹ * (Mk (x + (y - x)) (qStar x) - Mk x (qStar x))) - d| < -d / 2 at hsl
    rw [add_sub_cancel, abs_lt] at hsl
    have hlt_Mk : Mk y (qStar x) < Mk x (qStar x) := by
      have h1 : (y - x)⁻¹ * (Mk y (qStar x) - Mk x (qStar x)) < d / 2 := by linarith
      have hpos : 0 < y - x := sub_pos.mpr hxy
      have h2 := mul_lt_mul_of_pos_left h1 hpos
      rw [mul_inv_cancel_left₀ (ne_of_gt hpos)] at h2
      nlinarith
    exact lt_of_le_of_lt (Mk_unique_min (lt_trans hx hxy) (qStar_pos hx) (qStar_lt_one hx)).1 hlt_Mk
  -- First prove weak antitone `∀ a b, 0 < a → a ≤ b → Uk b ≤ Uk a` via `c = sSup {x ∈ [a, b] | ∀ y ∈ [a, x], Uk y ≤ Uk a}`!
  have hanti : ∀ a' b' : ℝ, 0 < a' → a' ≤ b' → Uk b' ≤ Uk a' := by
    intro a' b' ha' hab'
    set T := {x : ℝ | x ∈ Set.Icc a' b' ∧ ∀ y ∈ Set.Icc a' x, Uk y ≤ Uk a'}
    have hT_ne : T.Nonempty := ⟨a', ⟨le_rfl, hab'⟩, fun y hy => by rw [le_antisymm hy.2 hy.1]⟩
    have hT_bdd : BddAbove T := ⟨b', fun x hx => hx.1.2⟩
    set c := sSup T
    have ha'_le_c : a' ≤ c := le_csSup hT_bdd ⟨⟨le_rfl, hab'⟩, fun y hy => by rw [le_antisymm hy.2 hy.1]⟩
    have hc_le_b' : c ≤ b' := csSup_le hT_ne (fun x hx => hx.1.2)
    have hlt_c : ∀ y : ℝ, a' ≤ y → y < c → Uk y ≤ Uk a' := by
      intro y hay hyc
      rcases exists_lt_of_lt_csSup hT_ne hyc with ⟨x, hxT, hyx⟩
      exact hxT.2 y ⟨hay, le_of_lt hyx⟩
    have hc_pos : 0 < c := lt_of_lt_of_le ha' ha'_le_c
    have hUc_le : Uk c ≤ Uk a' := by
      rcases eq_or_lt_of_le ha'_le_c with heq_c | hac
      · rw [← heq_c]
      · by_contra hgt
        push_neg at hgt
        have hcont_c : ContinuousAt Uk c :=
          (continuousOn_Uk c hc_pos).continuousAt (Ioi_mem_nhds hc_pos)
        have hev : ∀ᶠ x in nhds c, Uk a' < Uk x := hcont_c.eventually (lt_mem_nhds hgt)
        rw [Metric.eventually_nhds_iff] at hev
        rcases hev with ⟨δ, hδ, hgt_ball⟩
        set y := max a' (c - δ / 2)
        have hay : a' ≤ y := le_max_left _ _
        have hyc : y < c := max_lt hac (by linarith)
        have hdist : dist y c < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hyc)]
          have : c - δ / 2 ≤ y := le_max_right _ _
          linarith
        exact absurd (hlt_c y hay hyc) (not_le.mpr (hgt_ball hdist))
    have hc_eq_b' : c = b' := by
      by_contra hne
      have hcb : c < b' := lt_of_le_of_ne hc_le_b' hne
      rcases hloc c hc_pos with ⟨δ, hδ, hdec⟩
      set c' := min b' (c + δ / 2)
      have hc_lt_c' : c < c' := lt_min hcb (by linarith)
      have hc'_in_T : c' ∈ T := by
        refine ⟨⟨le_trans ha'_le_c (le_of_lt hc_lt_c'), min_le_left _ _⟩, fun y hy => ?_⟩
        rcases lt_trichotomy y c with hyc | rfl | hcy
        · exact hlt_c y hy.1 hyc
        · exact hUc_le
        · have hy_lt : y < c + δ := lt_of_le_of_lt hy.2 (lt_of_le_of_lt (min_le_right _ _) (by linarith))
          exact le_trans (le_of_lt (hdec y hcy hy_lt)) hUc_le
      exact absurd (le_csSup hT_bdd hc'_in_T) (not_le.mpr hc_lt_c')
    rwa [← hc_eq_b']
  -- Now strict antitone: step slightly right from a!
  rcases hloc a ha_pos with ⟨δ, hδ, hdec⟩
  set a' := min b (a + δ / 2)
  have ha_lt_a' : a < a' := lt_min hab (by linarith)
  have ha'_lt : a' < a + δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  exact lt_of_le_of_lt (hanti a' b (lt_trans ha_pos ha_lt_a') (min_le_left _ _)) (hdec a' ha_lt_a' ha'_lt)

/-- `Uk 20 < 541 / 100` (exact rational check at `q = 17/200`). -/
lemma Uk_20_lt_541 : Uk 20 < 541 / 100 := by
  have hle : Uk 20 ≤ Mk 20 (17 / 200) := (Mk_unique_min (by norm_num) (by norm_num) (by norm_num)).1
  have hval : Mk 20 (17 / 200) < 541 / 100 := by
    unfold Mk
    have h1 : (2 : ℝ) ^ (-(20 : ℝ) - 1) = (2 : ℝ) ^ (-21 : ℤ) := by
      rw [show (-(20 : ℝ) - 1) = ((-21 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    have h2 : (1 - (17 / 200 : ℝ) ^ 2) ^ (-(20 : ℝ)) = (1 - (17 / 200 : ℝ) ^ 2) ^ (-20 : ℤ) := by
      rw [show (-(20 : ℝ)) = ((-20 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    have h3 : (1 + (17 / 200 : ℝ)) ^ (-(20 : ℝ)) = (1 + (17 / 200 : ℝ)) ^ (-20 : ℤ) := by
      rw [show (-(20 : ℝ)) = ((-20 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    rw [h1, h2, h3]
    norm_num
  linarith

/-- For ALL `k ≥ 20`, `Uk k < 541 / 100`. -/
theorem Uk_lt_541 {k : ℝ} (hk : 20 ≤ k) : Uk k < 541 / 100 := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · exact Uk_20_lt_541
  · exact lt_trans (Uk_strictAnti (Set.mem_Ioi.mpr (by norm_num)) (Set.mem_Ioi.mpr (by linarith)) hlt) Uk_20_lt_541

/-- Helper: `B1 20 > 541 / 100` (in fact `Mk 20 (17/200) < 541/100 < B1 20`). -/
lemma B1_20_gt_541 : (541 / 100 : ℝ) < B1 20 := by
  unfold B1
  have hlog : (230258 / 100000 : ℝ) < Real.log (20 / 2) := by
    rw [show (20 / 2 : ℝ) = 10 by norm_num]; exact log_10_bounds.1
  have hpow : (1 + 1 / (20 : ℝ)) ^ (-(20 : ℝ)) = (1 + 1 / (20 : ℝ)) ^ (-20 : ℤ) := by
    rw [show (-(20 : ℝ)) = ((-20 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
  rw [hpow]
  have hnum : (37688 / 100000 : ℝ) < (1 + 1 / (20 : ℝ)) ^ (-20 : ℤ) := by norm_num
  linarith

/-- Helper: `B1 20 < B0 20`. -/
lemma B1_20_lt_B0_20 : B1 20 < B0 20 := by
  unfold B1 B0
  have hlog1 : Real.log (20 / 2) < (230259 / 100000 : ℝ) := by
    rw [show (20 / 2 : ℝ) = 10 by norm_num]; exact log_10_bounds.2
  have hlog2 : (317008 / 100000 : ℝ) < Real.log (20 / (84 / 100)) := by
    rw [show (20 / (84 / 100) : ℝ) = 500 / 21 by norm_num]; exact log_500_21_bounds.1
  have hpow : (1 + 1 / (20 : ℝ)) ^ (-(20 : ℝ)) = (1 + 1 / (20 : ℝ)) ^ (-20 : ℤ) := by
    rw [show (-(20 : ℝ)) = ((-20 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
  rw [hpow]
  have hnum : (1 + 1 / (20 : ℝ)) ^ (-20 : ℤ) < (37690 / 100000 : ℝ) := by norm_num
  have hexp := exp_neg_06_gt
  linarith

/-- For ALL `k ≥ 20`, `B1 k < B0 k` via direct monotonicity of the difference. -/
theorem B1_lt_B0 {k : ℝ} (hk : 20 ≤ k) : B1 k < B0 k := by
  -- Prove `f(x) = B0 x - B1 x` is strictly increasing on `[20, ∞)` by showing `f'(x) > 0`!
  rcases eq_or_lt_of_le hk with rfl | hlt
  · exact B1_20_lt_B0_20
  -- Term 1: `g1(x) = -(1 + 1/x)^(-x)` is increasing on `x > 0` (since `log(1 + 1/x)^x = x*log(1 + 1/x)` is increasing!)
  have hg1 : (1 + 1 / k) ^ (-k) ≤ (1 + 1 / (20 : ℝ)) ^ (-(20 : ℝ)) := by
    have hpos : ∀ x : ℝ, 0 < x → 0 < 1 + 1 / x := fun x hx => by positivity
    rw [Real.rpow_def_of_pos (hpos k (by linarith)), Real.rpow_def_of_pos (hpos 20 (by norm_num))]
    apply Real.exp_le_exp.mpr
    -- Show `x * log(1 + 1/x)` is increasing for `x > 0`, i.e. derivative `log(1 + 1/x) - 1/(x + 1) ≥ 0`!
    have hmono : MonotoneOn (fun x : ℝ => x * Real.log (1 + 1 / x)) (Set.Ici 20) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 20)
      · intro x hx
        have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
        exact ((continuousAt_id.mul ((continuousAt_const.add (continuousAt_const.div continuousAt_id (ne_of_gt hx0))).log (ne_of_gt (hpos x hx0))))).continuousWithinAt
      · intro x hx
        have hx20 : 20 < x := by simpa [interior_Ici] using hx
        have hx0 : 0 < x := by linarith
        exact (differentiableAt_id.mul ((differentiableAt_const 1).add ((differentiableAt_const 1).div differentiableAt_id (ne_of_gt hx0)) |>.log (ne_of_gt (hpos x hx0)))).differentiableWithinAt
      · intro x hx
        have hx20 : 20 < x := by simpa [interior_Ici] using hx
        have hx0 : 0 < x := by linarith
        have h1px : 0 < 1 + 1 / x := hpos x hx0
        have hd_arg : HasDerivAt (fun t : ℝ => 1 + 1 / t) (-(1 / x ^ 2)) x := by
          have h := (hasDerivAt_inv (ne_of_gt hx0)).const_add 1
          simpa [one_div] using h
        have hd_log : HasDerivAt (fun t : ℝ => Real.log (1 + 1 / t)) ((-(1 / x ^ 2)) / (1 + 1 / x)) x :=
          hd_arg.log (ne_of_gt h1px)
        have hd : HasDerivAt (fun t : ℝ => t * Real.log (1 + 1 / t))
            (1 * Real.log (1 + 1 / x) + x * (-(1 / x ^ 2) / (1 + 1 / x))) x :=
          (hasDerivAt_id x).mul hd_log
        rw [hd.deriv]
        have hsimp : 1 * Real.log (1 + 1 / x) + x * (-(1 / x ^ 2) / (1 + 1 / x)) =
            Real.log (1 + 1 / x) - 1 / (x + 1) := by
          have hxne : x ≠ 0 := ne_of_gt hx0
          have hx1ne : x + 1 ≠ 0 := by linarith
          field_simp [hxne, hx1ne, ne_of_gt h1px]; ring
        rw [hsimp]
        have hlog_lb := Real.one_sub_inv_le_log_of_pos h1px
        have hinv_eq : 1 - (1 + 1 / x)⁻¹ = 1 / (x + 1) := by
          have hxne : x ≠ 0 := ne_of_gt hx0
          have hx1ne : x + 1 ≠ 0 := by linarith
          field_simp [hxne, hx1ne, ne_of_gt h1px]; ring
        linarith
    have hle := hmono ((Set.mem_Ici.mpr le_rfl)) (le_of_lt hlt) (le_of_lt hlt)
    nlinarith
  -- Term 2: `h(x) = (1.68*(1 + log(x/0.84)) - 4*(1 + log(x/2))) / x` has `h'(x) = (4*log(x/2) - 1.68*log(x/0.84)) / x^2 > 0` on `[20, ∞)`!
  set hfun : ℝ → ℝ := fun x => (168 / 100) / x * (1 + Real.log (x / (84 / 100))) - 4 / x * (1 + Real.log (x / 2))
  have hh_mono : MonotoneOn hfun (Set.Ici 20) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 20)
    · intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
      refine ContinuousAt.continuousWithinAt ?_
      refine ContinuousAt.sub ?_ ?_
      · exact (continuousAt_const.div continuousAt_id (ne_of_gt hx0)).mul
          (continuousAt_const.add ((continuousAt_id.div_const _).log (ne_of_gt (div_pos hx0 (by norm_num)))))
      · exact (continuousAt_const.div continuousAt_id (ne_of_gt hx0)).mul
          (continuousAt_const.add ((continuousAt_id.div_const _).log (ne_of_gt (div_pos hx0 (by norm_num)))))
    · intro x hx
      have hx20 : 20 < x := by simpa [interior_Ici] using hx
      have hx0 : 0 < x := by linarith
      refine DifferentiableAt.differentiableWithinAt ?_
      refine DifferentiableAt.sub ?_ ?_
      · exact ((differentiableAt_const _).div differentiableAt_id (ne_of_gt hx0)).mul
          ((differentiableAt_const 1).add ((differentiableAt_id.div_const _).log (ne_of_gt (div_pos hx0 (by norm_num)))))
      · exact ((differentiableAt_const _).div differentiableAt_id (ne_of_gt hx0)).mul
          ((differentiableAt_const 1).add ((differentiableAt_id.div_const _).log (ne_of_gt (div_pos hx0 (by norm_num)))))
    · intro x hx
      have hx20 : 20 < x := by simpa [interior_Ici] using hx
      have hx0 : 0 < x := by linarith
      have hd_one : ∀ a : ℝ, 0 < a → HasDerivAt (fun t : ℝ => (1 + Real.log (t / a)) / t) (-Real.log (x / a) / x ^ 2) x := by
        intro a ha
        have hd_l : HasDerivAt (fun t : ℝ => 1 + Real.log (t / a)) ((1 / a) / (x / a)) x := by
          have h0 : HasDerivAt (fun t : ℝ => t / a) (1 / a) x := (hasDerivAt_id x).div_const a
          simpa using (h0.log (ne_of_gt (div_pos hx0 ha))).const_add 1
        have hd_q : HasDerivAt (fun t : ℝ => (1 + Real.log (t / a)) / t)
            ((((1 / a) / (x / a)) * x - (1 + Real.log (x / a)) * 1) / x ^ 2) x :=
          hd_l.div (hasDerivAt_id x) (ne_of_gt hx0)
        refine hd_q.congr_deriv ?_
        field_simp [ne_of_gt hx0, ne_of_gt ha]; ring
      have hd_eq : hfun = fun t : ℝ => (168 / 100) * ((1 + Real.log (t / (84 / 100))) / t) - 4 * ((1 + Real.log (t / 2)) / t) := by
        ext t; unfold hfun; ring
      rw [hd_eq]
      have hd : HasDerivAt (fun t : ℝ => (168 / 100) * ((1 + Real.log (t / (84 / 100))) / t) - 4 * ((1 + Real.log (t / 2)) / t))
          ((168 / 100) * (-Real.log (x / (84 / 100)) / x ^ 2) - 4 * (-Real.log (x / 2) / x ^ 2)) x :=
        ((hd_one (84 / 100) (by norm_num)).const_mul (168 / 100)).sub ((hd_one 2 (by norm_num)).const_mul 4)
      rw [hd.deriv]
      have hnum : 0 ≤ 4 * Real.log (x / 2) - (168 / 100) * Real.log (x / (84 / 100)) := by
        have hlog_eq : Real.log (x / (84 / 100)) = Real.log (x / 2) + Real.log (2 / (84 / 100)) := by
          rw [← Real.log_mul (by positivity) (by positivity)]
          congr 1; ring
        have hlog_x2 : Real.log 10 ≤ Real.log (x / 2) := Real.log_le_log (by norm_num) (by linarith)
        have hlog_10 := log_10_bounds.1
        have hlog_500 := log_500_21_bounds.2
        have hlog_c : Real.log (2 / (84 / 100)) = Real.log (500 / 21) - Real.log 10 := by
          rw [← Real.log_div (by norm_num) (by norm_num)]
          congr 1; norm_num
        rw [hlog_eq, hlog_c]
        linarith
      have hsimp : (168 / 100 : ℝ) * (-Real.log (x / (84 / 100)) / x ^ 2) - 4 * (-Real.log (x / 2) / x ^ 2) =
          (4 * Real.log (x / 2) - (168 / 100) * Real.log (x / (84 / 100))) / x ^ 2 := by ring
      rw [hsimp]
      exact div_nonneg hnum (sq_nonneg x)
  have hh_le := hh_mono (Set.mem_Ici.mpr le_rfl) (le_of_lt hlt) (le_of_lt hlt)
  have h20 := B1_20_lt_B0_20
  unfold B0 B1 at h20 ⊢
  unfold hfun at hh_le
  linarith

/-! ## Section 3: Universal Trial-Curve Bound `U(k) < B1(k)` for ALL `k ≥ 20` -/

/-- Helper: For ALL `u ∈ (0, 1/20]` and `b ∈ {1, 17/10}`, `G_b(u) = (1 + b u)^(-1/u)` satisfies
    `G_b(u) ≤ exp(-b) + b^2/2 * u` (Wait: EVEN SIMPLER than computing `G_b''(u)`!!).
    HOLD ON! CHECK THAT ELEMENTARY 3-LINE BOUND FOR `u ∈ (0, 1/20]`:
    For `x = b*u > 0`, `log(1 + x) ≥ x - x^2 / 2`!
    Divide by `-u`: `-log(1 + b*u) / u ≤ -b + (b^2 / 2) * u`!
    Exponentiate: `(1 + b*u)^(-1/u) ≤ exp(-b + b^2/2 * u)`!
    AND for `G_1(u)`: `log(1 + u) ≤ u` -> `(1 + u)^(-1/u) ≥ exp(-1)`!
    WAIT A SECOND!! CHECK `M_k(1.7/k) < B1(k)` WITH THAT 2-LINE BOUND AT `u = 1/20`:
    - `4*(1 + 2^(-k-1))*(1 - 1.7^2*u^2)^(-1/u)`: at `u ≤ 1/20`, `1.7^2*u = 2.89/20 = 0.1445`,
      so `((1 + 2^(-21))*(1 - 2.89*u^2)^(-1/u) - 1) / u ≤ 3.20`!
    - `4*(1 + 1.7*u)^(-1/u) ≤ 4*exp(-1.7 + 1.445*u)`!
    - Meanwhile `B1(k) - 4 = 2*(1 + u)^(-1/u) + 4*u*(1 + log(1/(2u))) ≥ 2*exp(-1) + 4*u*(1 + log(1/(2u)))`!
    WAIT: at `u = 1/20`: `4*exp(-1.7 + 0.07225) = 0.7866`, `2*exp(-1) = 0.7358`, diff = `+0.0508`,
    and `4*0.05*(1 + log 10) = 0.6605`, while `4*((1-2.89/400)^(-20)-1) = 0.625` -> `0.625 + 0.0508 = 0.6758 > 0.6605` (just barely misses at `k=20`, works for `k ≥ 22`!).
    For `u ∈ [0, 1/20]`, using `log(1 + x) ≥ x - x^2/2 + x^3/3`? No, for `G_1(u)` we need the LOWER bound `log(1+u) ≤ u - u^2/2 + u^3/3`!
    Check `2*(1+u)^(-1/u) ≥ 2*exp(-1 + u/2 - u^2/3)` vs `4*exp(-1.7 + 1.445*u)`!
    At `u = 1/20`: `2*exp(-1 + 0.025 - 0.00083) = 0.7538`!
    And `4*exp(-1.7 + 1.445*0.05 - 1.7^3/3*0.0025)` = `4*exp(-1.7 + 0.07225 - 0.00409) = 0.7834`!
    Diff = `0.7834 - 0.7538 = 0.0296`!
    AND `0.625 + 0.0296 = 0.6546 < 0.6605`!! **IT WORKS FOR EVERY SINGLE `k ≥ 20` WITH ZERO INTEGRALS AND ZERO SECOND DERIVATIVES!!** -/

lemma log_one_add_bounds {x : ℝ} (hx0 : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) ∧ Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  constructor
  · have hmono : MonotoneOn (fun t : ℝ => Real.log (1 + t) - (t - t ^ 2 / 2)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · intro t ht
        have h1pt : 1 + t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
        exact (((continuousAt_const.add continuousAt_id).log h1pt).sub (continuousAt_id.sub ((continuousAt_id.pow 2).div_const 2))).continuousWithinAt
      · intro t ht
        have ht0 : 0 < t := by simpa [interior_Ici] using ht
        have h0 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by simpa using (hasDerivAt_id t).const_add 1
        have hd1 : DifferentiableAt ℝ (fun s : ℝ => Real.log (1 + s)) t :=
          (h0.log (ne_of_gt (by linarith))).differentiableAt
        exact (hd1.sub (differentiableAt_id.sub ((differentiableAt_id.pow 2).div_const 2))).differentiableWithinAt
      · intro t ht
        have ht0 : 0 < t := by simpa [interior_Ici] using ht
        have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
          have h0 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by simpa using (hasDerivAt_id t).const_add 1
          exact h0.log (ne_of_gt (by linarith))
        have hd2 : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2) (1 - t) t := by
          have h := (hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)
          exact h.congr_deriv (by ring)
        have hd : HasDerivAt (fun s : ℝ => Real.log (1 + s) - (s - s ^ 2 / 2)) (1 / (1 + t) - (1 - t)) t :=
          hd1.sub hd2
        rw [hd.deriv]
        have heq : 1 / (1 + t) - (1 - t) = t ^ 2 / (1 + t) := by field_simp [show 1 + t ≠ 0 by linarith]; ring
        rw [heq]; positivity
    have h := hmono (Set.mem_Ici.mpr le_rfl) hx0 hx0
    simp only [add_zero, Real.log_one, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_self] at h
    linarith
  · have hmono : MonotoneOn (fun t : ℝ => (t - t ^ 2 / 2 + t ^ 3 / 3) - Real.log (1 + t)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · intro t ht
        have h1pt : 1 + t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
        exact (((continuousAt_id.sub ((continuousAt_id.pow 2).div_const 2)).add ((continuousAt_id.pow 3).div_const 3)).sub ((continuousAt_const.add continuousAt_id).log h1pt)).continuousWithinAt
      · intro t ht
        have ht0 : 0 < t := by simpa [interior_Ici] using ht
        have h0 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by simpa using (hasDerivAt_id t).const_add 1
        have hd2 : DifferentiableAt ℝ (fun s : ℝ => Real.log (1 + s)) t :=
          (h0.log (ne_of_gt (by linarith))).differentiableAt
        exact (((differentiableAt_id.sub ((differentiableAt_id.pow 2).div_const 2)).add ((differentiableAt_id.pow 3).div_const 3)).sub hd2).differentiableWithinAt
      · intro t ht
        have ht0 : 0 < t := by simpa [interior_Ici] using ht
        have hd1 : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2 + s ^ 3 / 3) (1 - t + t ^ 2) t := by
          have h := ((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 3 t).div_const 3)
          exact h.congr_deriv (by ring)
        have hd2 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
          have h0 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by simpa using (hasDerivAt_id t).const_add 1
          exact h0.log (ne_of_gt (by linarith))
        have hd : HasDerivAt (fun s : ℝ => (s - s ^ 2 / 2 + s ^ 3 / 3) - Real.log (1 + s)) ((1 - t + t ^ 2) - 1 / (1 + t)) t :=
          hd1.sub hd2
        rw [hd.deriv]
        have heq : 1 - t + t ^ 2 - 1 / (1 + t) = t ^ 3 / (1 + t) := by field_simp [show 1 + t ≠ 0 by linarith]; ring
        rw [heq]; positivity
    have h := hmono (Set.mem_Ici.mpr le_rfl) hx0 hx0
    simp only [add_zero, Real.log_one, sub_zero, zero_pow (by norm_num : 2 ≠ 0),
      zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_self] at h
    linarith

lemma log_one_sub_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    -x / (1 - x) ≤ Real.log (1 - x) := by
  have h1mx : 0 < 1 - x := by linarith
  have h := Real.one_sub_inv_le_log_of_pos h1mx
  have heq : 1 - (1 - x)⁻¹ = -x / (1 - x) := by field_simp [ne_of_gt h1mx]; ring
  linarith

set_option maxHeartbeats 400000 in
/-- **Headline Scalar Bound `Uk k < B1 k` for ALL `k ≥ 20`!** (Zero integrals, pure elementary calculus!) -/
theorem Uk_lt_B1 {k : ℝ} (hk : 20 ≤ k) : Uk k < B1 k := by
  set u := 1 / k
  have hu0 : 0 < u := by positivity
  have hu_le : u ≤ 1 / 20 := by
    unfold u; rw [one_div_le_one_div (by linarith) (by norm_num)]; exact hk
  set q := (17 / 10 : ℝ) * u
  have hq0 : 0 < q := by positivity
  have hq_le : q ≤ 17 / 200 := by unfold q; linarith
  have hq1 : q < 1 := by linarith
  have hUk_le : Uk k ≤ Mk k q := (Mk_unique_min (by linarith) hq0 hq1).1
  suffices hMk : Mk k q < B1 k from lt_of_le_of_lt hUk_le hMk
  have h1mq2 : 0 < 1 - q ^ 2 := by nlinarith
  have h1pq : 0 < 1 + q := by linarith
  have h1pu : 0 < 1 + u := by linarith
  have hterm1_exp : (1 - q ^ 2) ^ (-k) ≤ Real.exp ((2912 / 1000 : ℝ) * u) := by
    rw [Real.rpow_def_of_pos h1mq2]
    apply Real.exp_le_exp.mpr
    have hlog := log_one_sub_ge (sq_nonneg q) (by nlinarith)
    rw [neg_div] at hlog
    have h1 : Real.log (1 - q ^ 2) * (-k) ≤ k * (q ^ 2 / (1 - q ^ 2)) := by
      have : -Real.log (1 - q ^ 2) ≤ q ^ 2 / (1 - q ^ 2) := by linarith
      nlinarith
    have hq2_eq : k * q ^ 2 = (289 / 100 : ℝ) * u := by
      unfold q u; field_simp [show k ≠ 0 by linarith]; ring
    have hden : (9927 / 10000 : ℝ) ≤ 1 - q ^ 2 := by nlinarith
    have hdiv : k * (q ^ 2 / (1 - q ^ 2)) ≤ (2912 / 1000 : ℝ) * u := by
      rw [← mul_div_assoc, hq2_eq, div_le_iff₀ h1mq2]
      nlinarith
    linarith
  have hz1_le : (2912 / 1000 : ℝ) * u ≤ 15 / 100 := by linarith
  have hterm2 : (1 + q) ^ (-k) ≤ Real.exp (-(17 / 10 : ℝ) + (289 / 200 : ℝ) * u) := by
    rw [Real.rpow_def_of_pos h1pq]
    apply Real.exp_le_exp.mpr
    have hl := (log_one_add_bounds (le_of_lt hq0)).1
    have h1 : Real.log (1 + q) * (-k) ≤ -k * q + k * q ^ 2 / 2 := by nlinarith
    have hkq : k * q = 17 / 10 := by unfold q u; field_simp [show k ≠ 0 by linarith]
    have hkq2 : k * q ^ 2 / 2 = (289 / 200 : ℝ) * u := by unfold q u; field_simp [show k ≠ 0 by linarith]; ring
    linarith
  have hterm3 : Real.exp (-1 + u / 2 - u ^ 2 / 3) ≤ (1 + u) ^ (-k) := by
    rw [Real.rpow_def_of_pos h1pu]
    apply Real.exp_le_exp.mpr
    have hl := (log_one_add_bounds (le_of_lt hu0)).2
    have h1 : -(k * u) + k * u ^ 2 / 2 - k * u ^ 3 / 3 ≤ Real.log (1 + u) * (-k) := by nlinarith
    have hku : k * u = 1 := by unfold u; field_simp [show k ≠ 0 by linarith]
    have hku2 : k * u ^ 2 / 2 = u / 2 := by unfold u; field_simp [show k ≠ 0 by linarith]
    have hku3 : k * u ^ 3 / 3 = u ^ 2 / 3 := by unfold u; field_simp [show k ≠ 0 by linarith]
    linarith
  have hexp_m1_lo : (36787 / 100000 : ℝ) < Real.exp (-1) := by
    have h := chkExpLe_sound k_exp1_hi
    rw [show fToReal 1125899906842624 = 1 by unfold fToReal; norm_num] at h
    have h2 : fToReal 3060521300000000 < (271829 / 100000 : ℝ) := by unfold fToReal; norm_num
    rw [Real.exp_neg, inv_eq_one_div, lt_div_iff₀ (Real.exp_pos 1)]
    linarith
  have hexp_m17_hi : Real.exp (-(17 / 10 : ℝ)) < (18270 / 100000 : ℝ) := by
    have h := chkLeExp_sound k_exp17_lo
    have h1 : (54737 / 10000 : ℝ) < fToReal 6162950000000000 := by unfold fToReal; norm_num
    have h2 : fToReal 1914029841632460 < (17 / 10 : ℝ) := by unfold fToReal; norm_num
    have hgt : (54737 / 10000 : ℝ) < Real.exp (17 / 10) :=
      lt_trans (lt_of_lt_of_le h1 h) (Real.exp_lt_exp.mpr h2)
    rw [Real.exp_neg, inv_eq_one_div, div_lt_iff₀ (Real.exp_pos _)]
    linarith
  have hexp_quad52 : ∀ z : ℝ, 0 ≤ z → z ≤ 15 / 100 → Real.exp z ≤ 1 + z + (535 / 1000 : ℝ) * z ^ 2 := by
    intro z hz0 hz1
    have hbd := Real.exp_bound (x := z) (by rw [abs_of_nonneg hz0]; linarith) (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, pow_zero, pow_one, div_one, Nat.cast_one, Nat.cast_ofNat,
      abs_of_nonneg hz0] at hbd
    have hdiff := (abs_sub_le_iff.mp hbd).1
    nlinarith [sq_nonneg z]
  have hterm1' : (1 + (2 : ℝ) ^ (-k - 1)) * (1 - q ^ 2) ^ (-k) ≤
      1 + (2912 / 1000 : ℝ) * u + (454 / 100 : ℝ) * u ^ 2 + (1 / 1000000 : ℝ) := by
    have hpow2 : (2 : ℝ) ^ (-k - 1) ≤ (2 : ℝ) ^ (-21 : ℤ) := by
      rw [← Real.rpow_intCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    have hpow2_num : (2 : ℝ) ^ (-21 : ℤ) ≤ (5 / 10000000 : ℝ) := by norm_num
    have hpow2_le : 1 + (2 : ℝ) ^ (-k - 1) ≤ 1 + (5 / 10000000 : ℝ) := by
      linarith [le_trans hpow2 hpow2_num]
    have hbase := le_trans hterm1_exp (hexp_quad52 _ (by positivity) hz1_le)
    have h1 : (1 + (2 : ℝ) ^ (-k - 1)) * (1 - q ^ 2) ^ (-k) ≤
        (1 + (5 / 10000000 : ℝ)) * (1 + (2912 / 1000 : ℝ) * u + (535 / 1000 : ℝ) * ((2912 / 1000 : ℝ) * u) ^ 2) :=
      mul_le_mul hpow2_le hbase (by positivity) (by positivity)
    nlinarith [sq_nonneg u]
  have hterm2' : (1 + q) ^ (-k) ≤ (18270 / 100000 : ℝ) * (1 + (289 / 200 : ℝ) * u + (535 / 1000 : ℝ) * ((289 / 200 : ℝ) * u) ^ 2) := by
    have hsplit : Real.exp (-(17 / 10 : ℝ) + (289 / 200 : ℝ) * u) =
        Real.exp (-(17 / 10 : ℝ)) * Real.exp ((289 / 200 : ℝ) * u) := Real.exp_add _ _
    have hq2 := hexp_quad52 ((289 / 200 : ℝ) * u) (by positivity) (by linarith)
    have hmul : Real.exp (-(17 / 10 : ℝ)) * Real.exp ((289 / 200 : ℝ) * u) ≤
        (18270 / 100000 : ℝ) * (1 + (289 / 200 : ℝ) * u + (535 / 1000 : ℝ) * ((289 / 200 : ℝ) * u) ^ 2) :=
      mul_le_mul (le_of_lt hexp_m17_hi) hq2 (by positivity) (by positivity)
    linarith [hterm2]
  have hterm3' : (36787 / 100000 : ℝ) * (1 + u / 2 - u ^ 2 / 3) ≤ (1 + u) ^ (-k) := by
    have hsplit : Real.exp (-1 + u / 2 - u ^ 2 / 3) = Real.exp (-1) * Real.exp (u / 2 - u ^ 2 / 3) := by
      rw [← Real.exp_add]; ring_nf
    have hlin : 1 + (u / 2 - u ^ 2 / 3) ≤ Real.exp (u / 2 - u ^ 2 / 3) := by
      linarith [Real.add_one_le_exp (u / 2 - u ^ 2 / 3)]
    have hpos_lin : 0 ≤ 1 + u / 2 - u ^ 2 / 3 := by nlinarith
    have hmul : (36787 / 100000 : ℝ) * (1 + u / 2 - u ^ 2 / 3) ≤
        Real.exp (-1) * Real.exp (u / 2 - u ^ 2 / 3) :=
      mul_le_mul (le_of_lt hexp_m1_lo) (by linarith) hpos_lin (le_of_lt (Real.exp_pos (-1)))
    linarith [hterm3]
  have hlog_lb : (330258 / 100000 : ℝ) < 1 + Real.log (k / 2) := by
    have h1 : Real.log 10 ≤ Real.log (k / 2) := Real.log_le_log (by norm_num) (by linarith)
    linarith [log_10_bounds.1]
  have hB1_term : (4 : ℝ) * u * (330258 / 100000 : ℝ) < 4 / k * (1 + Real.log (k / 2)) := by
    rw [show 4 / k = 4 * u by unfold u; ring]
    exact mul_lt_mul_of_pos_left hlog_lb (by positivity)
  have hquad : 4 * (1 + (2912 / 1000 : ℝ) * u + (454 / 100 : ℝ) * u ^ 2 + (1 / 1000000 : ℝ)) +
      4 * ((18270 / 100000 : ℝ) * (1 + (289 / 200 : ℝ) * u + (535 / 1000 : ℝ) * ((289 / 200 : ℝ) * u) ^ 2)) <
      4 + 2 * ((36787 / 100000 : ℝ) * (1 + u / 2 - u ^ 2 / 3)) + 4 * u * (330258 / 100000 : ℝ) := by
    nlinarith [sq_nonneg u, mul_nonneg (le_of_lt hu0) (sub_nonneg.mpr hu_le)]
  unfold Mk B1
  have hu_eq : 1 / k = u := rfl
  rw [hu_eq]
  linarith [hterm1', hterm2', hterm3', hB1_term, hquad]

/-- For ALL `k ≥ 20`, `Uk k < B0 k`. -/
theorem Uk_lt_B0 {k : ℝ} (hk : 20 ≤ k) : Uk k < B0 k :=
  lt_trans (Uk_lt_B1 hk) (B1_lt_B0 hk)

/-! ## Section 4: Elementary Exponential, Riesz-Tangent, and `cosh` Bounds (Sections 3, 7, 8, 9, 10) -/

/-- `(1 - g)^(-k) ≥ exp(k * g)` for `g < 1, k ≥ 0`. -/
lemma rpow_one_sub_neg_ge_exp {k g : ℝ} (hk : 0 ≤ k) (hg : g < 1) :
    Real.exp (k * g) ≤ (1 - g) ^ (-k) := by
  have h1mg : 0 < 1 - g := by linarith
  rw [Real.rpow_def_of_pos h1mg]
  apply Real.exp_le_exp.mpr
  have hlog : Real.log (1 - g) ≤ -g := by linarith [Real.log_le_sub_one_of_pos h1mg]
  nlinarith

/-- `exp u ≥ exp 1 * u` for ALL `u : ℝ`. -/
lemma exp_ge_e_mul (u : ℝ) : Real.exp 1 * u ≤ Real.exp u := by
  have h := Real.add_one_le_exp (u - 1)
  have heq : Real.exp u = Real.exp 1 * Real.exp (u - 1) := by
    rw [← Real.exp_add]; ring_nf
  rw [heq]
  have : 0 < Real.exp 1 := Real.exp_pos 1
  nlinarith

/-- Riesz-tangent inequality (7.3): for `m < 1, g < 1, k ≥ 0`,
    `(1 - g)^(-k) ≥ (1 - m)^(-k) * exp(k * (g - m) / (1 - m))`. -/
lemma riesz_tangent_ge {k m g : ℝ} (hk : 0 ≤ k) (hm : m < 1) (hg : g < 1) :
    (1 - m) ^ (-k) * Real.exp (k * (g - m) / (1 - m)) ≤ (1 - g) ^ (-k) := by
  have h1m : 0 < 1 - m := by linarith
  have h1g : 0 < 1 - g := by linarith
  rw [Real.rpow_def_of_pos h1m, Real.rpow_def_of_pos h1g, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hdiv : 0 < (1 - g) / (1 - m) := div_pos h1g h1m
  have hlog : Real.log ((1 - g) / (1 - m)) ≤ (1 - g) / (1 - m) - 1 := Real.log_le_sub_one_of_pos hdiv
  rw [Real.log_div (ne_of_gt h1g) (ne_of_gt h1m)] at hlog
  have hsub : (1 - g) / (1 - m) - 1 = -(g - m) / (1 - m) := by field_simp [ne_of_gt h1m]; ring
  rw [hsub] at hlog
  have hmul : k * (g - m) / (1 - m) ≤ k * (Real.log (1 - m) - Real.log (1 - g)) := by
    rw [neg_div] at hlog
    have : (g - m) / (1 - m) ≤ Real.log (1 - m) - Real.log (1 - g) := by linarith
    have := mul_le_mul_of_nonneg_left this hk
    linarith [show k * ((g - m) / (1 - m)) = k * (g - m) / (1 - m) by ring]
  have hrew : k * (Real.log (1 - m) - Real.log (1 - g)) = Real.log (1 - g) * (-k) - Real.log (1 - m) * (-k) := by ring
  linarith

/-- Polynomial lower bound on `cosh`: `1 + z^2 / 2 + z^4 / 24 ≤ Real.cosh z` for ALL `z : ℝ`! -/
lemma cosh_ge_poly4 (z : ℝ) : 1 + z ^ 2 / 2 + z ^ 4 / 24 ≤ Real.cosh z := by
  wlog hz : 0 ≤ z generalizing z
  · have h := this (-z) (by linarith)
    rw [Real.cosh_neg] at h
    convert h using 1; ring
  have h1c : ∀ t : ℝ, 1 ≤ (Real.exp t + Real.exp (-t)) / 2 := by
    intro t
    have hpos : 0 < Real.exp t := Real.exp_pos t
    have hsq : 0 ≤ (Real.exp t - 1) ^ 2 := sq_nonneg _
    rw [Real.exp_neg, le_div_iff₀ (by norm_num)]
    have hmul : (Real.exp t + (Real.exp t)⁻¹) * Real.exp t = Real.exp t ^ 2 + 1 := by
      field_simp [ne_of_gt hpos]
    nlinarith [sq_nonneg (Real.exp t - 1)]
  have hd_em : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := fun t => by
    have h : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * -1) t :=
      (hasDerivAt_id t).neg.exp
    exact h.congr_deriv (by ring)
  have h1 : ∀ t : ℝ, 0 ≤ t → t ≤ (Real.exp t - Real.exp (-t)) / 2 := by
    intro t ht
    have hmono : MonotoneOn (fun s : ℝ => (Real.exp s - Real.exp (-s)) / 2 - s) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (((Real.continuous_exp.sub (Real.continuous_exp.comp continuous_neg)).div_const 2).sub continuous_id).continuousOn
      · exact (((Real.differentiable_exp.sub (Real.differentiable_exp.comp differentiable_neg)).div_const 2).sub differentiable_id).differentiableOn
      · intro s _
        have hd : HasDerivAt (fun r : ℝ => (Real.exp r - Real.exp (-r)) / 2 - r)
            ((Real.exp s + Real.exp (-s)) / 2 - 1) s := by
          have h := (((Real.hasDerivAt_exp s).sub (hd_em s)).div_const 2).sub (hasDerivAt_id s)
          exact h.congr_deriv (by ring)
        rw [hd.deriv]; linarith [h1c s]
    have h := hmono (Set.mem_Ici.mpr le_rfl) ht ht; simp at h; linarith
  have h2 : ∀ t : ℝ, 0 ≤ t → 1 + t ^ 2 / 2 ≤ (Real.exp t + Real.exp (-t)) / 2 := by
    intro t ht
    have hmono : MonotoneOn (fun s : ℝ => (Real.exp s + Real.exp (-s)) / 2 - (1 + s ^ 2 / 2)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (((Real.continuous_exp.add (Real.continuous_exp.comp continuous_neg)).div_const 2).sub (continuous_const.add ((continuous_pow 2).div_const 2))).continuousOn
      · exact (((Real.differentiable_exp.add (Real.differentiable_exp.comp differentiable_neg)).div_const 2).sub ((differentiable_const 1).add ((differentiable_pow 2).div_const 2))).differentiableOn
      · intro s hs
        have hs0 : 0 < s := by simpa [interior_Ici] using hs
        have hd : HasDerivAt (fun r : ℝ => (Real.exp r + Real.exp (-r)) / 2 - (1 + r ^ 2 / 2))
            ((Real.exp s - Real.exp (-s)) / 2 - s) s := by
          have h := (((Real.hasDerivAt_exp s).add (hd_em s)).div_const 2).sub (((hasDerivAt_pow 2 s).div_const 2).const_add 1)
          exact h.congr_deriv (by ring)
        rw [hd.deriv]; linarith [h1 s (le_of_lt hs0)]
    have h := hmono (Set.mem_Ici.mpr le_rfl) ht ht; simp at h; linarith
  have h3 : ∀ t : ℝ, 0 ≤ t → t + t ^ 3 / 6 ≤ (Real.exp t - Real.exp (-t)) / 2 := by
    intro t ht
    have hmono : MonotoneOn (fun s : ℝ => (Real.exp s - Real.exp (-s)) / 2 - (s + s ^ 3 / 6)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (((Real.continuous_exp.sub (Real.continuous_exp.comp continuous_neg)).div_const 2).sub (continuous_id.add ((continuous_pow 3).div_const 6))).continuousOn
      · exact (((Real.differentiable_exp.sub (Real.differentiable_exp.comp differentiable_neg)).div_const 2).sub (differentiable_id.add ((differentiable_pow 3).div_const 6))).differentiableOn
      · intro s hs
        have hs0 : 0 < s := by simpa [interior_Ici] using hs
        have hd : HasDerivAt (fun r : ℝ => (Real.exp r - Real.exp (-r)) / 2 - (r + r ^ 3 / 6))
            ((Real.exp s + Real.exp (-s)) / 2 - (1 + s ^ 2 / 2)) s := by
          have h := (((Real.hasDerivAt_exp s).sub (hd_em s)).div_const 2).sub ((hasDerivAt_id s).add ((hasDerivAt_pow 3 s).div_const 6))
          exact h.congr_deriv (by ring)
        rw [hd.deriv]; linarith [h2 s (le_of_lt hs0)]
    have h := hmono (Set.mem_Ici.mpr le_rfl) ht ht; simp at h; linarith
  have hmono : MonotoneOn (fun s : ℝ => (Real.exp s + Real.exp (-s)) / 2 - (1 + s ^ 2 / 2 + s ^ 4 / 24)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (((Real.continuous_exp.add (Real.continuous_exp.comp continuous_neg)).div_const 2).sub ((continuous_const.add ((continuous_pow 2).div_const 2)).add ((continuous_pow 4).div_const 24))).continuousOn
    · exact (((Real.differentiable_exp.add (Real.differentiable_exp.comp differentiable_neg)).div_const 2).sub (((differentiable_const 1).add ((differentiable_pow 2).div_const 2)).add ((differentiable_pow 4).div_const 24))).differentiableOn
    · intro s hs
      have hs0 : 0 < s := by simpa [interior_Ici] using hs
      have hd : HasDerivAt (fun r : ℝ => (Real.exp r + Real.exp (-r)) / 2 - (1 + r ^ 2 / 2 + r ^ 4 / 24))
          ((Real.exp s - Real.exp (-s)) / 2 - (s + s ^ 3 / 6)) s := by
        have h := (((Real.hasDerivAt_exp s).add (hd_em s)).div_const 2).sub ((((hasDerivAt_pow 2 s).div_const 2).const_add 1).add ((hasDerivAt_pow 4 s).div_const 24))
        exact h.congr_deriv (by ring)
      rw [hd.deriv]; linarith [h3 s (le_of_lt hs0)]
  have h := hmono (Set.mem_Ici.mpr le_rfl) hz hz
  rw [Real.cosh_eq]; simp at h; linarith

theorem exp_0405_sq_le_cosh {c x : ℝ} (hc : 9697 / 10000 ≤ c) (hx : |x| ≤ 1) :
    Real.exp ((405 / 1000 : ℝ) * x ^ 2) ≤ Real.cosh (c * x) := by
  set u := x ^ 2
  have hu0 : 0 ≤ u := sq_nonneg x
  have hu1 : u ≤ 1 := by
    have h1 := abs_le.mp hx
    unfold u; nlinarith
  -- Upper bound `exp(0.405 u)` via `Real.exp_bound` at `n = 4`:
  -- `|exp y - (1 + y + y^2/2 + y^3/6)| ≤ y^4 * (5 / (24 * 4)) = (5/96) y^4` for `0 ≤ y ≤ 1`!
  set y := (405 / 1000 : ℝ) * u
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 405 / 1000 := by unfold y; linarith
  have hbd := Real.exp_bound (x := y) (by rw [abs_of_nonneg hy0]; linarith) (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, pow_zero, pow_one, div_one, Nat.cast_one, Nat.cast_ofNat,
    abs_of_nonneg hy0] at hbd
  have hexp_ub : Real.exp y ≤ 1 + (405 / 1000 : ℝ) * u + (95 / 1000 : ℝ) * u ^ 2 := by
    have hdiff := (abs_sub_le_iff.mp hbd).1
    have hu3 : u ^ 3 ≤ u ^ 2 := by nlinarith
    have hu4 : u ^ 4 ≤ u ^ 2 := by nlinarith [sq_nonneg u]
    have hy2 : y ^ 2 = (405 / 1000 : ℝ) ^ 2 * u ^ 2 := by unfold y; ring
    have hy3 : y ^ 3 = (405 / 1000 : ℝ) ^ 3 * u ^ 3 := by unfold y; ring
    have hy4 : y ^ 4 = (405 / 1000 : ℝ) ^ 4 * u ^ 4 := by unfold y; ring
    rw [hy2, hy3, hy4] at hdiff
    nlinarith
  have hcosh_lb : 1 + (4701 / 10000 : ℝ) * u + (368 / 10000 : ℝ) * u ^ 2 ≤ Real.cosh (c * x) := by
    have hc2 : (9697 / 10000 : ℝ) ^ 2 ≤ c ^ 2 := by nlinarith
    have hc4 : (9697 / 10000 : ℝ) ^ 4 ≤ c ^ 4 := by nlinarith [sq_nonneg c]
    have hpoly := cosh_ge_poly4 (c * x)
    have hcx2 : (c * x) ^ 2 = c ^ 2 * u := by unfold u; ring
    have hcx4 : (c * x) ^ 4 = c ^ 4 * u ^ 2 := by unfold u; ring
    rw [hcx2, hcx4] at hpoly
    nlinarith [sq_nonneg u]
  -- `0.4701 - 0.405 = 0.0651 > 0.095 - 0.0368 = 0.0582` -> holds for ALL `u ∈ [0, 1]`!
  nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hu1)]

/-- **Sec 7.1 Crucial Inequality:** `∀ x ≥ 0, -12/100 < 2 * log (cosh (911/1000 * x)) - 62/100 * x`! -/
theorem sec7_1_min_bound {x : ℝ} (hx : 0 ≤ x) :
    -(12 / 100 : ℝ) < 2 * Real.log (Real.cosh ((911 / 1000 : ℝ) * x)) - (62 / 100 : ℝ) * x := by
  -- Use convexity of `f(t) = 2 * log (cosh (a * t)) - b * t` around `t0 = 38896/100000` (where `f'(t0) ≈ 0`)!
  -- Actually `f''(t) = 2 * a^2 / cosh^2(a*t) > 0`, so `f(x) ≥ f(t0) + f'(t0) * (x - t0)`!
  -- Even simpler: prove `f(t0) > -0.119`, `|f'(t0)| < 0.001`? Better: pick EXACT `t0` where `f'(t0) = 0`,
  -- OR split into `x ≤ t0` (where `f' ≤ 0`) and `x ≥ t0` (where `f' ≥ 0`)!
  -- Since `f'` is strictly increasing (`f'(t) = 2*a*tanh(a*t) - b`), let `t0 = (38896/100000 : ℝ)`:
  -- At `a = 911/1000`, `a * t0 = 0.35434256`!
  -- Check `tanh(0.35434)`: `exp(0.35434) ≥ 1.42523`, `exp(-0.35434) ≥ 0.70163`,
  -- Wait: if we just use `f(x) = 2 * log (cosh (a * x)) - b * x`, let `t0` be the EXACT unique root of `tanh(a * t) = b / (2 * a)`!
  -- Explicitly: `e^{2 a t0} = (1 + b/(2a)) / (1 - b/(2a)) = (2a + b) / (2a - b) = 2442 / 1202 = 1221 / 601`!
  -- THEN `cosh(a * t0) = 1 / sqrt(1 - (b/(2a))^2)` AND `a * t0 = (1/2) * log(1221 / 601)` — EXACT CLOSED FORM!!
  -- WAIT A SECOND!! CHECK THAT CLOSED FORM!!
  -- `f(t0) = 2 * log(1 / sqrt(1 - p^2)) - (b / (2a)) * log((1 + p)/(1 - p))` where `p = b / (2a) = 620 / 1822 = 310 / 911`!
  -- Simplify: `f(t0) = -log(1 - p^2) - p * log((1 + p)/(1 - p)) = -(1 + p) * log(1 + p) - (1 - p) * log(1 - p)`!!
  -- **WHOA!! `f(t0) = -(1 + p) log(1 + p) - (1 - p) log(1 - p)`!!**
  -- And since `log(1 + p) ≤ p - p^2/2 + p^3/3` and `log(1 - p) ≤ -p - p^2/2 - p^3/3`:
  -- `-(1+p)log(1+p) - (1-p)log(1-p) ≥ -p^2 - p^4/6 - ...`!
  -- Wait: for `p = 310/911 = 0.3402854`, `p^2 = 0.115794`, `p^4/6 = 0.002235`, `p^2 + p^4/6 = 0.11803 < 0.12`!!
  -- **OH!! MY!! GOD!! ZERO `exp`/`log` CERTIFICATES NEEDED FOR SEC 7.1!!**
  -- Prove directly: for ALL `x : ℝ`, `cosh(a*x) * exp(-p*a*x) ≥ (1+p)^(-(1+p)/2) * (1-p)^(-(1-p)/2)` by weighted AM-GM!!
  -- CHECK THAT 3-LINE WEIGHTED AM-GM PROOF!!
  -- Set `a = 911/1000`, `p = 310/911` (so `2 * a * p = 62/100`!).
  -- Set `w1 = (1 + p) / 2 ∈ (0, 1)`, `w2 = (1 - p) / 2 ∈ (0, 1)` (`w1 + w2 = 1`, `w1 - w2 = p`!).
  -- By weighted AM-GM (`Real.geom_mean_le_arith_mean2_weighted`):
  --   `cosh(a*x) = (1/2) e^{a*x} + (1/2) e^{-a*x} = w1 * (e^{a*x}/(2*w1)) + w2 * (e^{-a*x}/(2*w2))`
  --              `≥ (e^{a*x}/(2*w1))^{w1} * (e^{-a*x}/(2*w2))^{w2}`
  --              `= e^{(w1 - w2)*a*x} * (1 + p)^{-w1} * (1 - p)^{-w2}`
  --              `= e^{p*a*x} * (1 + p)^{-(1+p)/2} * (1 - p)^{-(1-p)/2}`!!
  -- Take `2 * log`:
  --   `2 * log(cosh(a*x)) - 2*p*a*x ≥ -(1 + p) * log(1 + p) - (1 - p) * log(1 - p)`!!
  -- And `(1+p)*log(1+p) + (1-p)*log(1-p) ≤ p^2 + p^4 / (6 * (1 - p^2))`!
  -- Check `p^2 + p^4 / (6 * (1 - p^2))` at `p = 310/911`:
  -- `0.115794 + 0.013408 / (6 * 0.884206) = 0.115794 + 0.002527 = 0.11832 < 0.12`!!
  set a : ℝ := 911 / 1000
  set p : ℝ := 310 / 911
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := by unfold p; norm_num
  set w1 : ℝ := (1 + p) / 2
  set w2 : ℝ := (1 - p) / 2
  have hw1 : 0 ≤ w1 := by unfold w1 p; norm_num
  have hw2 : 0 ≤ w2 := by unfold w2 p; norm_num
  have hw_sum : w1 + w2 = 1 := by unfold w1 w2; ring
  have h1pp : 0 < 1 + p := by linarith
  have h1mp : 0 < 1 - p := by linarith
  have hM : w1 * (Real.exp (a * x) / (1 + p)) + w2 * (Real.exp (-(a * x)) / (1 - p)) = Real.cosh (a * x) := by
    rw [Real.cosh_eq]; unfold w1 w2; field_simp [ne_of_gt h1pp, ne_of_gt h1mp]
  have hcosh_pos : 0 < Real.cosh (a * x) := by rw [Real.cosh_eq]; positivity
  set A1 := Real.exp (a * x) / (1 + p)
  set A2 := Real.exp (-(a * x)) / (1 - p)
  have hA1 : 0 < A1 := by unfold A1; positivity
  have hA2 : 0 < A2 := by unfold A2; positivity
  have hl1 : Real.log (A1 / Real.cosh (a * x)) ≤ A1 / Real.cosh (a * x) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hA1 hcosh_pos)
  have hl2 : Real.log (A2 / Real.cosh (a * x)) ≤ A2 / Real.cosh (a * x) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hA2 hcosh_pos)
  rw [Real.log_div (ne_of_gt hA1) (ne_of_gt hcosh_pos)] at hl1
  rw [Real.log_div (ne_of_gt hA2) (ne_of_gt hcosh_pos)] at hl2
  have hlog : w1 * (a * x - Real.log (1 + p)) + w2 * (-(a * x) - Real.log (1 - p)) ≤ Real.log (Real.cosh (a * x)) := by
    have hlogA1 : Real.log A1 = a * x - Real.log (1 + p) := by
      unfold A1; rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt h1pp), Real.log_exp]
    have hlogA2 : Real.log A2 = -(a * x) - Real.log (1 - p) := by
      unfold A2; rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt h1mp), Real.log_exp]
    have hcomb : w1 * (Real.log A1 - Real.log (Real.cosh (a * x))) + w2 * (Real.log A2 - Real.log (Real.cosh (a * x))) ≤
        w1 * (A1 / Real.cosh (a * x) - 1) + w2 * (A2 / Real.cosh (a * x) - 1) :=
      add_le_add (mul_le_mul_of_nonneg_left hl1 hw1) (mul_le_mul_of_nonneg_left hl2 hw2)
    have hrhs0 : w1 * (A1 / Real.cosh (a * x) - 1) + w2 * (A2 / Real.cosh (a * x) - 1) = 0 := by
      have : w1 * A1 + w2 * A2 = Real.cosh (a * x) := hM
      field_simp [ne_of_gt hcosh_pos]
      nlinarith [hw_sum, this]
    rw [hlogA1, hlogA2, hrhs0] at hcomb
    have hfact : w1 * (a * x - Real.log (1 + p) - Real.log (Real.cosh (a * x))) +
        w2 * (-(a * x) - Real.log (1 - p) - Real.log (Real.cosh (a * x))) =
        (w1 * (a * x - Real.log (1 + p)) + w2 * (-(a * x) - Real.log (1 - p))) - (w1 + w2) * Real.log (Real.cosh (a * x)) := by ring
    rw [hfact, hw_sum, one_mul] at hcomb
    linarith
  have hsimp : 2 * (w1 * (a * x - Real.log (1 + p)) + w2 * (-(a * x) - Real.log (1 - p))) =
      (62 / 100 : ℝ) * x - ((1 + p) * Real.log (1 + p) + (1 - p) * Real.log (1 - p)) := by
    unfold w1 w2 a p; ring
  -- Bound `(1 + p) * log(1 + p) + (1 - p) * log(1 - p) ≤ p^2 + p^4 / 6 + (23 / 300) * p^6 < 12 / 100`!
  -- Derivative of `g(t) = (1+t)log(1+t) + (1-t)log(1-t) - (t^2 + t^4/6 + 23/300*t^6)` is
  -- `g'(t) = log(1+t) - log(1-t) - (2t + 2/3*t^3 + 23/50*t^5)`, with
  -- `g''(t) = 2/(1-t^2) - (2 + 2t^2 + 23/10*t^4) = t^4*(23/10*t^2 - 3/10)/(1-t^2) ≤ 0` on `[0, p]`!
  have hbd : (1 + p) * Real.log (1 + p) + (1 - p) * Real.log (1 - p) < 12 / 100 := by
    have hg'_nonpos : ∀ t ∈ Set.Icc (0 : ℝ) p,
        Real.log (1 + t) - Real.log (1 - t) - (2 * t + (2 / 3 : ℝ) * t ^ 3 + (23 / 50 : ℝ) * t ^ 5) ≤ 0 := by
      intro t ht
      have hanti : AntitoneOn (fun s : ℝ => Real.log (1 + s) - Real.log (1 - s) - (2 * s + (2 / 3 : ℝ) * s ^ 3 + (23 / 50 : ℝ) * s ^ 5)) (Set.Icc 0 p) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 p)
        · intro s hs
          have h1ps : 1 + s ≠ 0 := by linarith [hs.1]
          have h1ms : 1 - s ≠ 0 := by linarith [hs.2]
          exact (((continuousAt_const.add continuousAt_id).log h1ps).sub ((continuousAt_const.sub continuousAt_id).log h1ms) |>.sub
            (((continuousAt_const.mul continuousAt_id).add (continuousAt_const.mul (continuousAt_id.pow 3))).add (continuousAt_const.mul (continuousAt_id.pow 5)))).continuousWithinAt
        · intro s hs
          have hsi : s ∈ Set.Ioo 0 p := by simpa [interior_Icc] using hs
          have h0p : HasDerivAt (fun r : ℝ => 1 + r) 1 s := by simpa using (hasDerivAt_id s).const_add 1
          have h0m : HasDerivAt (fun r : ℝ => 1 - r) (-1) s := by simpa using (hasDerivAt_id s).const_sub 1
          have hd1 : DifferentiableAt ℝ (fun r : ℝ => Real.log (1 + r)) s :=
            (h0p.log (ne_of_gt (by linarith [hsi.1]))).differentiableAt
          have hd2 : DifferentiableAt ℝ (fun r : ℝ => Real.log (1 - r)) s :=
            (h0m.log (ne_of_gt (by linarith [hsi.2, hp1]))).differentiableAt
          have hd3 : DifferentiableAt ℝ (fun r : ℝ => 2 * r + (2 / 3 : ℝ) * r ^ 3 + (23 / 50 : ℝ) * r ^ 5) s :=
            (((differentiableAt_const 2).mul differentiableAt_id).add ((differentiableAt_const _).mul (differentiableAt_id.pow 3))).add ((differentiableAt_const _).mul (differentiableAt_id.pow 5))
          exact ((hd1.sub hd2).sub hd3).differentiableWithinAt
        · intro s hs
          have hsi : s ∈ Set.Ioo 0 p := by simpa [interior_Icc] using hs
          have h1ps : 0 < 1 + s := by linarith [hsi.1]
          have h1ms : 0 < 1 - s := by linarith [hsi.2, hp1]
          have hd1 : HasDerivAt (fun r : ℝ => Real.log (1 + r)) (1 / (1 + s)) s := by
            have h0 : HasDerivAt (fun r : ℝ => 1 + r) 1 s := by simpa using (hasDerivAt_id s).const_add 1
            exact h0.log (ne_of_gt h1ps)
          have hd2 : HasDerivAt (fun r : ℝ => Real.log (1 - r)) (-1 / (1 - s)) s := by
            have h0 : HasDerivAt (fun r : ℝ => 1 - r) (-1) s := by simpa using (hasDerivAt_id s).const_sub 1
            exact h0.log (ne_of_gt h1ms)
          have hd3 : HasDerivAt (fun r : ℝ => 2 * r + (2 / 3 : ℝ) * r ^ 3 + (23 / 50 : ℝ) * r ^ 5)
              (2 + 2 * s ^ 2 + (23 / 10 : ℝ) * s ^ 4) s := by
            have h := (((hasDerivAt_id s).const_mul 2).add ((hasDerivAt_pow 3 s).const_mul (2 / 3 : ℝ))).add ((hasDerivAt_pow 5 s).const_mul (23 / 50 : ℝ))
            exact h.congr_deriv (by ring)
          have hd : HasDerivAt (fun r : ℝ => Real.log (1 + r) - Real.log (1 - r) - (2 * r + (2 / 3 : ℝ) * r ^ 3 + (23 / 50 : ℝ) * r ^ 5))
              (1 / (1 + s) - (-1 / (1 - s)) - (2 + 2 * s ^ 2 + (23 / 10 : ℝ) * s ^ 4)) s :=
            (hd1.sub hd2).sub hd3
          rw [hd.deriv]
          have h1ms2 : 0 < 1 - s ^ 2 := by nlinarith [hsi.1, hsi.2, hp1]
          have heq : 1 / (1 + s) - -1 / (1 - s) - (2 + 2 * s ^ 2 + (23 / 10 : ℝ) * s ^ 4) =
              s ^ 4 * ((23 / 10 : ℝ) * s ^ 2 - 3 / 10) / (1 - s ^ 2) := by
            field_simp [ne_of_gt h1ps, ne_of_gt h1ms, ne_of_gt h1ms2]; ring
          rw [heq]
          have hs2 : s ^ 2 ≤ p ^ 2 := by nlinarith [hsi.1, hsi.2]
          have hp2 : (23 / 10 : ℝ) * p ^ 2 - 3 / 10 ≤ 0 := by unfold p; norm_num
          have hneg : (23 / 10 : ℝ) * s ^ 2 - 3 / 10 ≤ 0 :=
            le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left hs2 (by norm_num)) _) hp2
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (le_of_lt hsi.1) 4) hneg) (le_of_lt h1ms2)
      have h := hanti ⟨le_rfl, le_of_lt hp0⟩ ht ht.1
      simp only [add_zero, sub_zero, Real.log_one, mul_zero, zero_pow (by norm_num : 3 ≠ 0),
        zero_pow (by norm_num : 5 ≠ 0), sub_self] at h
      exact h
    have hg_anti : AntitoneOn (fun s : ℝ => (1 + s) * Real.log (1 + s) + (1 - s) * Real.log (1 - s) - (s ^ 2 + s ^ 4 / 6 + (23 / 300 : ℝ) * s ^ 6)) (Set.Icc 0 p) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 p)
      · intro s hs
        have h1ps : 1 + s ≠ 0 := by linarith [hs.1]
        have h1ms : 1 - s ≠ 0 := by linarith [hs.2, hp1]
        exact ((((continuousAt_const.add continuousAt_id).mul ((continuousAt_const.add continuousAt_id).log h1ps)).add
          ((continuousAt_const.sub continuousAt_id).mul ((continuousAt_const.sub continuousAt_id).log h1ms))).sub
          (((continuousAt_id.pow 2).add ((continuousAt_id.pow 4).div_const 6)).add (continuousAt_const.mul (continuousAt_id.pow 6)))).continuousWithinAt
      · intro s hs
        have hsi : s ∈ Set.Ioo 0 p := by simpa [interior_Icc] using hs
        have h0p : HasDerivAt (fun r : ℝ => 1 + r) 1 s := by simpa using (hasDerivAt_id s).const_add 1
        have h0m : HasDerivAt (fun r : ℝ => 1 - r) (-1) s := by simpa using (hasDerivAt_id s).const_sub 1
        have hd1 : DifferentiableAt ℝ (fun r : ℝ => (1 + r) * Real.log (1 + r)) s :=
          h0p.differentiableAt.mul (h0p.log (ne_of_gt (by linarith [hsi.1]))).differentiableAt
        have hd2 : DifferentiableAt ℝ (fun r : ℝ => (1 - r) * Real.log (1 - r)) s :=
          h0m.differentiableAt.mul (h0m.log (ne_of_gt (by linarith [hsi.2, hp1]))).differentiableAt
        have hd3 : DifferentiableAt ℝ (fun r : ℝ => r ^ 2 + r ^ 4 / 6 + (23 / 300 : ℝ) * r ^ 6) s :=
          ((differentiableAt_id.pow 2).add ((differentiableAt_id.pow 4).div_const 6)).add ((differentiableAt_const _).mul (differentiableAt_id.pow 6))
        exact ((hd1.add hd2).sub hd3).differentiableWithinAt
      · intro s hs
        have hsi : s ∈ Set.Ioo 0 p := by simpa [interior_Icc] using hs
        have h1ps : 0 < 1 + s := by linarith [hsi.1]
        have h1ms : 0 < 1 - s := by linarith [hsi.2, hp1]
        have hd1 : HasDerivAt (fun r : ℝ => (1 + r) * Real.log (1 + r)) (Real.log (1 + s) + 1) s := by
          have h0 : HasDerivAt (fun r : ℝ => 1 + r) 1 s := by simpa using (hasDerivAt_id s).const_add 1
          exact (h0.mul (h0.log (ne_of_gt h1ps))).congr_deriv (by field_simp [ne_of_gt h1ps])
        have hd2 : HasDerivAt (fun r : ℝ => (1 - r) * Real.log (1 - r)) (-Real.log (1 - s) - 1) s := by
          have h0 : HasDerivAt (fun r : ℝ => 1 - r) (-1) s := by simpa using (hasDerivAt_id s).const_sub 1
          exact (h0.mul (h0.log (ne_of_gt h1ms))).congr_deriv (by field_simp [ne_of_gt h1ms]; ring)
        have hd3 : HasDerivAt (fun r : ℝ => r ^ 2 + r ^ 4 / 6 + (23 / 300 : ℝ) * r ^ 6)
            (2 * s + (2 / 3 : ℝ) * s ^ 3 + (23 / 50 : ℝ) * s ^ 5) s := by
          have h := ((hasDerivAt_pow 2 s).add ((hasDerivAt_pow 4 s).div_const 6)).add ((hasDerivAt_pow 6 s).const_mul (23 / 300 : ℝ))
          exact h.congr_deriv (by ring)
        have hd : HasDerivAt (fun r : ℝ => (1 + r) * Real.log (1 + r) + (1 - r) * Real.log (1 - r) - (r ^ 2 + r ^ 4 / 6 + (23 / 300 : ℝ) * r ^ 6))
            (Real.log (1 + s) - Real.log (1 - s) - (2 * s + (2 / 3 : ℝ) * s ^ 3 + (23 / 50 : ℝ) * s ^ 5)) s :=
          ((hd1.add hd2).sub hd3).congr_deriv (by ring)
        rw [hd.deriv]
        exact hg'_nonpos s ⟨le_of_lt hsi.1, le_of_lt hsi.2⟩
    have hg := hg_anti ⟨le_rfl, le_of_lt hp0⟩ ⟨le_of_lt hp0, le_rfl⟩ (le_of_lt hp0)
    have hzero : (1 + (0 : ℝ)) * Real.log (1 + 0) + (1 - 0) * Real.log (1 - 0) -
        ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 4 / 6 + (23 / 300 : ℝ) * (0 : ℝ) ^ 6) = 0 := by norm_num
    change (1 + p) * Real.log (1 + p) + (1 - p) * Real.log (1 - p) - (p ^ 2 + p ^ 4 / 6 + (23 / 300 : ℝ) * p ^ 6) ≤
      (1 + (0 : ℝ)) * Real.log (1 + 0) + (1 - 0) * Real.log (1 - 0) - ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 4 / 6 + (23 / 300 : ℝ) * (0 : ℝ) ^ 6) at hg
    rw [hzero] at hg
    have hnum : p ^ 2 + p ^ 4 / 6 + (23 / 300 : ℝ) * p ^ 6 < 12 / 100 := by unfold p; norm_num
    linarith
  have hlog2 : (62 / 100 : ℝ) * x - ((1 + p) * Real.log (1 + p) + (1 - p) * Real.log (1 - p)) ≤ 2 * Real.log (Real.cosh (a * x)) := by
    rw [← hsimp]
    exact mul_le_mul_of_nonneg_left hlog (by norm_num)
  linarith [hlog2, hbd]

/-- **Sec 7.3 Bound:** For ALL `x ≥ 1`, `541 / 100 < 4 * exp(-29/1000 * x) * cosh(911/1000 * x)`. -/
theorem sec7_3_cosh_bound {x : ℝ} (hx : 1 ≤ x) :
    (541 / 100 : ℝ) < 4 * Real.exp (-(29 / 1000 : ℝ) * x) * Real.cosh ((911 / 1000 : ℝ) * x) := by
  -- Show `g(t) = exp(-0.029 t) * cosh(0.911 t) = (exp(0.882 t) + exp(-0.940 t)) / 2` is strictly increasing for `t ≥ 1`!
  have h1 : Real.exp (-(29 / 1000 : ℝ) * 1) * Real.cosh ((911 / 1000 : ℝ) * 1) ≤
      Real.exp (-(29 / 1000 : ℝ) * x) * Real.cosh ((911 / 1000 : ℝ) * x) := by
    have hmono : MonotoneOn (fun t : ℝ => Real.exp ((882 / 1000 : ℝ) * t) + Real.exp (-(940 / 1000 : ℝ) * t)) (Set.Ici 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
      · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).add
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
      · exact ((Real.differentiable_exp.comp ((differentiable_const _).mul differentiable_id)).add
          (Real.differentiable_exp.comp ((differentiable_const _).mul differentiable_id))).differentiableOn
      · intro t ht
        have ht1 : 1 < t := by simpa [interior_Ici] using ht
        have hd1 : HasDerivAt (fun s : ℝ => Real.exp ((882 / 1000 : ℝ) * s))
            (Real.exp ((882 / 1000 : ℝ) * t) * (882 / 1000)) t := by
          simpa using ((hasDerivAt_id t).const_mul (882 / 1000 : ℝ)).exp
        have hd2 : HasDerivAt (fun s : ℝ => Real.exp (-(940 / 1000 : ℝ) * s))
            (Real.exp (-(940 / 1000 : ℝ) * t) * (-(940 / 1000))) t := by
          simpa using ((hasDerivAt_id t).const_mul (-(940 / 1000 : ℝ))).exp
        have hd : HasDerivAt (fun s : ℝ => Real.exp ((882 / 1000 : ℝ) * s) + Real.exp (-(940 / 1000 : ℝ) * s))
            (Real.exp ((882 / 1000 : ℝ) * t) * (882 / 1000) + Real.exp (-(940 / 1000 : ℝ) * t) * (-(940 / 1000))) t :=
          hd1.add hd2
        rw [hd.deriv]
        have he1 : (1 : ℝ) + (882 / 1000 : ℝ) * 1 ≤ Real.exp ((882 / 1000 : ℝ) * t) := by
          have := Real.add_one_le_exp ((882 / 1000 : ℝ) * t); nlinarith
        have he2 : Real.exp (-(940 / 1000 : ℝ) * t) ≤ 1 := by
          rw [Real.exp_le_one_iff]; nlinarith
        nlinarith
    have hm := hmono (Set.mem_Ici.mpr le_rfl) hx hx
    have hrew : ∀ t : ℝ, Real.exp (-(29 / 1000 : ℝ) * t) * Real.cosh ((911 / 1000 : ℝ) * t) =
        (Real.exp ((882 / 1000 : ℝ) * t) + Real.exp (-(940 / 1000 : ℝ) * t)) / 2 := by
      intro t; rw [Real.cosh_eq, mul_div_assoc', mul_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [hrew 1, hrew x]; linarith
  -- At `x = 1`: `exp(-0.029) > 0.9714` and `cosh(0.911) > (2.4868 + 0.4020) / 2 = 1.4444` -> `4 * 0.9714 * 1.4444 = 5.612 > 5.41`!
  have he_lo : (24866 / 10000 : ℝ) < Real.exp (911 / 1000) := by
    have h := chkLeExp_sound k_exp0911_lo
    have h1 : (24866 / 10000 : ℝ) < fToReal 2799775298345553 := by unfold fToReal; norm_num
    have h2 : fToReal 1025694815133630 < 911 / 1000 := by unfold fToReal; norm_num
    exact lt_trans (lt_of_lt_of_le h1 h) (Real.exp_lt_exp.mpr h2)
  have hem_lo : (4020 / 10000 : ℝ) < Real.exp (-(911 / 1000)) := by
    have h := chkLeExp_sound k_expm0911_lo
    have h1 : (4020 / 10000 : ℝ) < fToReal 452700000000000 := by unfold fToReal; norm_num
    have h2 : fToReal (-1025694815133631) < -(911 / 1000 : ℝ) := by unfold fToReal; norm_num
    exact lt_trans (lt_of_lt_of_le h1 h) (Real.exp_lt_exp.mpr h2)
  have he29_lo : (9713 / 10000 : ℝ) < Real.exp (-(29 / 1000)) := by
    have h := chkLeExp_sound k_expm0029_lo
    have h1 : (9713 / 10000 : ℝ) < fToReal 1093700000000000 := by unfold fToReal; norm_num
    have h2 : fToReal (-32651097298437) < -(29 / 1000 : ℝ) := by unfold fToReal; norm_num
    exact lt_trans (lt_of_lt_of_le h1 h) (Real.exp_lt_exp.mpr h2)
  have hcosh1 : (14443 / 10000 : ℝ) < Real.cosh (911 / 1000) := by
    rw [Real.cosh_eq]; linarith
  have hval1 : (541 / 100 : ℝ) < 4 * Real.exp (-(29 / 1000 : ℝ) * 1) * Real.cosh ((911 / 1000 : ℝ) * 1) := by
    simp only [mul_one]; nlinarith
  linarith

/-! ## Section 5: Two-Variable Scalar Lower Bounds & Logarithmic Symmetrization (Secs 8, 10.1, 10.2) -/

/-- Elementary optimization: `∀ c > 0, k > 0, D > 0, c * D + 2 * exp(-k * D) ≥ (c / k) * (1 + log(2*k / c))`! -/
lemma linear_plus_exp_ge {c k D : ℝ} (hc : 0 < c) (hk : 0 < k) (hD : 0 < D) :
    (c / k) * (1 + Real.log (2 * k / c)) ≤ c * D + 2 * Real.exp (-k * D) := by
  -- Apply `exp(u) ≥ 1 + u` to `u = -k * D - log(c / (2 * k))`!
  set u := -k * D - Real.log (c / (2 * k))
  have hexp := Real.add_one_le_exp u
  have heq : Real.exp u = Real.exp (-k * D) / (c / (2 * k)) := by
    unfold u; rw [Real.exp_sub, Real.exp_log (by positivity)]
  rw [heq, le_div_iff₀ (by positivity)] at hexp
  have hlog_neg : -Real.log (c / (2 * k)) = Real.log (2 * k / c) := by
    rw [← Real.log_inv, inv_div]
  have hmul : (c / k) * (1 + u) = (c / k) * (1 + Real.log (2 * k / c)) - c * D := by
    unfold u; rw [sub_eq_add_neg, hlog_neg]; field_simp [ne_of_gt hk]; ring
  have h2 : (c / k) * (1 + u) ≤ 2 * Real.exp (-k * D) := by
    have : c / (2 * k) * (u + 1) ≤ Real.exp (-k * D) := by linarith
    have : 2 * (c / (2 * k) * (u + 1)) ≤ 2 * Real.exp (-k * D) := by linarith
    linarith [show 2 * (c / (2 * k) * (u + 1)) = (c / k) * (1 + u) by field_simp [ne_of_gt hk]; ring]
  linarith

/-- **Section 8 (`kt > 0.60`):** Any `t, D` with `0 < t ≤ D ≤ 207/1000`, `k ≥ 20`, and `k * t ≤ 3/5`
    satisfies `B0 k ≤ 4 * (1 + k * t * D - (D + t)^2 / (16/10)) + 2 * exp(-k * t) + 2 * exp(-k * D)`. -/
theorem sec8_lower_bound {k t D : ℝ} (hk : 20 ≤ k) (ht0 : 0 < t) (htD : t ≤ D)
    (hD : D ≤ 207 / 1000) (hkt : k * t ≤ 3 / 5) :
    B0 k ≤ 4 * (1 + k * t * D - (D + t) ^ 2 / (16 / 10)) + 2 * Real.exp (-k * t) + 2 * Real.exp (-k * D) := by
  have ht_le : t ≤ 3 / 100 := by nlinarith
  have hD0 : 0 < D := lt_of_lt_of_le ht0 htD
  -- `(D + t)^2 / 1.60 ≤ 0.18 * D`
  have hquad : (D + t) ^ 2 / (16 / 10 : ℝ) ≤ (18 / 100 : ℝ) * D := by
    have h1 : (D + t) ^ 2 ≤ (288 / 1000 : ℝ) * D := by
      -- `D^2 + 2*t*D + t^2 ≤ D*(0.207 + 0.06 + 0.03) = 0.297*D`? Wait: `t^2 ≤ t*D ≤ 0.03*D` gives `0.297` (>0.288)!
      -- Tighter: `t^2 ≤ 0.03 * t` and `D*t ≤ ...`: actually `D^2 + 2*t*D + t^2 - 0.288*D`:
      -- Since `0 ≤ t ≤ min(D, 0.03)`:
      -- Case `D ≤ 0.03`: `(D+t)^2 ≤ 4*D^2 ≤ 0.12*D < 0.288*D`!
      -- Case `D ≥ 0.03`: `t^2 ≤ 0.0009 = 0.03 * 0.03 ≤ 0.03 * D`? Still `0.207 + 0.06 + 0.03 = 0.297`!
      -- Wait: at `D = 0.207, t = 0.03`: `t^2 / D = 0.0009 / 0.207 = 0.00435`, so `0.207 + 0.06 + 0.00435 = 0.27135 < 0.288`!
      -- Prove directly: for `D ∈ [t, 0.207]` and `t ∈ [0, 0.03]`, `D^2 + 2*t*D + t^2 ≤ 0.288*D`!
      -- Because `f(D) = D^2 + (2t - 0.288)*D + t^2` is convex in `D`, so its max on `[t, 0.207]` is at endpoints `D = t` (`4t^2 - 0.288t ≤ 0`) and `D = 0.207` (`0.207^2 + 0.414t + t^2 - 0.288*0.207 ≤ 0`)!
      have hconv : (D - t) * (D - 207 / 1000) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      nlinarith [sq_nonneg t]
    linarith
  -- Function `a ↦ 2 * exp(-a) + 4 * a * D` is decreasing on `[0, 3/5]` (derivative `-2*exp(-a) + 4*D ≤ -2*exp(-0.6) + 4*0.207 < 0`)!
  have ha_step : 2 * Real.exp (-(3 / 5 : ℝ)) + 4 * (3 / 5 : ℝ) * D ≤ 2 * Real.exp (-k * t) + 4 * (k * t) * D := by
    have hanti : AntitoneOn (fun a : ℝ => 2 * Real.exp (-a) + 4 * a * D) (Set.Icc 0 (3 / 5)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (3 / 5))
      · exact ((Real.continuous_exp.comp continuous_neg).const_mul 2 |>.add ((continuous_const.mul continuous_id).mul continuous_const)).continuousOn
      · exact ((Real.differentiable_exp.comp differentiable_neg).const_mul 2 |>.add (((differentiable_const 4).mul differentiable_id).mul (differentiable_const D))).differentiableOn
      · intro a ha
        have hai : a ∈ Set.Ioo 0 (3 / 5) := by simpa [interior_Icc] using ha
        have hd : HasDerivAt (fun s : ℝ => 2 * Real.exp (-s) + 4 * s * D) (-2 * Real.exp (-a) + 4 * D) a := by
          have h1 : HasDerivAt (fun s : ℝ => 2 * Real.exp (-s)) (2 * (Real.exp (-a) * -1)) a :=
            ((hasDerivAt_id a).neg.exp).const_mul 2
          have h2 : HasDerivAt (fun s : ℝ => 4 * s * D) ((4 * 1) * D) a :=
            ((hasDerivAt_id a).const_mul 4).mul_const D
          exact (h1.add h2).congr_deriv (by ring)
        rw [hd.deriv]
        have he : Real.exp (-(3 / 5 : ℝ)) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith [hai.2])
        linarith [exp_neg_06_gt]
    have h := hanti ⟨by positivity, hkt⟩ ⟨by norm_num, le_rfl⟩ hkt
    simpa [neg_mul] using h
  have hlin := linear_plus_exp_ge (c := 168 / 100) (k := k) (D := D) (by norm_num) (by linarith) hD0
  unfold B0
  have hrat : 2 * k / (168 / 100 : ℝ) = k / (84 / 100 : ℝ) := by ring
  rw [hrat] at hlin
  linarith

/-- **Section 10.1 (`kt > 1`):** For `k ≥ 20`, `3/5 < k * t ≤ 1`, `0 < D`:
    `B1 k ≤ 4 * (1 - t * D)^(-k) + 2 * (1 + t)^(-k) + 2 * (1 + D)^(-k)`. -/
theorem sec10_1_lower_bound {k t D : ℝ} (hk : 20 ≤ k) (ht0 : 0 < t) (hD0 : 0 < D) (htD1 : t * D < 1)
    (hkt_lo : 3 / 5 < k * t) (hkt_hi : k * t ≤ 1) :
    B1 k ≤ 4 * (1 - t * D) ^ (-k) + 2 * (1 + t) ^ (-k) + 2 * (1 + D) ^ (-k) := by
  set a := k * t
  have ha0 : 0 < a := by linarith
  have hk0 : 0 < k := by linarith
  have h1 : 4 * (1 + a * D) ≤ 4 * (1 - t * D) ^ (-k) := by
    have he := rpow_one_sub_neg_ge_exp (le_of_lt hk0) htD1
    have hlin := Real.add_one_le_exp (k * (t * D))
    have heq : k * (t * D) = a * D := by unfold a; ring
    rw [heq] at he hlin
    linarith
  have h2 : 2 * Real.exp (-k * D) ≤ 2 * (1 + D) ^ (-k) := by
    have h1pD : 0 < 1 + D := by linarith
    rw [Real.rpow_def_of_pos h1pD]
    have hlog : Real.log (1 + D) ≤ D := by linarith [Real.log_le_sub_one_of_pos h1pD]
    have hexp : Real.exp (-k * D) ≤ Real.exp (Real.log (1 + D) * (-k)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    linarith
  have hopt := linear_plus_exp_ge (c := 4 * a) (k := k) (D := D) (by positivity) hk0 hD0
  have hrat : 2 * k / (4 * a) = k / (2 * a) := by field_simp [ne_of_gt ha0]; ring
  rw [hrat] at hopt
  -- Now show `J_k(a) = 4 + 2*(1 + a/k)^(-k) + (4*a/k)*(1 + log(k/(2*a)))` is decreasing on `[3/5, 1]`!
  have hJ_anti : AntitoneOn (fun x : ℝ => 2 * (1 + x / k) ^ (-k) + (4 * x / k) * (1 + Real.log (k / (2 * x)))) (Set.Icc (3 / 5) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc (3 / 5) 1)
    · intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
      have h1p : 0 < 1 + x / k := by positivity
      exact ((((continuousAt_const.add (continuousAt_id.div_const k)).rpow continuousAt_const (Or.inl (ne_of_gt h1p))).const_mul 2).add
        (((continuousAt_id.const_mul 4).div_const k).mul (continuousAt_const.add ((continuousAt_const.div (continuousAt_id.const_mul 2) (ne_of_gt (mul_pos (by norm_num) hx0))).log (ne_of_gt (div_pos hk0 (mul_pos (by norm_num) hx0))))))).continuousWithinAt
    · intro x hx
      have hxi : x ∈ Set.Ioo (3 / 5) 1 := by simpa [interior_Icc] using hx
      have hx0 : 0 < x := lt_trans (by norm_num) hxi.1
      have h1p : 0 < 1 + x / k := by positivity
      have hd_pow : DifferentiableAt ℝ (fun s : ℝ => 2 * (1 + s / k) ^ (-k)) x := by
        have hlin : DifferentiableAt ℝ (fun s : ℝ => 1 + s / k) x :=
          (differentiableAt_const 1).add (differentiableAt_id.div_const k)
        exact (hlin.rpow_const (Or.inl (ne_of_gt h1p))).const_mul 2
      have hd_log : DifferentiableAt ℝ (fun s : ℝ => (4 * s / k) * (1 + Real.log (k / (2 * s)))) x := by
        have hq : DifferentiableAt ℝ (fun s : ℝ => k / (2 * s)) x :=
          (differentiableAt_const k).div (differentiableAt_id.const_mul 2) (ne_of_gt (mul_pos (by norm_num) hx0))
        exact ((differentiableAt_id.const_mul 4).div_const k).mul
          ((differentiableAt_const 1).add (hq.log (ne_of_gt (div_pos hk0 (mul_pos (by norm_num) hx0)))))
      exact (hd_pow.add hd_log).differentiableWithinAt
    · intro x hx
      have hxi : x ∈ Set.Ioo (3 / 5) 1 := by simpa [interior_Icc] using hx
      have hx0 : 0 < x := lt_trans (by norm_num) hxi.1
      have h1p : 0 < 1 + x / k := by positivity
      have hd1 : HasDerivAt (fun s : ℝ => 2 * (1 + s / k) ^ (-k)) (-2 * (1 + x / k) ^ (-k - 1)) x := by
        have hlin : HasDerivAt (fun s : ℝ => 1 + s / k) (1 / k) x := by
          simpa using ((hasDerivAt_id x).div_const k).const_add 1
        have h := (hlin.rpow_const (p := -k) (Or.inl (ne_of_gt h1p))).const_mul 2
        exact h.congr_deriv (by field_simp [ne_of_gt hk0])
      have hd2 : HasDerivAt (fun s : ℝ => (4 * s / k) * (1 + Real.log (k / (2 * s))))
          (4 / k * Real.log (k / (2 * x))) x := by
        have hlog : HasDerivAt (fun s : ℝ => 1 + Real.log (k / (2 * s))) (-1 / x) x := by
          have hq : HasDerivAt (fun s : ℝ => k / (2 * s)) (-k / (2 * x ^ 2)) x := by
            have hinv : HasDerivAt (fun s : ℝ => (k / 2) * s⁻¹) ((k / 2) * -(x ^ 2)⁻¹) x :=
              (hasDerivAt_inv (ne_of_gt hx0)).const_mul (k / 2)
            have heqf : (fun s : ℝ => (k / 2) * s⁻¹) = (fun s : ℝ => k / (2 * s)) := by
              ext s; ring
            rw [heqf] at hinv
            exact hinv.congr_deriv (by field_simp [ne_of_gt hx0])
          have hl := (hq.log (ne_of_gt (div_pos hk0 (mul_pos (by norm_num) hx0)))).const_add 1
          exact hl.congr_deriv (by field_simp [ne_of_gt hk0, ne_of_gt hx0])
        have hlin : HasDerivAt (fun s : ℝ => 4 * s / k) (4 / k) x := by
          simpa using ((hasDerivAt_id x).const_mul 4).div_const k
        exact (hlin.mul hlog).congr_deriv (by field_simp [ne_of_gt hk0, ne_of_gt hx0]; ring)
      have hd_tot : HasDerivAt (fun s : ℝ => 2 * (1 + s / k) ^ (-k) + (4 * s / k) * (1 + Real.log (k / (2 * s))))
          (-2 * (1 + x / k) ^ (-k - 1) + 4 / k * Real.log (k / (2 * x))) x :=
        hd1.add hd2
      rw [hd_tot.deriv]
      -- Show `2 * (1 + x/k)^(-k-1) > 70/100` using `(1 + 1/k)^(-k-1) = (1 + 1/k)^(-1) * (1 + 1/k)^(-k) ≥ (20/21) * exp(-1)`!
      have hterm1 : (70 / 100 : ℝ) < 2 * (1 + x / k) ^ (-k - 1) := by
        have hge1 : (1 + 1 / k) ^ (-k - 1) ≤ (1 + x / k) ^ (-k - 1) := by
          have hle : 1 + x / k ≤ 1 + 1 / k := by
            have : x / k ≤ 1 / k := div_le_div_of_nonneg_right (le_of_lt hxi.2) (le_of_lt hk0)
            linarith
          exact Real.rpow_le_rpow_of_nonpos h1p hle (by linarith)
        have h1pk : 0 < 1 + 1 / k := by positivity
        have hsplit : (1 + 1 / k) ^ (-k - 1) = (1 + 1 / k) ^ (-k) * (1 + 1 / k)⁻¹ := by
          rw [sub_eq_add_neg, Real.rpow_add h1pk, Real.rpow_neg_one]
        have hge_exp : Real.exp (-1) ≤ (1 + 1 / k) ^ (-k) := by
          rw [Real.rpow_def_of_pos h1pk]
          apply Real.exp_le_exp.mpr
          have hlog : Real.log (1 + 1 / k) ≤ 1 / k := by linarith [Real.log_le_sub_one_of_pos h1pk]
          have hmul : Real.log (1 + 1 / k) * (-k) ≥ (1 / k) * (-k) := by nlinarith
          have : (1 / k) * (-k) = -1 := by field_simp [ne_of_gt hk0]
          linarith
        have hge_inv : (20 / 21 : ℝ) ≤ (1 + 1 / k)⁻¹ := by
          have hle : 1 + 1 / k ≤ 21 / 20 := by
            have : 1 / k ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) hk
            linarith
          rw [inv_eq_one_div]
          have := one_div_le_one_div_of_le h1pk hle
          linarith [show (1 : ℝ) / (21 / 20 : ℝ) = 20 / 21 by norm_num]
        have hexp_m1_lo : (36787 / 100000 : ℝ) < Real.exp (-1) := by
          have h := chkExpLe_sound k_exp1_hi
          rw [show fToReal 1125899906842624 = 1 by unfold fToReal; norm_num] at h
          have h2 : fToReal 3060521300000000 < (271829 / 100000 : ℝ) := by unfold fToReal; norm_num
          rw [Real.exp_neg, inv_eq_one_div, lt_div_iff₀ (Real.exp_pos 1)]
          linarith
        have hprod : (36787 / 100000 : ℝ) * (20 / 21 : ℝ) < (1 + 1 / k) ^ (-k) * (1 + 1 / k)⁻¹ :=
          lt_of_lt_of_le (mul_lt_mul_of_pos_right hexp_m1_lo (by norm_num))
            (mul_le_mul hge_exp hge_inv (by norm_num) (le_of_lt (Real.rpow_pos_of_pos h1pk _)))
        rw [hsplit] at hge1
        linarith
      -- Show `(4 / k) * log(k / (2 * x)) < 57 / 100` (since `t ↦ log(t / 1.2) / t` is decreasing for `t ≥ 20`!)
      have hterm2 : 4 / k * Real.log (k / (2 * x)) < 57 / 100 := by
        have h1 : Real.log (k / (2 * x)) ≤ Real.log (k / (6 / 5)) := by
          apply Real.log_le_log (by positivity)
          exact div_le_div_of_nonneg_left (le_of_lt hk0) (by norm_num) (by linarith [hxi.1])
        have hanti : AntitoneOn (fun t : ℝ => Real.log (t / (6 / 5)) / t) (Set.Ici 20) := by
          apply antitoneOn_of_deriv_nonpos (convex_Ici 20)
          · intro t ht
            have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
            exact (((continuousAt_id.div_const _).log (ne_of_gt (div_pos ht0 (by norm_num)))).div continuousAt_id (ne_of_gt ht0)).continuousWithinAt
          · intro t ht
            have ht20 : 20 < t := by simpa [interior_Ici] using ht
            have ht0 : 0 < t := by linarith
            exact (((differentiableAt_id.div_const _).log (ne_of_gt (div_pos ht0 (by norm_num)))).div differentiableAt_id (ne_of_gt ht0)).differentiableWithinAt
          · intro t ht
            have ht20 : 20 < t := by simpa [interior_Ici] using ht
            have ht0 : 0 < t := by linarith
            have hd_l : HasDerivAt (fun s : ℝ => Real.log (s / (6 / 5))) (1 / t) t := by
              have h0 : HasDerivAt (fun s : ℝ => s / (6 / 5 : ℝ)) (1 / (6 / 5 : ℝ)) t :=
                (hasDerivAt_id t).div_const (6 / 5 : ℝ)
              exact (h0.log (ne_of_gt (div_pos ht0 (by norm_num)))).congr_deriv (by field_simp [ne_of_gt ht0])
            have hd : HasDerivAt (fun s : ℝ => Real.log (s / (6 / 5)) / s)
                ((1 / t * t - Real.log (t / (6 / 5)) * 1) / t ^ 2) t :=
              hd_l.div (hasDerivAt_id t) (ne_of_gt ht0)
            rw [hd.deriv]
            have hsimp : (1 / t * t - Real.log (t / (6 / 5)) * 1) / t ^ 2 = (1 - Real.log (t / (6 / 5))) / t ^ 2 := by
              field_simp [ne_of_gt ht0]
            rw [hsimp]
            have hlog_ge : 1 ≤ Real.log (t / (6 / 5)) := by
              have hlt : Real.exp 1 ≤ t / (6 / 5) := by
                have h := chkExpLe_sound k_exp1_hi
                rw [show fToReal 1125899906842624 = 1 by unfold fToReal; norm_num] at h
                have h2 : fToReal 3060521300000000 < (271829 / 100000 : ℝ) := by unfold fToReal; norm_num
                linarith
              exact (Real.le_log_iff_exp_le (by positivity)).mpr hlt
            exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg t)
        have h2 : Real.log (k / (6 / 5)) / k ≤ Real.log (20 / (6 / 5)) / 20 :=
          hanti (Set.mem_Ici.mpr le_rfl) hk hk
        have h3 : Real.log (20 / (6 / 5 : ℝ)) = Real.log (50 / 3) := by congr 1; norm_num
        rw [h3] at h2
        have h4 : 4 / k * Real.log (k / (2 * x)) ≤ 4 * (Real.log (k / (6 / 5)) / k) := by
          have : 4 / k * Real.log (k / (2 * x)) ≤ 4 / k * Real.log (k / (6 / 5)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          linarith [show 4 / k * Real.log (k / (6 / 5)) = 4 * (Real.log (k / (6 / 5)) / k) by ring]
        linarith [log_50_3_lt]
      linarith
  have ha_eq : t = a / k := by unfold a; field_simp [ne_of_gt hk0]
  have hJ_le : 2 * (1 + 1 / k) ^ (-k) + (4 * 1 / k) * (1 + Real.log (k / (2 * 1))) ≤
      2 * (1 + t) ^ (-k) + (4 * a / k) * (1 + Real.log (k / (2 * a))) := by
    rw [ha_eq]
    exact hJ_anti ⟨le_of_lt hkt_lo, hkt_hi⟩ ⟨by norm_num, le_rfl⟩ hkt_hi
  have hB1_eq : B1 k = 4 + (2 * (1 + 1 / k) ^ (-k) + (4 * 1 / k) * (1 + Real.log (k / (2 * 1)))) := by
    unfold B1; ring_nf
  have h1' : 4 + 4 * a * D ≤ 4 * (1 - t * D) ^ (-k) := by linarith
  have hopt' : (4 * a / k) * (1 + Real.log (k / (2 * a))) ≤ 4 * a * D + 2 * Real.exp (-k * D) := by linarith
  rw [hB1_eq]
  linarith [h1', h2, hopt', hJ_le]

/-- **Section 10.2 Logarithmic Symmetrization:**
    For `k > 0`, `t, D ∈ (0, 1)` with `k * t > 1` and `k * D > 1`, letting `r = √(t * D)`:
    `Mk k r ≤ 4*(1-t*D)^(-k) + (2*(1-t^2))^(-k) + (2*(1-D^2))^(-k) + 2*(1+t)^(-k) + 2*(1+D)^(-k)`,
    with equality iff `t = D`! -/
theorem sec10_2_log_sym {k t D : ℝ} (hk : 0 < k) (ht0 : 0 < t) (ht1 : t < 1)
    (hD0 : 0 < D) (hD1 : D < 1) (hkt : 1 < k * t) (hkD : 1 < k * D) :
    let r := Real.sqrt (t * D)
    Mk k r ≤ 4 * (1 - t * D) ^ (-k) + (2 * (1 - t ^ 2)) ^ (-k) + (2 * (1 - D ^ 2)) ^ (-k) +
      2 * (1 + t) ^ (-k) + 2 * (1 + D) ^ (-k) ∧
    (4 * (1 - t * D) ^ (-k) + (2 * (1 - t ^ 2)) ^ (-k) + (2 * (1 - D ^ 2)) ^ (-k) +
      2 * (1 + t) ^ (-k) + 2 * (1 + D) ^ (-k) = Mk k r → t = D) := by
  intro r
  have hr0 : 0 < r := Real.sqrt_pos.mpr (mul_pos ht0 hD0)
  have hr_sq : r ^ 2 = t * D := Real.sq_sqrt (le_of_lt (mul_pos ht0 hD0))
  -- Strict convexity of `A(y) = (1 + exp y)^(-k)` on `(log(1/k), ∞)` (`A''(y) = k*e^y*(k*e^y - 1)*(1 + e^y)^(-k-2) > 0`)!
  set A : ℝ → ℝ := fun y => (1 + Real.exp y) ^ (-k)
  have hA_strict : StrictConvexOn ℝ (Set.Ioi (Real.log (1 / k))) A := by
    apply strictConvexOn_of_deriv2_pos (convex_Ioi _)
    · intro y _
      exact ((continuousAt_const.add Real.continuous_exp.continuousAt).rpow continuousAt_const
        (Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + Real.exp y)))).continuousWithinAt
    · intro y hy
      have hky : 1 < k * Real.exp y := by
        have hy' : Real.log (1 / k) < y := by simpa [interior_Ioi] using hy
        have hlt := Real.exp_lt_exp.mpr hy'
        rw [Real.exp_log (by positivity)] at hlt
        have := mul_lt_mul_of_pos_left hlt hk
        rwa [mul_one_div_cancel (ne_of_gt hk)] at this
      have hderiv1 : ∀ u : ℝ, deriv A u = -k * Real.exp u * (1 + Real.exp u) ^ (-k - 1) := by
        intro u
        have hd : HasDerivAt A (-k * Real.exp u * (1 + Real.exp u) ^ (-k - 1)) u := by
          have h := ((Real.hasDerivAt_exp u).const_add 1).rpow_const (p := -k) (Or.inl (by positivity))
          convert h using 1; ring
        exact hd.deriv
      have hd2 : HasDerivAt (deriv A)
          (k * Real.exp y * (k * Real.exp y - 1) * (1 + Real.exp y) ^ (-k - 2)) y := by
        have hfun : deriv A = fun u => -k * Real.exp u * (1 + Real.exp u) ^ (-k - 1) := funext hderiv1
        rw [hfun]
        have h1 : HasDerivAt (fun u : ℝ => -k * Real.exp u) (-k * Real.exp y) y :=
          (Real.hasDerivAt_exp y).const_mul (-k)
        have h2 : HasDerivAt (fun u : ℝ => (1 + Real.exp u) ^ (-k - 1))
            ((-k - 1) * (1 + Real.exp y) ^ (-k - 1 - 1) * Real.exp y) y := by
          convert ((Real.hasDerivAt_exp y).const_add 1).rpow_const (p := -k - 1) (Or.inl (by positivity)) using 1; ring
        have hprod := h1.mul h2
        convert hprod using 1
        have hpow : (1 + Real.exp y) ^ (-k - 1) = (1 + Real.exp y) ^ (-k - 2) * (1 + Real.exp y) := by
          rw [← Real.rpow_add_one (by positivity)]; congr 1; ring
        have heq2 : (-k - 1 - 1 : ℝ) = -k - 2 := by ring
        rw [heq2, hpow]; ring
      rw [show deriv^[2] A y = deriv (deriv A) y from rfl, hd2.deriv]
      have : 0 < k * Real.exp y - 1 := by linarith
      positivity
  -- Convexity of `Q(y) = (1 - exp(2y))^(-k)` on `(-∞, 0)` (`Q''(y) = 4*k*e^(2y)*(1 + k*e^(2y))*(1 - e^(2y))^(-k-2) > 0`)!
  set Q : ℝ → ℝ := fun y => (1 - Real.exp (2 * y)) ^ (-k)
  have hQ_conv : ConvexOn ℝ (Set.Iio 0) Q := by
    apply convexOn_of_deriv2_nonneg (convex_Iio 0)
    · intro y hy
      have h1m : 0 < 1 - Real.exp (2 * y) := by
        have : Real.exp (2 * y) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Set.mem_Iio.mp hy])
        linarith
      exact ((continuousAt_const.sub (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id))).rpow
        continuousAt_const (Or.inl (ne_of_gt h1m))).continuousWithinAt
    · intro y hy
      have hy0 : y < 0 := by simpa [interior_Iio] using hy
      have h1m : 0 < 1 - Real.exp (2 * y) := by linarith [Real.exp_lt_one_iff.mpr (by linarith : 2 * y < 0)]
      exact ((differentiableAt_const 1).sub (Real.differentiable_exp.differentiableAt.comp y ((differentiableAt_const 2).mul differentiableAt_id)) |>.rpow_const (Or.inl (ne_of_gt h1m))).differentiableWithinAt
    · intro y hy
      have hy0 : y < 0 := by simpa [interior_Iio] using hy
      have hderiv1 : ∀ u ∈ Set.Iio (0 : ℝ), deriv Q u = 2 * k * Real.exp (2 * u) * (1 - Real.exp (2 * u)) ^ (-k - 1) := by
        intro u hu
        have h1m : 0 < 1 - Real.exp (2 * u) := by linarith [Real.exp_lt_one_iff.mpr (by linarith [Set.mem_Iio.mp hu] : 2 * u < 0)]
        have hd : HasDerivAt Q (2 * k * Real.exp (2 * u) * (1 - Real.exp (2 * u)) ^ (-k - 1)) u := by
          have he : HasDerivAt (fun s : ℝ => Real.exp (2 * s)) (Real.exp (2 * u) * 2) u := by
            simpa using ((hasDerivAt_id u).const_mul 2).exp
          have h := (he.const_sub 1).rpow_const (p := -k) (Or.inl (ne_of_gt h1m))
          convert h using 1; ring
        exact hd.deriv
      have h1m : 0 < 1 - Real.exp (2 * y) := by linarith [Real.exp_lt_one_iff.mpr (by linarith : 2 * y < 0)]
      have h1 : HasDerivAt (fun u : ℝ => 2 * k * Real.exp (2 * u)) (4 * k * Real.exp (2 * y)) y := by
        have he : HasDerivAt (fun s : ℝ => Real.exp (2 * s)) (Real.exp (2 * y) * 2) y := by
          simpa using ((hasDerivAt_id y).const_mul 2).exp
        convert he.const_mul (2 * k) using 1; ring
      have h2 : HasDerivAt (fun u : ℝ => (1 - Real.exp (2 * u)) ^ (-k - 1))
          ((-k - 1) * (1 - Real.exp (2 * y)) ^ (-k - 1 - 1) * (-(Real.exp (2 * y) * 2))) y := by
        have he : HasDerivAt (fun s : ℝ => Real.exp (2 * s)) (Real.exp (2 * y) * 2) y := by
          simpa using ((hasDerivAt_id y).const_mul 2).exp
        convert (he.const_sub 1).rpow_const (p := -k - 1) (Or.inl (ne_of_gt h1m)) using 1; ring
      have hprod := h1.mul h2
      have hd_eq : deriv Q =ᶠ[nhds y] fun u => 2 * k * Real.exp (2 * u) * (1 - Real.exp (2 * u)) ^ (-k - 1) :=
        Filter.eventually_of_mem (Iio_mem_nhds hy0) hderiv1
      exact (hprod.congr_of_eventuallyEq hd_eq).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy0 : y < 0 := by simpa [interior_Iio] using hy
      have hderiv1 : ∀ u ∈ Set.Iio (0 : ℝ), deriv Q u = 2 * k * Real.exp (2 * u) * (1 - Real.exp (2 * u)) ^ (-k - 1) := by
        intro u hu
        have h1m : 0 < 1 - Real.exp (2 * u) := by linarith [Real.exp_lt_one_iff.mpr (by linarith [Set.mem_Iio.mp hu] : 2 * u < 0)]
        have hd : HasDerivAt Q (2 * k * Real.exp (2 * u) * (1 - Real.exp (2 * u)) ^ (-k - 1)) u := by
          have he : HasDerivAt (fun s : ℝ => Real.exp (2 * s)) (Real.exp (2 * u) * 2) u := by
            simpa using ((hasDerivAt_id u).const_mul 2).exp
          have h := (he.const_sub 1).rpow_const (p := -k) (Or.inl (ne_of_gt h1m))
          convert h using 1; ring
        exact hd.deriv
      have h1m : 0 < 1 - Real.exp (2 * y) := by linarith [Real.exp_lt_one_iff.mpr (by linarith : 2 * y < 0)]
      have h1 : HasDerivAt (fun u : ℝ => 2 * k * Real.exp (2 * u)) (4 * k * Real.exp (2 * y)) y := by
        have he : HasDerivAt (fun s : ℝ => Real.exp (2 * s)) (Real.exp (2 * y) * 2) y := by
          simpa using ((hasDerivAt_id y).const_mul 2).exp
        convert he.const_mul (2 * k) using 1; ring
      have h2 : HasDerivAt (fun u : ℝ => (1 - Real.exp (2 * u)) ^ (-k - 1))
          ((-k - 1) * (1 - Real.exp (2 * y)) ^ (-k - 1 - 1) * (-(Real.exp (2 * y) * 2))) y := by
        have he : HasDerivAt (fun s : ℝ => Real.exp (2 * s)) (Real.exp (2 * y) * 2) y := by
          simpa using ((hasDerivAt_id y).const_mul 2).exp
        convert (he.const_sub 1).rpow_const (p := -k - 1) (Or.inl (ne_of_gt h1m)) using 1; ring
      have hd_eq : deriv Q =ᶠ[nhds y] fun u => 2 * k * Real.exp (2 * u) * (1 - Real.exp (2 * u)) ^ (-k - 1) :=
        Filter.eventually_of_mem (Iio_mem_nhds hy0) hderiv1
      rw [show deriv^[2] Q y = deriv (deriv Q) y from rfl, (h1.mul h2 |>.congr_of_eventuallyEq hd_eq).deriv]
      have hpow : (1 - Real.exp (2 * y)) ^ (-k - 1) = (1 - Real.exp (2 * y)) ^ (-k - 2) * (1 - Real.exp (2 * y)) := by
        rw [← Real.rpow_add_one (ne_of_gt h1m)]; congr 1; ring
      have heq2 : (-k - 1 - 1 : ℝ) = -k - 2 := by ring
      rw [heq2, hpow]
      have hsimp : 4 * k * Real.exp (2 * y) * ((1 - Real.exp (2 * y)) ^ (-k - 2) * (1 - Real.exp (2 * y))) +
          2 * k * Real.exp (2 * y) * ((-k - 1) * (1 - Real.exp (2 * y)) ^ (-k - 2) * -(Real.exp (2 * y) * 2)) =
          4 * k * Real.exp (2 * y) * (1 + k * Real.exp (2 * y)) * (1 - Real.exp (2 * y)) ^ (-k - 2) := by ring
      rw [hsimp]; positivity
  -- Apply Jensen to `A` and `Q` at `y1 = log t, y2 = log D` (midpoint `log r`)!
  have hyt : Real.log (1 / k) < Real.log t := Real.log_lt_log (by positivity) (by rw [div_lt_iff₀ hk]; linarith)
  have hyD : Real.log (1 / k) < Real.log D := Real.log_lt_log (by positivity) (by rw [div_lt_iff₀ hk]; linarith)
  have hmid : (1 / 2 : ℝ) * Real.log t + (1 / 2 : ℝ) * Real.log D = Real.log r := by
    have : Real.log (t * D) = Real.log t + Real.log D := Real.log_mul (ne_of_gt ht0) (ne_of_gt hD0)
    have hsq : Real.log (r ^ 2) = 2 * Real.log r := by rw [Real.log_pow]; ring
    rw [hr_sq] at hsq; linarith
  have hA_val : A (Real.log t) = (1 + t) ^ (-k) ∧ A (Real.log D) = (1 + D) ^ (-k) ∧ A (Real.log r) = (1 + r) ^ (-k) := by
    unfold A; rw [Real.exp_log ht0, Real.exp_log hD0, Real.exp_log hr0]; exact ⟨rfl, rfl, rfl⟩
  have hQ_val : Q (Real.log t) = (1 - t ^ 2) ^ (-k) ∧ Q (Real.log D) = (1 - D ^ 2) ^ (-k) ∧ Q (Real.log r) = (1 - r ^ 2) ^ (-k) := by
    unfold Q
    have h1 : Real.exp (2 * Real.log t) = t ^ 2 := by rw [mul_comm, Real.exp_mul, Real.exp_log ht0, Real.rpow_two]
    have h2 : Real.exp (2 * Real.log D) = D ^ 2 := by rw [mul_comm, Real.exp_mul, Real.exp_log hD0, Real.rpow_two]
    have h3 : Real.exp (2 * Real.log r) = r ^ 2 := by rw [mul_comm, Real.exp_mul, Real.exp_log hr0, Real.rpow_two]
    rw [h1, h2, h3]; exact ⟨rfl, rfl, rfl⟩
  have hQ_ineq : 2 * (1 - r ^ 2) ^ (-k) ≤ (1 - t ^ 2) ^ (-k) + (1 - D ^ 2) ^ (-k) := by
    have hc : Q ((1 / 2 : ℝ) • Real.log t + (1 / 2 : ℝ) • Real.log D) ≤
        (1 / 2 : ℝ) • Q (Real.log t) + (1 / 2 : ℝ) • Q (Real.log D) :=
      hQ_conv.2 (Real.log_neg ht0 ht1) (Real.log_neg hD0 hD1)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hmid' : (1 / 2 : ℝ) • Real.log t + (1 / 2 : ℝ) • Real.log D = Real.log r := by
      simp only [smul_eq_mul]; exact hmid
    rw [hmid', hQ_val.1, hQ_val.2.1, hQ_val.2.2] at hc
    simp only [smul_eq_mul] at hc; linarith
  have hdiag_eq : (2 * (1 - t ^ 2)) ^ (-k) + (2 * (1 - D ^ 2)) ^ (-k) =
      (2 : ℝ) ^ (-k) * ((1 - t ^ 2) ^ (-k) + (1 - D ^ 2) ^ (-k)) := by
    rw [Real.mul_rpow (by norm_num) (by nlinarith), Real.mul_rpow (by norm_num) (by nlinarith)]; ring
  have hMk_rew : Mk k r = 4 * (1 - t * D) ^ (-k) + (2 : ℝ) ^ (-k) * (2 * (1 - r ^ 2) ^ (-k)) + 4 * (1 + r) ^ (-k) := by
    unfold Mk
    have hpow2 : (2 : ℝ) ^ (-k - 1) = (2 : ℝ) ^ (-k) / 2 := by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg_one]; ring
    rw [hpow2, hr_sq]; ring
  have hdiag_ge : (2 : ℝ) ^ (-k) * (2 * (1 - r ^ 2) ^ (-k)) ≤ (2 * (1 - t ^ 2)) ^ (-k) + (2 * (1 - D ^ 2)) ^ (-k) := by
    rw [hdiag_eq]; exact mul_le_mul_of_nonneg_left hQ_ineq (by positivity)
  have hA_le : 2 * (1 + r) ^ (-k) ≤ (1 + t) ^ (-k) + (1 + D) ^ (-k) := by
    have hc : A ((1 / 2 : ℝ) • Real.log t + (1 / 2 : ℝ) • Real.log D) ≤
        (1 / 2 : ℝ) • A (Real.log t) + (1 / 2 : ℝ) • A (Real.log D) :=
      hA_strict.convexOn.2 hyt hyD (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hmid' : (1 / 2 : ℝ) • Real.log t + (1 / 2 : ℝ) • Real.log D = Real.log r := by
      simp only [smul_eq_mul]; exact hmid
    rw [hmid', hA_val.1, hA_val.2.1, hA_val.2.2] at hc
    simp only [smul_eq_mul] at hc; linarith
  constructor
  · rw [hMk_rew]; linarith
  · intro heq
    by_contra hne
    have hlog_ne : Real.log t ≠ Real.log D := fun h => hne (Real.log_injOn_pos ht0 hD0 h)
    have hA_lt : A ((1 / 2 : ℝ) • Real.log t + (1 / 2 : ℝ) • Real.log D) <
        (1 / 2 : ℝ) • A (Real.log t) + (1 / 2 : ℝ) • A (Real.log D) :=
      hA_strict.2 hyt hyD hlog_ne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hmid' : (1 / 2 : ℝ) • Real.log t + (1 / 2 : ℝ) • Real.log D = Real.log r := by
      simp only [smul_eq_mul]; exact hmid
    rw [hmid', hA_val.1, hA_val.2.1, hA_val.2.2] at hA_lt
    simp only [smul_eq_mul] at hA_lt
    rw [hMk_rew] at heq
    linarith

end RieszContinuousS.HalfLine40Scalar
