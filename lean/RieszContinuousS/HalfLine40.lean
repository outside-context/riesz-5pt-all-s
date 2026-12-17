import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import RieszContinuousS.ContinuousEnergy
import RieszContinuousS.HalfLine40Scalar
import RieszContinuousS.HalfLine40Geom

/-!
# RieszContinuousS.HalfLine40

**100% Pure-Kernel Lean `v4.36.0` Global Optimality & Uniqueness Theorem for the 5-Point Riesz
Energy on `S²` Across the ENTIRE Unbounded Half-Line `s ∈ [40, ∞)` (`k = s/2 ≥ 20`)**
(`0 sorry`, `0 native_decide`, strictly `[propext, Classical.choice, Quot.sound]`, ZERO branch-and-bound!).

Formalizes Sections 6–10.3 of the Two-Pair Quantitative Symmetrization proof:
1. `rpow_neg_sym_strict`: strict convexity midpoint inequality for `u ↦ (1 - u)^(-k)` on `(-∞, 1)`.
2. `ecross_cosh_lb`: exact 4-term cross-interaction lower bounds via `cosh`.
3. `sign_locking_CB_pos` (Sec 7.1): weighted AM-GM + `sec7_1_min_bound` forces `C > 0 ∧ B > 0`.
4. `kw_and_kt_bounds` (Secs 7.2–8): forces `w < 58/1000`, `|ρ| < 55/1000`, `k * w < 1`,
   `D < 207/1000`, `m ≥ -25/100000`, and `3/5 < k * t`.
5. `ecross_tilt_dominance` (Sec 9): 2-branch (`C ≤ 0.15 t` vs `0.15 t ≤ C`) exact tilt dominance
   `4 * (1 - t * D)^(-k) ≤ E_cross`, with strict inequality whenever `X ≠ 0 ∨ Y ≠ 0 ∨ ρ ≠ 0`.
6. `riesz_S2_halfline_40_to_infty_optimal` & `riesz_S2_halfline_40_to_infty_unique`:
   global optimality and exact `O(3) × S₅` uniqueness of `squarePyramid (qStar (s/2))`
   for EVERY real `s ≥ 40`!
-/

namespace RieszContinuousS.HalfLine40

set_option maxHeartbeats 1600000

open RieszContinuousS.ContinuousEnergy
open RieszContinuousS.HalfLine40Scalar
open RieszContinuousS.HalfLine40Geom

/-! ## Section 1: Elementary Convexity & Weighted AM-GM Helpers -/

/-- Weighted AM-GM `(2/3, 1/3)`: for `A > 0, B > 0`, `6 * exp((2 * log A + log B) / 3) ≤ 4 * A + 2 * B`. -/
lemma weighted_amgm_4_2 {a b : ℝ} :
    6 * Real.exp ((2 * a + b) / 3) ≤ 4 * Real.exp a + 2 * Real.exp b := by
  set m := (2 * a + b) / 3
  have h1 := Real.add_one_le_exp (a - m)
  have h2 := Real.add_one_le_exp (b - m)
  have hmul1 : Real.exp m * (a - m + 1) ≤ Real.exp a := by
    have h := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos m))
    rw [← Real.exp_add] at h
    convert h using 2; ring
  have hmul2 : Real.exp m * (b - m + 1) ≤ Real.exp b := by
    have h := mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.exp_pos m))
    rw [← Real.exp_add] at h
    convert h using 2; ring
  have hcomb : 4 * (Real.exp m * (a - m + 1)) + 2 * (Real.exp m * (b - m + 1)) = 6 * Real.exp m := by
    unfold m; ring
  linarith

/-- Strict convexity midpoint inequality for `u ↦ (1 - u)^(-k)` (`k > 0`, `g ± δ < 1`):
    `2 * (1 - g)^(-k) ≤ (1 - (g + δ))^(-k) + (1 - (g - δ))^(-k)`, with strict inequality if `δ ≠ 0`. -/
lemma rpow_one_sub_neg_midpoint {k g δ : ℝ} (hk : 0 < k) (h1 : g + δ < 1) (h2 : g - δ < 1) :
    2 * (1 - g) ^ (-k) ≤ (1 - (g + δ)) ^ (-k) + (1 - (g - δ)) ^ (-k) ∧
      (δ ≠ 0 → 2 * (1 - g) ^ (-k) < (1 - (g + δ)) ^ (-k) + (1 - (g - δ)) ^ (-k)) := by
  have hg : g < 1 := by linarith
  have hp1 : 0 < 1 - (g + δ) := by linarith
  have hp2 : 0 < 1 - (g - δ) := by linarith
  have hsc : StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun u : ℝ => u ^ (-k)) := by
    apply strictConvexOn_of_deriv2_pos (convex_Ioi 0)
    · exact continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt hx))
    · intro x hx
      have hx0 : 0 < x := by simpa [interior_Ioi] using hx
      have hd1 : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun u : ℝ => u ^ (-k)) (-k * y ^ (-k - 1)) y := by
        intro y hy
        have h := (hasDerivAt_id' y).rpow_const (p := -k) (Or.inl (ne_of_gt hy))
        exact h.congr_deriv (by ring)
      have hderiv_eq : Set.EqOn (deriv (fun u : ℝ => u ^ (-k))) (fun y : ℝ => -k * y ^ (-k - 1)) (Set.Ioi 0) :=
        fun y hy => (hd1 y hy).deriv
      have hd2 : HasDerivAt (fun y : ℝ => -k * y ^ (-k - 1)) (k * (k + 1) * x ^ (-k - 2)) x := by
        have h := ((hasDerivAt_id' x).rpow_const (p := -k - 1) (Or.inl (ne_of_gt hx0))).const_mul (-k)
        exact h.congr_deriv (by ring)
      have hhd2 : HasDerivAt (deriv (fun u : ℝ => u ^ (-k))) (k * (k + 1) * x ^ (-k - 2)) x :=
        hd2.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx0) hderiv_eq)
      rw [show deriv^[2] (fun u : ℝ => u ^ (-k)) x = deriv (deriv (fun u : ℝ => u ^ (-k))) x from rfl, hhd2.deriv]
      positivity
  have hmid : (1 / 2 : ℝ) * (1 - (g + δ)) + (1 / 2 : ℝ) * (1 - (g - δ)) = 1 - g := by ring
  have hstrict : δ ≠ 0 → 2 * (1 - g) ^ (-k) < (1 - (g + δ)) ^ (-k) + (1 - (g - δ)) ^ (-k) := by
    intro hδ
    have hne : 1 - (g + δ) ≠ 1 - (g - δ) := by intro h; apply hδ; linarith
    have hlt : ((1 / 2 : ℝ) * (1 - (g + δ)) + (1 / 2 : ℝ) * (1 - (g - δ))) ^ (-k) <
        (1 / 2 : ℝ) * (1 - (g + δ)) ^ (-k) + (1 / 2 : ℝ) * (1 - (g - δ)) ^ (-k) :=
      hsc.2 hp1 hp2 hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rw [hmid] at hlt; linarith
  refine ⟨?_, hstrict⟩
  by_cases hδ : δ = 0
  · subst hδ; simp only [add_zero, sub_zero]; linarith
  · exact le_of_lt (hstrict hδ)

/-- **Cross-Energy `cosh` Lower Bound:** Given 4 dot products `g_{εη} = m + ε a + η b + ε η r < 1`,
    both `4 * exp(k*m) * cosh(k*a)` and `4 * (1 - m)^(-k) * cosh(k*a / (1 - m))` lower-bound their sum! -/
lemma ecross_cosh_lb {k m a b r : ℝ} (hk : 0 ≤ k)
    (h1 : m + a + b + r < 1) (h2 : m + a - b - r < 1)
    (h3 : m - a + b - r < 1) (h4 : m - a - b + r < 1) :
    4 * Real.exp (k * m) * Real.cosh (k * a) ≤
      (1 - (m + a + b + r)) ^ (-k) + (1 - (m + a - b - r)) ^ (-k) +
      (1 - (m - a + b - r)) ^ (-k) + (1 - (m - a - b + r)) ^ (-k) ∧
    4 * (1 - m) ^ (-k) * Real.cosh (k * a / (1 - m)) ≤
      (1 - (m + a + b + r)) ^ (-k) + (1 - (m + a - b - r)) ^ (-k) +
      (1 - (m - a + b - r)) ^ (-k) + (1 - (m - a - b + r)) ^ (-k) := by
  have hm1 : m < 1 := by linarith
  have h1mm : 0 < 1 - m := by linarith
  have hamgm : ∀ x y : ℝ, 2 * Real.exp ((x + y) / 2) ≤ Real.exp x + Real.exp y := by
    intro x y
    set u := Real.exp (x / 2); set v := Real.exp (y / 2)
    have hu2 : u ^ 2 = Real.exp x := by unfold u; rw [sq, ← Real.exp_add]; congr 1; ring
    have hv2 : v ^ 2 = Real.exp y := by unfold v; rw [sq, ← Real.exp_add]; congr 1; ring
    have huv : u * v = Real.exp ((x + y) / 2) := by unfold u v; rw [← Real.exp_add]; congr 1; ring
    nlinarith [sq_nonneg (u - v)]
  constructor
  · have e1 := rpow_one_sub_neg_ge_exp hk h1
    have e2 := rpow_one_sub_neg_ge_exp hk h2
    have e3 := rpow_one_sub_neg_ge_exp hk h3
    have e4 := rpow_one_sub_neg_ge_exp hk h4
    have p1 := hamgm (k * (m + a + b + r)) (k * (m + a - b - r))
    have p2 := hamgm (k * (m - a + b - r)) (k * (m - a - b + r))
    have havg1 : (k * (m + a + b + r) + k * (m + a - b - r)) / 2 = k * m + k * a := by ring
    have havg2 : (k * (m - a + b - r) + k * (m - a - b + r)) / 2 = k * m - k * a := by ring
    rw [havg1, Real.exp_add] at p1
    rw [havg2, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg] at p2
    rw [Real.cosh_eq]
    linarith
  · have t1 := riesz_tangent_ge hk hm1 h1
    have t2 := riesz_tangent_ge hk hm1 h2
    have t3 := riesz_tangent_ge hk hm1 h3
    have t4 := riesz_tangent_ge hk hm1 h4
    have hsub1 : m + a + b + r - m = a + b + r := by ring
    have hsub2 : m + a - b - r - m = a - b - r := by ring
    have hsub3 : m - a + b - r - m = -a + b - r := by ring
    have hsub4 : m - a - b + r - m = -a - b + r := by ring
    rw [hsub1] at t1; rw [hsub2] at t2; rw [hsub3] at t3; rw [hsub4] at t4
    have p1 := hamgm (k * (a + b + r) / (1 - m)) (k * (a - b - r) / (1 - m))
    have p2 := hamgm (k * (-a + b - r) / (1 - m)) (k * (-a - b + r) / (1 - m))
    have havg1 : (k * (a + b + r) / (1 - m) + k * (a - b - r) / (1 - m)) / 2 = k * a / (1 - m) := by ring
    have havg2 : (k * (-a + b - r) / (1 - m) + k * (-a - b + r) / (1 - m)) / 2 = -(k * a / (1 - m)) := by ring
    rw [havg1] at p1; rw [havg2] at p2
    have hpow_nn : 0 ≤ (1 - m) ^ (-k) := le_of_lt (Real.rpow_pos_of_pos h1mm _)
    have hmul1 := mul_le_mul_of_nonneg_left (add_le_add p1 p2) hpow_nn
    rw [Real.cosh_eq]
    linarith [show 4 * (1 - m) ^ (-k) * ((Real.exp (k * a / (1 - m)) + Real.exp (-(k * a / (1 - m)))) / 2) =
        (1 - m) ^ (-k) * (2 * Real.exp (k * a / (1 - m)) + 2 * Real.exp (-(k * a / (1 - m)))) by ring]

/-! ## Section 2: Sign-Locking `C > 0 ∧ B > 0` -/

/-- **Sec 7.1 Sign-Locking:** Both midpoint projections onto `W` must be strictly positive (`C > 0 ∧ B > 0`). -/
lemma sign_locking_CB_pos {k C X B Y ρ αs βs nW nEc nEb : ℝ}
    (hk : 20 ≤ k)
    (hC_abs : |C| < 16 / 100) (hB_abs : |B| < 20 / 100)
    (hX_abs : |X| < 16 / 100) (hY_abs : |Y| < 326 / 1000)
    (hρ_abs : |ρ| ≤ 2635 / 10000)
    (hαs : 911 / 1000 ≤ αs) (hβs : 911 / 1000 ≤ βs)
    (hnW : 90 / 100 < -nW) (hnEc : |nEc| < 44 / 100) (hnEb : |nEb| < 44 / 100)
    (hE_A : 4 * Real.exp (k * (C * B - ρ * X * Y)) * Real.cosh (k * βs * X) +
      2 * Real.exp (k * (nW * C + nEc * X)) < 541 / 100)
    (hE_B : 4 * Real.exp (k * (C * B - ρ * X * Y)) * Real.cosh (k * αs * Y) +
      2 * Real.exp (k * (nW * B + nEb * Y)) < 541 / 100) :
    0 < C ∧ 0 < B := by
  have hk0 : 0 < k := by linarith
  have hcosh_pos : ∀ u : ℝ, 0 < Real.cosh u := fun u => by rw [Real.cosh_eq]; positivity
  have hcosh_mono : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → Real.cosh u ≤ Real.cosh v := by
    intro u v hu huv
    rw [Real.cosh_eq, Real.cosh_eq]
    have hdiff : Real.exp v + Real.exp (-v) - (Real.exp u + Real.exp (-u)) =
        (Real.exp v - Real.exp u) * (1 - Real.exp (-(u + v))) := by
      have h1 : Real.exp v * Real.exp (-(u + v)) = Real.exp (-u) := by rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp u * Real.exp (-(u + v)) = Real.exp (-v) := by rw [← Real.exp_add]; congr 1; ring
      linarith [show (Real.exp v - Real.exp u) * (1 - Real.exp (-(u + v))) =
          Real.exp v - Real.exp u - Real.exp v * Real.exp (-(u + v)) + Real.exp u * Real.exp (-(u + v)) by ring]
    have h1 : 0 ≤ Real.exp v - Real.exp u := sub_nonneg.mpr (Real.exp_le_exp.mpr huv)
    have h2 : 0 ≤ 1 - Real.exp (-(u + v)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    linarith [mul_nonneg h1 h2]
  -- Helper: identical contradiction proof for `C ≤ 0` and `B ≤ 0`!
  have hcore : ∀ (u v_other x y_other s_c nE : ℝ),
      u ≤ 0 → |v_other| < 20 / 100 → |y_other| < 326 / 1000 →
      911 / 1000 ≤ s_c → |nE| < 44 / 100 →
      4 * Real.exp (k * (u * v_other - ρ * x * y_other)) * Real.cosh (k * s_c * x) +
        2 * Real.exp (k * (nW * u + nE * x)) < 541 / 100 → False := by
    intro u v_other x y_other s_c nE hu hv hy hsc hnE hlt
    have hlog_cosh : Real.exp (Real.log (Real.cosh (k * s_c * x))) = Real.cosh (k * s_c * x) :=
      Real.exp_log (hcosh_pos _)
    have ham := weighted_amgm_4_2 (a := k * (u * v_other - ρ * x * y_other) + Real.log (Real.cosh (k * s_c * x)))
      (b := k * (nW * u + nE * x))
    rw [Real.exp_add, hlog_cosh] at ham
    -- Bound the numerator `2 * (k*(u*v_other - ρ*x*y_other) + log cosh(k*s_c*x)) + k*(nW*u + nE*x)`:
    have h_u_term : 0 ≤ 2 * (u * v_other) + nW * u := by
      have hv_lt : v_other < 20 / 100 := (abs_lt.mp hv).2
      have : 0 ≤ (-u) * (-nW - 2 * v_other) := mul_nonneg (by linarith) (by linarith)
      linarith
    have h_x_term : -(62 / 100 : ℝ) * |x| ≤ -(2 * ρ * x * y_other) + nE * x := by
      have h1 : |2 * ρ * x * y_other| ≤ 2 * (2635 / 10000) * (326 / 1000) * |x| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hρy : |ρ| * |y_other| ≤ (2635 / 10000) * (326 / 1000) :=
          mul_le_mul hρ_abs (le_of_lt hy) (abs_nonneg _) (by norm_num)
        have hmul := mul_le_mul_of_nonneg_right hρy (abs_nonneg x)
        linarith [show 2 * |ρ| * |x| * |y_other| = 2 * (|ρ| * |y_other| * |x|) by ring,
                  show 2 * (2635 / 10000 : ℝ) * (326 / 1000) * |x| = 2 * ((2635 / 10000) * (326 / 1000) * |x|) by ring]
      have h2 : |nE * x| ≤ (44 / 100) * |x| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (le_of_lt hnE) (abs_nonneg x)
      linarith [(abs_le.mp h1).2, (abs_le.mp h2).1, abs_nonneg x]
    have hcosh_ge : Real.cosh ((911 / 1000 : ℝ) * (k * |x|)) ≤ Real.cosh (k * s_c * x) := by
      rw [← Real.cosh_abs (k * s_c * x)]
      have harg : (911 / 1000 : ℝ) * (k * |x|) ≤ |k * s_c * x| := by
        rw [abs_mul, abs_mul, abs_of_pos hk0, abs_of_pos (by linarith : 0 < s_c)]
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsc (abs_nonneg x)) (le_of_lt hk0)
        linarith
      exact hcosh_mono (by positivity) harg
    have hlog_ge : Real.log (Real.cosh ((911 / 1000 : ℝ) * (k * |x|))) ≤ Real.log (Real.cosh (k * s_c * x)) :=
      Real.log_le_log (hcosh_pos _) hcosh_ge
    have h71 := sec7_1_min_bound (x := k * |x|) (by positivity)
    have hnum_gt : -(12 / 100 : ℝ) <
        2 * (k * (u * v_other - ρ * x * y_other) + Real.log (Real.cosh (k * s_c * x))) + k * (nW * u + nE * x) := by
      have hk_x : -(62 / 100 : ℝ) * (k * |x|) ≤ k * (-(2 * ρ * x * y_other) + nE * x) := by
        have := mul_le_mul_of_nonneg_left h_x_term (le_of_lt hk0); linarith
      have hk_u : 0 ≤ k * (2 * (u * v_other) + nW * u) := mul_nonneg (le_of_lt hk0) h_u_term
      linarith
    have hexp_gt : Real.exp (-(4 / 100 : ℝ)) < Real.exp ((2 * (k * (u * v_other - ρ * x * y_other) +
        Real.log (Real.cosh (k * s_c * x))) + k * (nW * u + nE * x)) / 3) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith [exp_neg_004_gt]
  constructor
  · by_contra hle; push Not at hle
    exact hcore C B X Y βs nEc hle hB_abs hY_abs hβs hnEc hE_A
  · by_contra hle; push Not at hle
    exact hcore B C Y X αs nEb hle (lt_trans hC_abs (by norm_num)) (lt_trans hX_abs (by norm_num)) hαs hnEb
      (by convert hE_B using 3; ring)

/-! ## Section 3: Tilt-Scale Bounds (`w < 0.058`, `|ρ| < 0.055`, `kw < 1`, `kt > 0.60`, Secs 7.2–8) -/

/-- **Secs 7.2–8 Combined Scalar Bootstrap:** From `C > 0, B > 0` and pair-average bounds `< 5/100`,
    proves `w < 58/1000`, `|ρ| < 55/1000`, `k * w < 1`, `D < 207/1000`, `m ≥ -25/100000`, and `3/5 < k * t`! -/
lemma kw_and_kt_bounds {k t D C X B Y α β ρ σ E_cross E_apex : ℝ}
    (hk : 20 ≤ k) (ht0 : 0 < t) (ht16 : t < 16 / 100) (htD : t ≤ D) (hD326 : D < 326 / 1000)
    (hC_pos : 0 < C) (hB_pos : 0 < B) (hB20 : B < 20 / 100)
    (ht2 : t ^ 2 = C ^ 2 + X ^ 2) (hD2 : D ^ 2 = B ^ 2 + Y ^ 2)
    (hα_sq : α ^ 2 = 1 - t ^ 2) (hα_ge : 987 / 1000 ≤ α) (hα_le1 : α ≤ 1)
    (hβ_sq : β ^ 2 = 1 - D ^ 2) (hβ_ge : 9454 / 10000 ≤ β) (hβ_le1 : β ≤ 1)
    (hρ_abs : |ρ| ≤ 2635 / 10000) (hσ_sq : σ ^ 2 = 1 - ρ ^ 2) (hσ_ge : 9646 / 10000 ≤ σ) (hσ_le1 : σ ≤ 1)
    (havgX_p : C * B - ρ * X * Y + β * σ * X < 5 / 100)
    (havgX_m : C * B - ρ * X * Y - β * σ * X < 5 / 100)
    (havgY_p : C * B - ρ * X * Y + α * σ * Y < 5 / 100)
    (havgY_m : C * B - ρ * X * Y - α * σ * Y < 5 / 100)
    (havgR_p : C * B - ρ * X * Y + α * β * ρ < 5 / 100)
    (havgR_m : C * B - ρ * X * Y - α * β * ρ < 5 / 100)
    (hEc_X : 4 * Real.exp (k * (C * B - ρ * X * Y)) * Real.cosh (k * β * σ * X) ≤ E_cross)
    (hEc_Y : 4 * Real.exp (k * (C * B - ρ * X * Y)) * Real.cosh (k * α * σ * Y) ≤ E_cross)
    (hEa_lb : 2 * Real.exp (-k * t) + 2 * Real.exp (-k * D) ≤ E_apex)
    (hE541 : E_cross < 541 / 100)
    (hEB0 : E_cross + E_apex < B0 k) :
    let w := max |X| |Y|
    let m := C * B - ρ * X * Y
    w < 58 / 1000 ∧ |ρ| < 55 / 1000 ∧ k * w < 1 ∧ D < 207 / 1000 ∧
    97 / 100 ≤ α * σ ∧ 97 / 100 ≤ β * σ ∧ -(25 / 100000 : ℝ) ≤ m ∧ 3 / 5 < k * t := by
  intro w m
  have hk0 : 0 < k := by linarith
  have hX_le_t : |X| ≤ t := by
    have : X ^ 2 ≤ t ^ 2 := by linarith [sq_nonneg C]
    rw [← sq_abs X] at this
    exact le_of_sq_le_sq this (le_of_lt ht0)
  have hY_le_D : |Y| ≤ D := by
    have : Y ^ 2 ≤ D ^ 2 := by linarith [sq_nonneg B]
    rw [← sq_abs Y] at this
    exact le_of_sq_le_sq this (by linarith)
  have hX16 : |X| < 16 / 100 := lt_of_le_of_lt hX_le_t ht16
  have hw_nn : 0 ≤ w := le_trans (abs_nonneg X) (le_max_left _ _)
  have hXY_le : |X * Y| ≤ (16 / 100 : ℝ) * w := by
    rw [abs_mul]; exact mul_le_mul (le_of_lt hX16) (le_max_right _ _) (abs_nonneg Y) (by norm_num)
  have hm_ge : -((2635 / 10000 : ℝ) * (16 / 100) * w) ≤ m := by
    have h1 : |ρ * X * Y| ≤ (2635 / 10000 : ℝ) * ((16 / 100) * w) := by
      rw [mul_assoc, abs_mul]; exact mul_le_mul hρ_abs hXY_le (abs_nonneg _) (by norm_num)
    have hCB : 0 < C * B := mul_pos hC_pos hB_pos
    unfold m; linarith [(abs_le.mp h1).2]
  have hαs_911 : (911 / 1000 : ℝ) ≤ α * σ := by nlinarith
  have hβs_911 : (911 / 1000 : ℝ) ≤ β * σ := by nlinarith
  -- Step 1 (Sec 7.2): `w < 58/1000` and `|ρ| < 55/1000`!
  have hw_58 : w < 58 / 1000 := by
    have hX_bd : (911 / 1000 : ℝ) * |X| < 5 / 100 - m := by
      have h1 : β * σ * |X| < 5 / 100 - m := by
        rcases le_total 0 X with hx | hx
        · rw [abs_of_nonneg hx]; unfold m; linarith
        · rw [abs_of_nonpos hx]; unfold m; linarith
      have h2 : (911 / 1000 : ℝ) * |X| ≤ β * σ * |X| := mul_le_mul_of_nonneg_right hβs_911 (abs_nonneg X)
      linarith
    have hY_bd : (911 / 1000 : ℝ) * |Y| < 5 / 100 - m := by
      have h1 : α * σ * |Y| < 5 / 100 - m := by
        rcases le_total 0 Y with hy | hy
        · rw [abs_of_nonneg hy]; unfold m; linarith
        · rw [abs_of_nonpos hy]; unfold m; linarith
      have h2 : (911 / 1000 : ℝ) * |Y| ≤ α * σ * |Y| := mul_le_mul_of_nonneg_right hαs_911 (abs_nonneg Y)
      linarith
    have hw_bd : (911 / 1000 : ℝ) * w < 5 / 100 - m := by
      unfold w; rcases le_total |X| |Y| with h | h
      · rw [max_eq_right h]; exact hY_bd
      · rw [max_eq_left h]; exact hX_bd
    linarith
  have hρ_55 : |ρ| < 55 / 1000 := by
    have hαβ : (933 / 1000 : ℝ) ≤ α * β := by nlinarith
    have h1 : α * β * |ρ| < 5 / 100 - m := by
      rcases le_total 0 ρ with h | h
      · rw [abs_of_nonneg h]; unfold m; linarith
      · rw [abs_of_nonpos h]; unfold m; linarith
    have h2 : (933 / 1000 : ℝ) * |ρ| ≤ α * β * |ρ| := mul_le_mul_of_nonneg_right hαβ (abs_nonneg ρ)
    have hXY_w2 : |X * Y| ≤ (58 / 1000 : ℝ) ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul (le_trans (le_max_left _ _) (le_of_lt hw_58))
        (le_trans (le_max_right _ _) (le_of_lt hw_58)) (abs_nonneg Y) (by norm_num)
    have hm_ge2 : -((2635 / 10000 : ℝ) * (58 / 1000) ^ 2) ≤ m := by
      have h3 : |ρ * X * Y| ≤ (2635 / 10000 : ℝ) * (58 / 1000) ^ 2 := by
        rw [mul_assoc, abs_mul]; exact mul_le_mul hρ_abs hXY_w2 (abs_nonneg _) (by norm_num)
      have hCB : 0 < C * B := mul_pos hC_pos hB_pos
      unfold m; linarith [(abs_le.mp h3).2]
    linarith
  -- Step 2 (Sec 7.3): `k * w < 1`!
  have hkw_lt1 : k * w < 1 := by
    by_contra hge; push Not at hge
    have hXY_w : |X * Y| ≤ (58 / 1000 : ℝ) * w := by
      rw [abs_mul]; exact mul_le_mul (le_trans (le_max_left _ _) (le_of_lt hw_58)) (le_max_right _ _) (abs_nonneg Y) (by norm_num)
    have hm_lin : -(29 / 1000 : ℝ) * w ≤ m := by
      have h3 : |ρ * X * Y| ≤ (55 / 1000 : ℝ) * ((58 / 1000) * w) := by
        rw [mul_assoc, abs_mul]; exact mul_le_mul (le_of_lt hρ_55) hXY_w (abs_nonneg _) (by norm_num)
      have hCB : 0 < C * B := mul_pos hC_pos hB_pos
      unfold m; linarith [(abs_le.mp h3).2]
    have hcosh_mono : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → Real.cosh u ≤ Real.cosh v := by
      intro u v hu huv
      rw [Real.cosh_eq, Real.cosh_eq]
      have hdiff : Real.exp v + Real.exp (-v) - (Real.exp u + Real.exp (-u)) =
          (Real.exp v - Real.exp u) * (1 - Real.exp (-(u + v))) := by
        have h1 : Real.exp v * Real.exp (-(u + v)) = Real.exp (-u) := by rw [← Real.exp_add]; congr 1; ring
        have h2 : Real.exp u * Real.exp (-(u + v)) = Real.exp (-v) := by rw [← Real.exp_add]; congr 1; ring
        linarith [show (Real.exp v - Real.exp u) * (1 - Real.exp (-(u + v))) =
            Real.exp v - Real.exp u - Real.exp v * Real.exp (-(u + v)) + Real.exp u * Real.exp (-(u + v)) by ring]
      have hp1 : 0 ≤ Real.exp v - Real.exp u := sub_nonneg.mpr (Real.exp_le_exp.mpr huv)
      have hp2 : 0 ≤ 1 - Real.exp (-(u + v)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
      linarith [mul_nonneg hp1 hp2]
    have hEc_w : 4 * Real.exp (-(29 / 1000 : ℝ) * (k * w)) * Real.cosh ((911 / 1000 : ℝ) * (k * w)) ≤ E_cross := by
      have hexp_le : Real.exp (-(29 / 1000 : ℝ) * (k * w)) ≤ Real.exp (k * m) :=
        Real.exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_left hm_lin (le_of_lt hk0); linarith)
      have hcosh_w : Real.cosh ((911 / 1000 : ℝ) * (k * w)) ≤ max (Real.cosh (k * β * σ * X)) (Real.cosh (k * α * σ * Y)) := by
        unfold w; rcases le_total |X| |Y| with h | h
        · rw [max_eq_right h]; refine le_trans ?_ (le_max_right _ _)
          rw [← Real.cosh_abs (k * α * σ * Y)]
          refine hcosh_mono (by positivity) ?_
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hk0, abs_of_pos (by linarith : 0 < α), abs_of_pos (by linarith : 0 < σ)]
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hαs_911 (abs_nonneg Y)) (le_of_lt hk0); linarith
        · rw [max_eq_left h]; refine le_trans ?_ (le_max_left _ _)
          rw [← Real.cosh_abs (k * β * σ * X)]
          refine hcosh_mono (by positivity) ?_
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hk0, abs_of_pos (by linarith : 0 < β), abs_of_pos (by linarith : 0 < σ)]
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hβs_911 (abs_nonneg X)) (le_of_lt hk0); linarith
      have hcosh_pos : 0 ≤ Real.cosh ((911 / 1000 : ℝ) * (k * w)) := by rw [Real.cosh_eq]; positivity
      have h1 := mul_le_mul hexp_le hcosh_w hcosh_pos (le_of_lt (Real.exp_pos _))
      have h2 : 4 * Real.exp (k * m) * max (Real.cosh (k * β * σ * X)) (Real.cosh (k * α * σ * Y)) ≤ E_cross := by
        rcases le_total (Real.cosh (k * β * σ * X)) (Real.cosh (k * α * σ * Y)) with h | h
        · rw [max_eq_right h]; exact hEc_Y
        · rw [max_eq_left h]; exact hEc_X
      linarith
    have h73 := sec7_3_cosh_bound hge
    linarith
  -- Step 3: Refined bounds from `k * w < 1` (`w < 1/20 = 0.05`, `D < 0.207`, `αs, βs ≥ 0.97`, `m ≥ -0.00025`)!
  have hw_05 : w < 5 / 100 := by
    have : 20 * w ≤ k * w := mul_le_mul_of_nonneg_right hk hw_nn
    linarith
  have hD_207 : D < 207 / 1000 := by
    have hY2 : Y ^ 2 ≤ (5 / 100 : ℝ) ^ 2 := by
      rw [← sq_abs Y]; exact sq_le_sq' (by linarith [abs_nonneg Y]) (le_trans (le_max_right _ _) (le_of_lt hw_05))
    have hB2 : B ^ 2 < (20 / 100 : ℝ) ^ 2 := by
      rw [← sq_abs B, abs_of_pos hB_pos]; exact sq_lt_sq' (by linarith) hB20
    have hD2_lt : D ^ 2 < (207 / 1000 : ℝ) ^ 2 := by linarith
    by_contra hge; push Not at hge
    have : (207 / 1000 : ℝ) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by norm_num) hge 2
    linarith
  have hβ_978 : (978 / 1000 : ℝ) ≤ β := by
    have hD2_le : D ^ 2 ≤ (207 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (le_of_lt hD_207) 2
    have hβ2 : (978 / 1000 : ℝ) ^ 2 ≤ β ^ 2 := by linarith
    by_contra hlt; push Not at hlt
    have : β ^ 2 < (978 / 1000 : ℝ) ^ 2 := by
      rw [← sq_abs β, abs_of_pos (by linarith : 0 < β)]; exact sq_lt_sq' (by linarith) hlt
    linarith
  have hσ_998 : (998 / 1000 : ℝ) ≤ σ := by
    have hρ2 : ρ ^ 2 ≤ (55 / 1000 : ℝ) ^ 2 := by
      rw [← sq_abs ρ]; exact sq_le_sq' (by linarith [abs_nonneg ρ]) (le_of_lt hρ_55)
    have hσ2 : (998 / 1000 : ℝ) ^ 2 ≤ σ ^ 2 := by linarith
    by_contra hlt; push Not at hlt
    have : σ ^ 2 < (998 / 1000 : ℝ) ^ 2 := by
      rw [← sq_abs σ, abs_of_pos (by linarith : 0 < σ)]; exact sq_lt_sq' (by linarith) hlt
    linarith
  have hαs_97 : (97 / 100 : ℝ) ≤ α * σ :=
    le_trans (by norm_num) (mul_le_mul hα_ge hσ_998 (by norm_num) (by linarith))
  have hβs_97 : (97 / 100 : ℝ) ≤ β * σ :=
    le_trans (by norm_num) (mul_le_mul hβ_978 hσ_998 (by norm_num) (by linarith))
  have hm_ge_25 : -(25 / 100000 : ℝ) ≤ m := by
    have hXY : |X * Y| ≤ (5 / 100 : ℝ) ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul (le_trans (le_max_left _ _) (le_of_lt hw_05))
        (le_trans (le_max_right _ _) (le_of_lt hw_05)) (abs_nonneg Y) (by norm_num)
    have h3 : |ρ * X * Y| ≤ (55 / 1000 : ℝ) * (5 / 100) ^ 2 := by
      rw [mul_assoc, abs_mul]; exact mul_le_mul (le_of_lt hρ_55) hXY (abs_nonneg _) (by norm_num)
    have hCB : 0 < C * B := mul_pos hC_pos hB_pos
    unfold m; linarith [(abs_le.mp h3).2]
  -- Step 4 (Sec 8): `3 / 5 < k * t`!
  have hkt_gt : 3 / 5 < k * t := by
    by_contra hle; push Not at hle
    -- Elementary `cosh z ≥ 1 + z^2 / 2` (from `cosh_ge_poly4`)!
    have hcosh_quad : ∀ z : ℝ, 1 + z ^ 2 / 2 ≤ Real.cosh z := fun z => by
      have h := cosh_ge_poly4 z; nlinarith [sq_nonneg (z ^ 2)]
    set u := k * w
    have hu_nn : 0 ≤ u := mul_nonneg (le_of_lt hk0) hw_nn
    have hcosh_u : 1 + ((97 / 100 : ℝ) * u) ^ 2 / 2 ≤ max (Real.cosh (k * β * σ * X)) (Real.cosh (k * α * σ * Y)) := by
      unfold u; unfold w; rcases le_total |X| |Y| with h | h
      · rw [max_eq_right h]; refine le_trans ?_ (le_max_right _ _)
        refine le_trans ?_ (hcosh_quad (k * α * σ * Y))
        have h1 : (97 / 100 : ℝ) * (k * |Y|) ≤ |k * α * σ * Y| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hk0, abs_of_pos (by linarith : 0 < α), abs_of_pos (by linarith : 0 < σ)]
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hαs_97 (abs_nonneg Y)) (le_of_lt hk0); linarith
        have h2 : ((97 / 100 : ℝ) * (k * |Y|)) ^ 2 ≤ (k * α * σ * Y) ^ 2 := by
          rw [← sq_abs (k * α * σ * Y)]; exact pow_le_pow_left₀ (by positivity) h1 2
        linarith
      · rw [max_eq_left h]; refine le_trans ?_ (le_max_left _ _)
        refine le_trans ?_ (hcosh_quad (k * β * σ * X))
        have h1 : (97 / 100 : ℝ) * (k * |X|) ≤ |k * β * σ * X| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hk0, abs_of_pos (by linarith : 0 < β), abs_of_pos (by linarith : 0 < σ)]
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hβs_97 (abs_nonneg X)) (le_of_lt hk0); linarith
        have h2 : ((97 / 100 : ℝ) * (k * |X|)) ^ 2 ≤ (k * β * σ * X) ^ 2 := by
          rw [← sq_abs (k * β * σ * X)]; exact pow_le_pow_left₀ (by positivity) h1 2
        linarith
    have hEc_max : 4 * Real.exp (k * m) * (1 + ((97 / 100 : ℝ) * u) ^ 2 / 2) ≤ E_cross := by
      have h1 : 4 * Real.exp (k * m) * max (Real.cosh (k * β * σ * X)) (Real.cosh (k * α * σ * Y)) ≤ E_cross := by
        rcases le_total (Real.cosh (k * β * σ * X)) (Real.cosh (k * α * σ * Y)) with h | h
        · rw [max_eq_right h]; exact hEc_Y
        · rw [max_eq_left h]; exact hEc_X
      exact le_trans (mul_le_mul_of_nonneg_left hcosh_u (by positivity)) h1
    -- Lower-bound `k * m` via `t - C ≤ |X|`, `D - B ≤ |Y|`, and `|ρ * X * Y| ≤ (55/1000) * w^2`:
    have ht_sub_C : t - C ≤ w := by
      have h1 : t ≤ C + |X| := by
        have hsq : t ^ 2 ≤ (C + |X|) ^ 2 := by
          rw [ht2, add_sq, sq_abs]; linarith [mul_nonneg (le_of_lt hC_pos) (abs_nonneg X)]
        by_contra hgt; push Not at hgt
        have : (C + |X|) ^ 2 < t ^ 2 := by
          rw [← sq_abs (C + |X|), ← sq_abs t, abs_of_nonneg (by linarith [abs_nonneg X]), abs_of_pos ht0]
          exact sq_lt_sq' (by linarith [abs_nonneg X]) hgt
        linarith
      linarith [le_max_left |X| |Y|]
    have hD_sub_B : D - B ≤ w := by
      have h1 : D ≤ B + |Y| := by
        have hsq : D ^ 2 ≤ (B + |Y|) ^ 2 := by
          rw [hD2, add_sq, sq_abs]; linarith [mul_nonneg (le_of_lt hB_pos) (abs_nonneg Y)]
        by_contra hgt; push Not at hgt
        have : (B + |Y|) ^ 2 < D ^ 2 := by
          rw [← sq_abs (B + |Y|), ← sq_abs D, abs_of_nonneg (by linarith [abs_nonneg Y]), abs_of_pos (by linarith : 0 < D)]
          exact sq_lt_sq' (by linarith [abs_nonneg Y]) hgt
        linarith
      linarith [le_max_right |X| |Y|]
    have hC_le_t : C ≤ t := by
      have : C ^ 2 ≤ t ^ 2 := by linarith [sq_nonneg X]
      by_contra hgt; push Not at hgt
      have : t ^ 2 < C ^ 2 := by
        rw [← sq_abs t, ← sq_abs C, abs_of_pos ht0, abs_of_pos hC_pos]; exact sq_lt_sq' (by linarith) hgt
      linarith
    have hB_le_D : B ≤ D := by
      have : B ^ 2 ≤ D ^ 2 := by linarith [sq_nonneg Y]
      by_contra hgt; push Not at hgt
      have : D ^ 2 < B ^ 2 := by
        rw [← sq_abs D, ← sq_abs B, abs_of_pos (by linarith : 0 < D), abs_of_pos hB_pos]
        exact sq_lt_sq' (by linarith) hgt
      linarith
    have hCB_lb : t * D - (D + t) * w ≤ C * B := by
      have h1 : (t - C) * D ≤ w * D := mul_le_mul_of_nonneg_right ht_sub_C (by linarith)
      have h2 : C * (D - B) ≤ t * w :=
        mul_le_mul hC_le_t hD_sub_B (by linarith) (le_of_lt ht0)
      linarith [show t * D - C * B = (t - C) * D + C * (D - B) by ring]
    have hkm_lb : k * t * D - (D + t) * u - (55 / 1000 / 20 : ℝ) * u ^ 2 ≤ k * m := by
      have hρ_term : k * (ρ * X * Y) ≤ (55 / 1000 / 20 : ℝ) * u ^ 2 := by
        have h1 : |ρ * X * Y| ≤ (55 / 1000 : ℝ) * w ^ 2 := by
          rw [mul_assoc, abs_mul, abs_mul, sq]
          exact mul_le_mul (le_of_lt hρ_55)
            (mul_le_mul (le_max_left _ _) (le_max_right _ _) (abs_nonneg Y) hw_nn) (mul_nonneg (abs_nonneg X) (abs_nonneg Y)) (by norm_num)
        have h2 : k * (ρ * X * Y) ≤ (55 / 1000 : ℝ) * (k * w ^ 2) := by
          have := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) h1) (le_of_lt hk0); linarith
        have h3 : (55 / 1000 : ℝ) * (k * w ^ 2) * 20 ≤ (55 / 1000 : ℝ) * u ^ 2 := by
          have hkw2 : 20 * (k * w ^ 2) ≤ k * (k * w ^ 2) := mul_le_mul_of_nonneg_right hk (by positivity)
          have hu2 : k * (k * w ^ 2) = u ^ 2 := by unfold u; ring
          rw [hu2] at hkw2; linarith
        linarith
      have hCB_k : k * (t * D - (D + t) * w) ≤ k * (C * B) := mul_le_mul_of_nonneg_left hCB_lb (le_of_lt hk0)
      have heq1 : k * (t * D - (D + t) * w) = k * t * D - (D + t) * u := by unfold u; ring
      have heq2 : k * m = k * (C * B) - k * (ρ * X * Y) := by unfold m; ring
      linarith
    -- `1 + k * m ≥ 997 / 1000` (since `C * B > 0` and `k * |ρ * X * Y| ≤ (55/20000) * u^2 < 3/1000`!)
    have h1pkm : (997 / 1000 : ℝ) ≤ 1 + k * m := by
      have hu2_lt : u ^ 2 < 1 := by rw [← one_pow 2]; exact sq_lt_sq' (by linarith) hkw_lt1
      have h1 : |ρ * X * Y| ≤ (55 / 1000 : ℝ) * w ^ 2 := by
        rw [mul_assoc, abs_mul, abs_mul, sq]
        exact mul_le_mul (le_of_lt hρ_55)
          (mul_le_mul (le_max_left _ _) (le_max_right _ _) (abs_nonneg Y) hw_nn) (mul_nonneg (abs_nonneg X) (abs_nonneg Y)) (by norm_num)
      have h2 : k * (ρ * X * Y) ≤ (55 / 1000 : ℝ) * (k * w ^ 2) := by
        have := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) h1) (le_of_lt hk0); linarith
      have h3 : 20 * (k * w ^ 2) ≤ u ^ 2 := by
        have := mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ k * w ^ 2)
        linarith [show k * (k * w ^ 2) = u ^ 2 by unfold u; ring]
      have hCB : 0 < k * (C * B) := mul_pos hk0 (mul_pos hC_pos hB_pos)
      unfold m; linarith [show k * (C * B - ρ * X * Y) = k * (C * B) - k * (ρ * X * Y) by ring]
    have hexp_ge : 1 + k * m ≤ Real.exp (k * m) := by linarith [Real.add_one_le_exp (k * m)]
    have hprod_ge : (1 + k * m) * (1 + ((97 / 100 : ℝ) * u) ^ 2 / 2) ≤
        Real.exp (k * m) * (1 + ((97 / 100 : ℝ) * u) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right hexp_ge (by positivity)
    have hquad_exp : 1 + k * t * D - (D + t) ^ 2 / (16 / 10 : ℝ) ≤
        (1 + k * m) * (1 + ((97 / 100 : ℝ) * u) ^ 2 / 2) := by
      have h1 : (997 / 1000 : ℝ) * (((97 / 100 : ℝ) * u) ^ 2 / 2) ≤
          (1 + k * m) * (((97 / 100 : ℝ) * u) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right h1pkm (by positivity)
      have hsq_comp : 0 ≤ (4 / 10 : ℝ) * (u - (D + t) / (8 / 10)) ^ 2 := by positivity
      linarith [show (1 + k * m) * (1 + ((97 / 100 : ℝ) * u) ^ 2 / 2) =
          1 + k * m + (1 + k * m) * (((97 / 100 : ℝ) * u) ^ 2 / 2) by ring,
        show (4 / 10 : ℝ) * (u - (D + t) / (8 / 10)) ^ 2 =
          (4 / 10 : ℝ) * u ^ 2 - (D + t) * u + (D + t) ^ 2 / (16 / 10) by ring,
        sq_nonneg u]
    have hsec8 := sec8_lower_bound hk ht0 htD (le_of_lt hD_207) hle
    linarith
  exact ⟨hw_58, hρ_55, hkw_lt1, hD_207, hαs_97, hβs_97, hm_ge_25, hkt_gt⟩

/-! ## Section 4: Tilt Dominance (`4 * (1 - t * D)^(-k) ≤ E_cross`) -/

/-- **Sec 9 Tilt Dominance & Equality Characterization:**
    Under `k ≥ 20`, `3/5 < k * t`, `t ≤ D < 207/1000`, `k * w < 1`, `|ρ| < 55/1000`, `αs, βs ≥ 97/100`,
    we have `4 * (1 - t * D)^(-k) ≤ E_cross`, with STRICT inequality whenever `X ≠ 0 ∨ Y ≠ 0 ∨ ρ ≠ 0`! -/
lemma ecross_tilt_dominance {k t D C X B Y α β ρ σ : ℝ}
    (hk : 20 ≤ k) (ht0 : 0 < t) (ht16 : t < 16 / 100) (htD : t ≤ D) (hD207 : D < 207 / 1000)
    (hkt : 3 / 5 < k * t) (hC_pos : 0 < C) (hB_pos : 0 < B)
    (ht2 : t ^ 2 = C ^ 2 + X ^ 2) (hD2 : D ^ 2 = B ^ 2 + Y ^ 2)
    (hα_pos : 0 < α) (hβ_pos : 0 < β)
    (hαs : 97 / 100 ≤ α * σ) (hβs : 97 / 100 ≤ β * σ)
    (hρ_55 : |ρ| < 55 / 1000) (hkw : k * max |X| |Y| < 1)
    (hm_ge : -(25 / 100000 : ℝ) ≤ C * B - ρ * X * Y)
    (h1 : C * B - ρ * X * Y + α * σ * Y + β * σ * X + α * β * ρ < 1)
    (h2 : C * B - ρ * X * Y + α * σ * Y - β * σ * X - α * β * ρ < 1)
    (h3 : C * B - ρ * X * Y - α * σ * Y + β * σ * X - α * β * ρ < 1)
    (h4 : C * B - ρ * X * Y - α * σ * Y - β * σ * X + α * β * ρ < 1) :
    let m := C * B - ρ * X * Y
    let E_cross :=
      (1 - (m + α * σ * Y + β * σ * X + α * β * ρ)) ^ (-k) +
      (1 - (m + α * σ * Y - β * σ * X - α * β * ρ)) ^ (-k) +
      (1 - (m - α * σ * Y + β * σ * X - α * β * ρ)) ^ (-k) +
      (1 - (m - α * σ * Y - β * σ * X + α * β * ρ)) ^ (-k)
    4 * (1 - t * D) ^ (-k) ≤ E_cross ∧
      (X ≠ 0 ∨ Y ≠ 0 ∨ ρ ≠ 0 → 4 * (1 - t * D) ^ (-k) < E_cross) := by
  intro m E_cross
  have hk0 : 0 < k := by linarith
  have hD0 : 0 < D := lt_of_lt_of_le ht0 htD
  set w := max |X| |Y|
  have hw_nn : 0 ≤ w := le_trans (abs_nonneg X) (le_max_left _ _)
  have htD_lt : t * D < (16 / 100) * (207 / 1000) := mul_lt_mul' (le_of_lt ht16) hD207 (le_of_lt hD0) (by norm_num)
  have h1mtD : (966 / 1000 : ℝ) < 1 - t * D := by linarith
  have h1mtD_pos : 0 < 1 - t * D := by linarith
  have hC_le_t : C ≤ t := by
    have : C ^ 2 ≤ t ^ 2 := by linarith [sq_nonneg X]
    by_contra hgt; push Not at hgt
    have : t ^ 2 < C ^ 2 := by
      rw [← sq_abs t, ← sq_abs C, abs_of_pos ht0, abs_of_pos hC_pos]; exact sq_lt_sq' (by linarith) hgt
    linarith
  have hB_le_D : B ≤ D := by
    have : B ^ 2 ≤ D ^ 2 := by linarith [sq_nonneg Y]
    by_contra hgt; push Not at hgt
    have : D ^ 2 < B ^ 2 := by
      rw [← sq_abs D, ← sq_abs B, abs_of_pos hD0, abs_of_pos hB_pos]; exact sq_lt_sq' (by linarith) hgt
    linarith
  -- Case 1: `w = 0` (so `X = 0, Y = 0, C = t, B = D, m = t * D`) -> strict convexity in `ρ`!
  have hw0_case : w = 0 → 4 * (1 - t * D) ^ (-k) ≤ E_cross ∧
      (X ≠ 0 ∨ Y ≠ 0 ∨ ρ ≠ 0 → 4 * (1 - t * D) ^ (-k) < E_cross) := by
    intro hw0
    have hX0 : X = 0 := abs_eq_zero.mp (le_antisymm (hw0 ▸ le_max_left |X| |Y|) (abs_nonneg X))
    have hY0 : Y = 0 := abs_eq_zero.mp (le_antisymm (hw0 ▸ le_max_right |X| |Y|) (abs_nonneg Y))
    have hCt : C = t := by
      rw [hX0] at ht2
      have : (t - C) * (t + C) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h <;> linarith
    have hBD : B = D := by
      rw [hY0] at hD2
      have : (D - B) * (D + B) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h <;> linarith
    have hm_eq : m = t * D := by unfold m; rw [hCt, hBD, hX0, hY0]; ring
    have hEc_eq : E_cross = 2 * ((1 - (t * D + α * β * ρ)) ^ (-k) + (1 - (t * D - α * β * ρ)) ^ (-k)) := by
      unfold E_cross; rw [hm_eq, hX0, hY0]; ring_nf
    have h1' : t * D + α * β * ρ < 1 := by rw [hCt, hBD, hX0, hY0] at h1; linarith
    have h2' : t * D - α * β * ρ < 1 := by rw [hCt, hBD, hX0, hY0] at h2; linarith
    have hmid := rpow_one_sub_neg_midpoint hk0 h1' h2'
    rw [hEc_eq]
    refine ⟨by linarith [hmid.1], fun hne => ?_⟩
    have hρne : ρ ≠ 0 := by rcases hne with h | h | h; exact (h hX0).elim; exact (h hY0).elim; exact h
    have hδne : α * β * ρ ≠ 0 := mul_ne_zero (mul_ne_zero (ne_of_gt hα_pos) (ne_of_gt hβ_pos)) hρne
    linarith [hmid.2 hδne]
  -- Case 2: `0 < w` -> strict inequality `4 * (1 - t * D)^(-k) < E_cross`!
  have hwpos_case : 0 < w → 4 * (1 - t * D) ^ (-k) < E_cross := by
    intro hw_pos
    have h1mm_pos : 0 < 1 - m := by linarith
    have h1mm_le : 1 - m ≤ 100025 / 100000 := by linarith
    have hcosh_mono : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → Real.cosh u ≤ Real.cosh v := by
      intro u v hu huv
      rw [Real.cosh_eq, Real.cosh_eq]
      have hdiff : Real.exp v + Real.exp (-v) - (Real.exp u + Real.exp (-u)) =
          (Real.exp v - Real.exp u) * (1 - Real.exp (-(u + v))) := by
        have h1 : Real.exp v * Real.exp (-(u + v)) = Real.exp (-u) := by rw [← Real.exp_add]; congr 1; ring
        have h2 : Real.exp u * Real.exp (-(u + v)) = Real.exp (-v) := by rw [← Real.exp_add]; congr 1; ring
        linarith [show (Real.exp v - Real.exp u) * (1 - Real.exp (-(u + v))) =
            Real.exp v - Real.exp u - Real.exp v * Real.exp (-(u + v)) + Real.exp u * Real.exp (-(u + v)) by ring]
      have hp1 : 0 ≤ Real.exp v - Real.exp u := sub_nonneg.mpr (Real.exp_le_exp.mpr huv)
      have hp2 : 0 ≤ 1 - Real.exp (-(u + v)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
      linarith [mul_nonneg hp1 hp2]
    -- `E_cross ≥ 4 * (1 - m)^(-k) * exp((38/100) * k^2 * w^2)`!
    have hEc_exp : 4 * (1 - m) ^ (-k) * Real.exp ((38 / 100 : ℝ) * (k * w) ^ 2) ≤ E_cross := by
      have hEcY := (ecross_cosh_lb (m := C * B - ρ * X * Y) (a := α * σ * Y) (b := β * σ * X) (r := α * β * ρ)
        (le_of_lt hk0) h1 h2 h3 h4).2
      have hEcX := (ecross_cosh_lb (m := C * B - ρ * X * Y) (a := β * σ * X) (b := α * σ * Y) (r := α * β * ρ)
        (le_of_lt hk0) (by linarith) (by linarith) (by linarith) (by linarith)).2
      have hEcX' : 4 * (1 - m) ^ (-k) * Real.cosh (k * (β * σ * X) / (1 - m)) ≤ E_cross := by
        unfold E_cross m; convert hEcX using 1; ring_nf
      have hEcY' : 4 * (1 - m) ^ (-k) * Real.cosh (k * (α * σ * Y) / (1 - m)) ≤ E_cross := by
        unfold E_cross m; exact hEcY
      have harg_le : (969 / 1000 : ℝ) * (k * w) ≤ 1 := by linarith
      have hexp_le_cosh : Real.exp ((38 / 100 : ℝ) * (k * w) ^ 2) ≤ Real.cosh ((969 / 1000 : ℝ) * (k * w)) := by
        have h1' := exp_0405_sq_le_cosh (c := 1) (x := (969 / 1000 : ℝ) * (k * w)) (by norm_num)
          (by rw [abs_of_nonneg (by positivity)]; exact harg_le)
        rw [one_mul] at h1'
        refine le_trans (Real.exp_le_exp.mpr ?_) h1'
        nlinarith [sq_nonneg (k * w)]
      have hrat_α : (969 / 1000 : ℝ) ≤ α * σ / (1 - m) := by
        rw [le_div_iff₀ h1mm_pos]; linarith
      have hrat_β : (969 / 1000 : ℝ) ≤ β * σ / (1 - m) := by
        rw [le_div_iff₀ h1mm_pos]; linarith
      have hpow_nn : 0 ≤ 4 * (1 - m) ^ (-k) := mul_nonneg (by norm_num) (le_of_lt (Real.rpow_pos_of_pos h1mm_pos _))
      unfold w at *; rcases le_total |X| |Y| with h | h
      · rw [max_eq_right h] at hexp_le_cosh ⊢
        have hc : Real.cosh ((969 / 1000 : ℝ) * (k * |Y|)) ≤ Real.cosh (k * (α * σ * Y) / (1 - m)) := by
          rw [← Real.cosh_abs (k * (α * σ * Y) / (1 - m))]
          refine hcosh_mono (by positivity) ?_
          rw [abs_div, abs_of_pos h1mm_pos, abs_mul, abs_of_pos hk0, abs_mul, abs_of_pos (by linarith : 0 < α * σ)]
          have : (969 / 1000 : ℝ) * (k * |Y|) ≤ (α * σ / (1 - m)) * (k * |Y|) :=
            mul_le_mul_of_nonneg_right hrat_α (by positivity)
          linarith [show (α * σ / (1 - m)) * (k * |Y|) = k * (α * σ * |Y|) / (1 - m) by ring]
        exact le_trans (mul_le_mul_of_nonneg_left (le_trans hexp_le_cosh hc) hpow_nn) hEcY'
      · rw [max_eq_left h] at hexp_le_cosh ⊢
        have hc : Real.cosh ((969 / 1000 : ℝ) * (k * |X|)) ≤ Real.cosh (k * (β * σ * X) / (1 - m)) := by
          rw [← Real.cosh_abs (k * (β * σ * X) / (1 - m))]
          refine hcosh_mono (by positivity) ?_
          rw [abs_div, abs_of_pos h1mm_pos, abs_mul, abs_of_pos hk0, abs_mul, abs_of_pos (by linarith : 0 < β * σ)]
          have : (969 / 1000 : ℝ) * (k * |X|) ≤ (β * σ / (1 - m)) * (k * |X|) :=
            mul_le_mul_of_nonneg_right hrat_β (by positivity)
          linarith [show (β * σ / (1 - m)) * (k * |X|) = k * (β * σ * |X|) / (1 - m) by ring]
        exact le_trans (mul_le_mul_of_nonneg_left (le_trans hexp_le_cosh hc) hpow_nn) hEcX'
    -- Compare `(1 - m)^(-k) ≥ (1 - t*D)^(-k) * exp(-k * (t*D - m) / (1 - t*D))`!
    have hbase_cmp : (1 - t * D) ^ (-k) * Real.exp (-k * (t * D - m) / (1 - t * D)) ≤ (1 - m) ^ (-k) := by
      have h1' : (1 - m) / (1 - t * D) ≤ Real.exp ((t * D - m) / (1 - t * D)) := by
        have heq : (1 - m) / (1 - t * D) = 1 + (t * D - m) / (1 - t * D) := by field_simp [ne_of_gt h1mtD_pos]; ring
        rw [heq]; linarith [Real.add_one_le_exp ((t * D - m) / (1 - t * D))]
      have h2' : (Real.exp ((t * D - m) / (1 - t * D))) ^ (-k) ≤ ((1 - m) / (1 - t * D)) ^ (-k) :=
        Real.rpow_le_rpow_of_nonpos (div_pos h1mm_pos h1mtD_pos) h1' (by linarith)
      rw [← Real.exp_mul, Real.div_rpow (le_of_lt h1mm_pos) (le_of_lt h1mtD_pos)] at h2'
      rw [le_div_iff₀ (Real.rpow_pos_of_pos h1mtD_pos _)] at h2'
      have heq_e : (t * D - m) / (1 - t * D) * -k = -k * (t * D - m) / (1 - t * D) := by ring
      rw [heq_e] at h2'; linarith
    -- 2-branch bound on `t * D - m`: `k * (t * D - m) / (1 - t * D) ≤ (37/100) * (k * w)^2`!
    have htDm_bound : k * (t * D - m) / (1 - t * D) ≤ (37 / 100 : ℝ) * (k * w) ^ 2 := by
      have ht_sub : t - C = X ^ 2 / (t + C) := by
        field_simp [ne_of_gt (add_pos ht0 hC_pos)]; linarith
      have hD_sub : D - B = Y ^ 2 / (D + B) := by
        field_simp [ne_of_gt (add_pos hD0 hB_pos)]; linarith
      have hX2 : X ^ 2 ≤ w ^ 2 := by rw [← sq_abs X]; exact pow_le_pow_left₀ (abs_nonneg X) (le_max_left _ _) 2
      have hY2 : Y ^ 2 ≤ w ^ 2 := by rw [← sq_abs Y]; exact pow_le_pow_left₀ (abs_nonneg Y) (le_max_right _ _) 2
      have hρXY : ρ * X * Y ≤ (55 / 1000 : ℝ) * w ^ 2 := by
        have h1' : |ρ * X * Y| ≤ (55 / 1000 : ℝ) * w ^ 2 := by
          rw [mul_assoc, abs_mul, abs_mul, sq]
          exact mul_le_mul (le_of_lt hρ_55)
            (mul_le_mul (le_max_left _ _) (le_max_right _ _) (abs_nonneg Y) hw_nn) (mul_nonneg (abs_nonneg X) (abs_nonneg Y)) (by norm_num)
        exact le_trans (le_abs_self _) h1'
      have hCB_split : t * D - m = D / (t + C) * X ^ 2 + C / (D + B) * Y ^ 2 + ρ * X * Y := by
        have h1' : t * D - C * B = (t - C) * D + C * (D - B) := by ring
        rw [show t * D - m = t * D - C * B + ρ * X * Y by unfold m; ring, h1', ht_sub, hD_sub]; ring
      have hcoeff_le : D / (t + C) + C / (D + B) + 55 / 1000 ≤ (37 / 100 : ℝ) * k * (966 / 1000) := by
        by_cases hCsmall : C ≤ (15 / 100 : ℝ) * t
        · have hterm1 : D / (t + C) ≤ (345 / 1000 : ℝ) * k := by
            have h1' : D / (t + C) ≤ D / t := div_le_div_of_nonneg_left (le_of_lt hD0) ht0 (by linarith)
            have h2' : D / t ≤ (207 / 1000 : ℝ) / (3 / (5 * k)) :=
              div_le_div₀ (by norm_num) (le_of_lt hD207) (by positivity)
                (by rw [div_le_iff₀ (by positivity)]; linarith)
            have h3' : (207 / 1000 : ℝ) / (3 / (5 * k)) = (345 / 1000 : ℝ) * k := by field_simp [ne_of_gt hk0]; ring
            linarith
          have hterm2 : C / (D + B) ≤ 15 / 100 := by
            rw [div_le_iff₀ (add_pos hD0 hB_pos)]; linarith
          linarith
        · push Not at hCsmall
          have hterm1 : D / (t + C) ≤ (300 / 1000 : ℝ) * k := by
            have h1' : D / (t + C) ≤ D / ((115 / 100 : ℝ) * t) :=
              div_le_div_of_nonneg_left (le_of_lt hD0) (by positivity) (by linarith)
            have h2' : D / ((115 / 100 : ℝ) * t) ≤ (207 / 1000 : ℝ) / ((115 / 100) * (3 / (5 * k))) :=
              div_le_div₀ (by norm_num) (le_of_lt hD207) (by positivity)
                (by have : 3 / (5 * k) ≤ t := by rw [div_le_iff₀ (by positivity)]; linarith
                    nlinarith)
            have h3' : (207 / 1000 : ℝ) / ((115 / 100 : ℝ) * (3 / (5 * k))) = (300 / 1000 : ℝ) * k := by
              field_simp [ne_of_gt hk0]; ring
            linarith
          have hterm2 : C / (D + B) ≤ 1 := by
            rw [div_le_iff₀ (add_pos hD0 hB_pos)]; linarith
          linarith
      have htDm_le : t * D - m ≤ (37 / 100 : ℝ) * k * (966 / 1000) * w ^ 2 := by
        have h1' : D / (t + C) * X ^ 2 ≤ D / (t + C) * w ^ 2 :=
          mul_le_mul_of_nonneg_left hX2 (div_nonneg (le_of_lt hD0) (by linarith))
        have h2' : C / (D + B) * Y ^ 2 ≤ C / (D + B) * w ^ 2 :=
          mul_le_mul_of_nonneg_left hY2 (div_nonneg (le_of_lt hC_pos) (by linarith))
        have h3' : (D / (t + C) + C / (D + B) + 55 / 1000) * w ^ 2 ≤ (37 / 100 : ℝ) * k * (966 / 1000) * w ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg w)
        linarith
      rw [div_le_iff₀ h1mtD_pos]
      have hmul_k := mul_le_mul_of_nonneg_left htDm_le (le_of_lt hk0)
      have hmul_rhs : (37 / 100 : ℝ) * (k * w) ^ 2 * (966 / 1000) ≤ (37 / 100 : ℝ) * (k * w) ^ 2 * (1 - t * D) :=
        mul_le_mul_of_nonneg_left (le_of_lt h1mtD) (by positivity)
      linarith [show k * ((37 / 100 : ℝ) * k * (966 / 1000) * w ^ 2) = (37 / 100 : ℝ) * (k * w) ^ 2 * (966 / 1000) by ring]
    -- Combine: `E_cross ≥ 4 * (1 - t*D)^(-k) * exp((1/100) * (k*w)^2) > 4 * (1 - t*D)^(-k)`!
    have hexp_strict : 1 < Real.exp ((1 / 100 : ℝ) * (k * w) ^ 2) :=
      Real.one_lt_exp_iff.mpr (by positivity)
    have hcomb : 4 * (1 - t * D) ^ (-k) * Real.exp ((1 / 100 : ℝ) * (k * w) ^ 2) ≤ E_cross := by
      have hstep1 : 4 * ((1 - t * D) ^ (-k) * Real.exp (-k * (t * D - m) / (1 - t * D))) *
          Real.exp ((38 / 100 : ℝ) * (k * w) ^ 2) ≤ E_cross :=
        le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbase_cmp (by norm_num))
          (le_of_lt (Real.exp_pos _))) hEc_exp
      have hstep2 : Real.exp ((1 / 100 : ℝ) * (k * w) ^ 2) ≤
          Real.exp (-k * (t * D - m) / (1 - t * D)) * Real.exp ((38 / 100 : ℝ) * (k * w) ^ 2) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [show -k * (t * D - m) / (1 - t * D) = -(k * (t * D - m) / (1 - t * D)) by ring])
      have hmul := mul_le_mul_of_nonneg_left hstep2
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (le_of_lt (Real.rpow_pos_of_pos h1mtD_pos (-k))))
      linarith [show 4 * ((1 - t * D) ^ (-k) * Real.exp (-k * (t * D - m) / (1 - t * D))) * Real.exp ((38 / 100 : ℝ) * (k * w) ^ 2) =
          4 * (1 - t * D) ^ (-k) * (Real.exp (-k * (t * D - m) / (1 - t * D)) * Real.exp ((38 / 100 : ℝ) * (k * w) ^ 2)) by ring]
    have hpos4 : 0 < 4 * (1 - t * D) ^ (-k) := mul_pos (by norm_num) (Real.rpow_pos_of_pos h1mtD_pos _)
    have hstrict : 4 * (1 - t * D) ^ (-k) < 4 * (1 - t * D) ^ (-k) * Real.exp ((1 / 100 : ℝ) * (k * w) ^ 2) :=
      lt_mul_of_one_lt_right hpos4 hexp_strict
    linarith
  rcases eq_or_lt_of_le hw_nn with hw0 | hw_pos
  · exact hw0_case hw0.symm
  · have hlt := hwpos_case hw_pos
    exact ⟨le_of_lt hlt, fun _ => hlt⟩

/-! ## Section 5: Master Geometry + Symmetrization Assembly (Secs 6 & 10.1–10.3) -/

/-- Trig-free Lemma (Sec 6.1): In an orthonormal basis `(U, E1, E2)` with
    `B1 = r1 (sin d E1 + cos d E2) + z1 U`, `B2 = r2 (sin d E1 - cos d E2) + z2 U`,
    `N = r0 (-cos φ E1 + sin φ E2) + z0 U`, if `W` is a unit vector with `W ⊥ U`, `W ⊥ (B1 - B2)`, `N · W ≤ 0`,
    then `|((B1 + B2)/2) · W| < 20 / 100` AND `-N · W > 90 / 100`! -/
lemma sec6_trig_free_W_bounds {U E1 E2 N B1 B2 W : Vec3} {d φ r0 r1 r2 : ℝ}
    (hU : normSq3 U = 1) (hE1 : normSq3 E1 = 1) (hE2 : normSq3 E2 = 1)
    (hUE1 : dot3 U E1 = 0) (hUE2 : dot3 U E2 = 0) (hE1E2 : dot3 E1 E2 = 0)
    (hW : normSq3 W = 1) (hUW : dot3 U W = 0) (hW_diff : dot3 W (sub3 B1 B2) = 0) (hNW_le : dot3 N W ≤ 0)
    (hr0_ge : 968 / 1000 ≤ r0) (hr1_ge : 968 / 1000 ≤ r1) (hr2_ge : 968 / 1000 ≤ r2)
    (hr1_le : r1 ≤ 1) (hr2_le : r2 ≤ 1)
    (hB1_E1 : dot3 B1 E1 = r1 * Real.sin d) (hB1_E2 : dot3 B1 E2 = r1 * Real.cos d)
    (hB2_E1 : dot3 B2 E1 = r2 * Real.sin d) (hB2_E2 : dot3 B2 E2 = -r2 * Real.cos d)
    (hN_E1 : dot3 N E1 = -r0 * Real.cos φ) (hN_E2 : dot3 N E2 = r0 * Real.sin φ)
    (hd_lo : -(16 / 100 : ℝ) ≤ d) (hd_hi : d ≤ Real.pi / 6)
    (hsin_abs : |Real.sin d| < 20 / 100) (hcos_pos : 0 < Real.cos d) (hφ_abs : |φ| ≤ d + 16 / 100) :
    |dot3 (smul3 (1 / 2) (add3 B1 B2)) W| < 20 / 100 ∧ 90 / 100 < -dot3 N W := by
  have hWU : dot3 W U = 0 := by rw [dot3_comm]; exact hUW
  set w1 := dot3 W E1
  set w2 := dot3 W E2
  have hw_sq : w1 ^ 2 + w2 ^ 2 = 1 := by
    have hp := parseval_of_frame hU hE1 hE2 hUE1 hUE2 hE1E2 W
    rw [hW, hWU] at hp; linarith
  have hdot_W : ∀ v : Vec3, dot3 v W = dot3 v E1 * w1 + dot3 v E2 * w2 := by
    intro v
    have hR := (ortho_of_frame hU hE1 hE2 hUE1 hUE2 hE1E2 v W).symm
    change dot3 v W = dot3 v U * dot3 W U + dot3 v E1 * w1 + dot3 v E2 * w2 at hR
    rw [hR, hWU]; ring
  have horth : (r1 - r2) * Real.sin d * w1 + (r1 + r2) * Real.cos d * w2 = 0 := by
    have h1 := hdot_W (sub3 B1 B2)
    rw [dot3_comm (sub3 B1 B2) W, hW_diff, dot3_sub_left, dot3_sub_left, hB1_E1, hB2_E1, hB1_E2, hB2_E2] at h1
    linarith
  set A := (r1 + r2) * Real.cos d
  set Q := (r1 - r2) * Real.sin d
  set L := Real.sqrt (A ^ 2 + Q ^ 2)
  have hcos_ge : (979 / 1000 : ℝ) < Real.cos d := by
    have hs2 : Real.sin d ^ 2 < (20 / 100 : ℝ) ^ 2 := by
      rw [← sq_abs (Real.sin d)]; exact sq_lt_sq' (by linarith [abs_nonneg (Real.sin d)]) hsin_abs
    have hc2 : (979 / 1000 : ℝ) ^ 2 < Real.cos d ^ 2 := by linarith [Real.sin_sq_add_cos_sq d]
    by_contra hle; push Not at hle
    have : Real.cos d ^ 2 ≤ (979 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt hcos_pos) hle 2
    linarith
  have hA_gt : (1895 / 1000 : ℝ) < A := by unfold A; nlinarith
  have hA_pos : 0 < A := by linarith
  have hL_ge_A : A ≤ L := (Real.le_sqrt (le_of_lt hA_pos) (by positivity)).mpr (by linarith [sq_nonneg Q])
  have hL_pos : 0 < L := lt_of_lt_of_le hA_pos hL_ge_A
  have hL_sq : L ^ 2 = A ^ 2 + Q ^ 2 := Real.sq_sqrt (by positivity)
  -- Since `Q * w1 + A * w2 = 0` and `w1^2 + w2^2 = 1`: `w1^2 = A^2 / L^2`, `w2^2 = Q^2 / L^2`, `A * w2 = -Q * w1`!
  have hw1_sq : w1 ^ 2 = A ^ 2 / L ^ 2 := by
    have h1 : A ^ 2 * w2 ^ 2 = Q ^ 2 * w1 ^ 2 := by
      have : A * w2 = -(Q * w1) := by unfold A Q; linarith
      calc A ^ 2 * w2 ^ 2 = (A * w2) ^ 2 := by ring
        _ = (-(Q * w1)) ^ 2 := by rw [this]
        _ = Q ^ 2 * w1 ^ 2 := by ring
    rw [eq_div_iff (ne_of_gt (pow_pos hL_pos 2)), hL_sq]
    linear_combination A ^ 2 * hw_sq - h1
  have hw2_sq : w2 ^ 2 = Q ^ 2 / L ^ 2 := by
    rw [eq_div_iff (ne_of_gt (pow_pos hL_pos 2)), hL_sq]
    have h1 : A ^ 2 * w2 ^ 2 = Q ^ 2 * w1 ^ 2 := by
      have : A * w2 = -(Q * w1) := by unfold A Q; linarith
      calc A ^ 2 * w2 ^ 2 = (A * w2) ^ 2 := by ring
        _ = (-(Q * w1)) ^ 2 := by rw [this]
        _ = Q ^ 2 * w1 ^ 2 := by ring
    linear_combination Q ^ 2 * hw_sq + h1
  have hw1_abs : |w1| = A / L := by
    have hsq : |w1| ^ 2 = (A / L) ^ 2 := by rw [sq_abs, div_pow, hw1_sq]
    have h1 : (|w1| - A / L) * (|w1| + A / L) = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h | h
    · linarith
    · linarith [abs_nonneg w1, div_pos hA_pos hL_pos]
  -- Exact cancellation for `|b · W|`:
  -- `2 * A * (b · W) = A * ((r1 + r2) sin d * w1 + (r1 - r2) cos d * w2)`
  -- `= ((r1 + r2)^2 - (r1 - r2)^2) * sin d * cos d * w1 = 4 * r1 * r2 * sin d * cos d * w1`!
  have hbW_abs : |dot3 (smul3 (1 / 2) (add3 B1 B2)) W| < 20 / 100 := by
    have hid : 2 * A * dot3 (smul3 (1 / 2) (add3 B1 B2)) W = 4 * r1 * r2 * Real.sin d * Real.cos d * w1 := by
      rw [dot3_smul_left, hdot_W (add3 B1 B2), dot3_add_left, dot3_add_left, hB1_E1, hB2_E1, hB1_E2, hB2_E2]
      have hAw2 : A * w2 = -Q * w1 := by unfold A Q; linarith
      unfold A Q at hAw2; unfold A
      linear_combination (r1 - r2) * Real.cos d * hAw2
    have hdiv : dot3 (smul3 (1 / 2) (add3 B1 B2)) W = 2 * r1 * r2 * Real.sin d / (r1 + r2) * w1 := by
      have h1 : 2 * A = 2 * (r1 + r2) * Real.cos d := by unfold A; ring
      have hne1 : r1 + r2 ≠ 0 := by linarith
      have hne2 : Real.cos d ≠ 0 := ne_of_gt hcos_pos
      have hne3 : 2 * A ≠ 0 := by linarith
      apply mul_left_cancel₀ hne3
      rw [hid, h1]; field_simp [hne1, hne2]; ring
    rw [hdiv, abs_mul, abs_div, abs_mul, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by linarith : 0 < r1),
        abs_of_pos (by linarith : 0 < r2), abs_of_pos (by linarith : 0 < r1 + r2)]
    have hratio : 2 * r1 * r2 / (r1 + r2) ≤ 1 := by
      rw [div_le_one (by linarith)]
      nlinarith [mul_nonneg (by linarith : 0 ≤ r1) (by linarith : 0 ≤ 1 - r2),
                 mul_nonneg (by linarith : 0 ≤ r2) (by linarith : 0 ≤ 1 - r1)]
    have hw1_le1 : |w1| ≤ 1 := by rw [hw1_abs]; exact (div_le_one hL_pos).mpr hL_ge_A
    have h1 : 2 * r1 * r2 * |Real.sin d| / (r1 + r2) = (2 * r1 * r2 / (r1 + r2)) * |Real.sin d| := by ring
    rw [h1]
    have h2 : (2 * r1 * r2 / (r1 + r2)) * |Real.sin d| * |w1| ≤ 1 * |Real.sin d| * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hratio (abs_nonneg _)) hw1_le1 (abs_nonneg w1) (by positivity)
    linarith
  -- Direct bound for `-N · W = |N · W| > 90 / 100`!
  have hNW_gt : 90 / 100 < -dot3 N W := by
    have hQ_abs : |Q| < 65 / 10000 := by
      unfold Q; rw [abs_mul]
      have hdiff : |r1 - r2| ≤ 32 / 1000 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact lt_of_le_of_lt (mul_le_mul hdiff (le_of_lt hsin_abs) (abs_nonneg _) (by norm_num)) (by norm_num)
    have hw2_lt : |w2| < 4 / 1000 := by
      have hsq : |w2| ^ 2 = (|Q| / L) ^ 2 := by rw [sq_abs, div_pow, sq_abs, hw2_sq]
      have hw2_eq : |w2| = |Q| / L := by
        have h1 : (|w2| - |Q| / L) * (|w2| + |Q| / L) = 0 := by linarith
        rcases mul_eq_zero.mp h1 with h | h
        · linarith
        · linarith [abs_nonneg w2, div_nonneg (abs_nonneg Q) (le_of_lt hL_pos)]
      rw [hw2_eq, div_lt_iff₀ hL_pos]; linarith
    have hw1_gt : (9999 / 10000 : ℝ) < |w1| := by
      have h2 : w2 ^ 2 < (4 / 1000 : ℝ) ^ 2 := by
        rw [← sq_abs w2]; exact sq_lt_sq' (by linarith [abs_nonneg w2]) hw2_lt
      have h1 : (9999 / 10000 : ℝ) ^ 2 < |w1| ^ 2 := by rw [sq_abs]; linarith
      by_contra hle; push Not at hle
      have : |w1| ^ 2 ≤ (9999 / 10000 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg w1) hle 2
      linarith
    have hd_lt_202 : d < 202 / 1000 := by
      by_contra hge; push Not at hge
      have hsin_202 : (20 / 100 : ℝ) < Real.sin (202 / 1000) := by
        have h := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 202 / 1000)
        linarith
      have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hge
      linarith [(abs_lt.mp hsin_abs).2]
    have hφ_le : |φ| ≤ 362 / 1000 := by linarith
    have hcosφ_ge : (934 / 1000 : ℝ) ≤ Real.cos φ := by
      have h1 : Real.cos (362 / 1000) ≤ Real.cos φ := by
        rw [← Real.cos_abs φ]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg φ) (by linarith [Real.pi_gt_three]) hφ_le
      have h2 : 1 - (362 / 1000 : ℝ) ^ 2 / 2 ≤ Real.cos (362 / 1000) := Real.one_sub_sq_div_two_le_cos
      linarith
    have hNW_eq : -dot3 N W = |dot3 N W| := by rw [abs_of_nonpos hNW_le]
    rw [hNW_eq, hdot_W N, hN_E1, hN_E2]
    have h1 : r0 * (Real.cos φ * |w1| - |w2|) ≤ |-r0 * Real.cos φ * w1 + r0 * Real.sin φ * w2| := by
      have htri := abs_sub_abs_le_abs_sub (-r0 * Real.cos φ * w1) (-(r0 * Real.sin φ * w2))
      rw [sub_neg_eq_add] at htri
      have ha1 : |-r0 * Real.cos φ * w1| = r0 * Real.cos φ * |w1| := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < r0), abs_of_pos (by linarith : 0 < Real.cos φ)]
      have ha2 : |-(r0 * Real.sin φ * w2)| ≤ r0 * |w2| := by
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < r0)]
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one φ) (by linarith : 0 ≤ r0)) (abs_nonneg w2)
        linarith
      linarith
    have h2 : (934 / 1000 : ℝ) * (9999 / 10000) ≤ Real.cos φ * |w1| :=
      mul_le_mul hcosφ_ge (le_of_lt hw1_gt) (by norm_num) (by linarith)
    have hdiff_ge : (934 / 1000 : ℝ) * (9999 / 10000) - 4 / 1000 ≤ Real.cos φ * |w1| - |w2| := by linarith
    have h3 : (90 / 100 : ℝ) < r0 * (Real.cos φ * |w1| - |w2|) :=
      lt_of_lt_of_le (by norm_num) (mul_le_mul hr0_ge hdiff_ge (by norm_num) (by linarith))
    linarith
  exact ⟨hbW_abs, hNW_gt⟩

/-- **10-Pair Decomposition:** For any 5 distinct indices `a1, a2, b1, b2, n : Fin 5`,
    `FkSphere k P` equals the exact sum of the 4 cross pairs, 4 apex pairs, and 2 diagonal pairs! -/
lemma FkSphere_split_2_2_1 {k : ℝ} {P : Fin 5 → Vec3}
    (hS : ∀ i, OnSphere (P i)) (hD : Pairwise (fun i j => P i ≠ P j))
    {n a1 a2 b1 b2 : Fin 5}
    (h_ne : n ≠ a1 ∧ n ≠ a2 ∧ n ≠ b1 ∧ n ≠ b2 ∧ a1 ≠ a2 ∧ a1 ≠ b1 ∧ a1 ≠ b2 ∧ a2 ≠ b1 ∧ a2 ≠ b2 ∧ b1 ≠ b2) :
    FkSphere k P =
      ((1 - dot3 (P a1) (P b1)) ^ (-k) + (1 - dot3 (P a1) (P b2)) ^ (-k) +
       (1 - dot3 (P a2) (P b1)) ^ (-k) + (1 - dot3 (P a2) (P b2)) ^ (-k)) +
      ((1 - dot3 (P n) (P a1)) ^ (-k) + (1 - dot3 (P n) (P a2)) ^ (-k) +
       (1 - dot3 (P n) (P b1)) ^ (-k) + (1 - dot3 (P n) (P b2)) ^ (-k)) +
      (1 - dot3 (P a1) (P a2)) ^ (-k) + (1 - dot3 (P b1) (P b2)) ^ (-k) := by
  let f : Fin 5 → Fin 5 := ![n, a1, a2, b1, b2]
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [f] at hij <;>
      first | rfl | exact (h_ne.1 hij).elim | exact (h_ne.1 hij.symm).elim
            | exact (h_ne.2.1 hij).elim | exact (h_ne.2.1 hij.symm).elim
            | exact (h_ne.2.2.1 hij).elim | exact (h_ne.2.2.1 hij.symm).elim
            | exact (h_ne.2.2.2.1 hij).elim | exact (h_ne.2.2.2.1 hij.symm).elim
            | exact (h_ne.2.2.2.2.1 hij).elim | exact (h_ne.2.2.2.2.1 hij.symm).elim
            | exact (h_ne.2.2.2.2.2.1 hij).elim | exact (h_ne.2.2.2.2.2.1 hij.symm).elim
            | exact (h_ne.2.2.2.2.2.2.1 hij).elim | exact (h_ne.2.2.2.2.2.2.1 hij.symm).elim
            | exact (h_ne.2.2.2.2.2.2.2.1 hij).elim | exact (h_ne.2.2.2.2.2.2.2.1 hij.symm).elim
            | exact (h_ne.2.2.2.2.2.2.2.2.1 hij).elim | exact (h_ne.2.2.2.2.2.2.2.2.1 hij.symm).elim
            | exact (h_ne.2.2.2.2.2.2.2.2.2 hij).elim | exact (h_ne.2.2.2.2.2.2.2.2.2 hij.symm).elim
  let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hperm := (FkSphere_perm (k := k) P σ).symm
  have hS' : ∀ i, OnSphere ((P ∘ σ) i) := fun i => hS (σ i)
  have hD' : Pairwise (fun i j => (P ∘ σ) i ≠ (P ∘ σ) j) := fun i j hij => hD (fun h => hij (σ.injective h))
  rw [hperm, FkSphere_eq_sum_pairs hS' hD']
  dsimp only [Function.comp, σ, Equiv.ofBijective_apply, f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Abstract 2-component orthonormal expansion when `v ⊥ U` (zero `set`-unfolding). -/
private lemma ortho_expand_perp {U W E v : Vec3}
    (hU : normSq3 U = 1) (hW : normSq3 W = 1) (hE : normSq3 E = 1)
    (hUW : dot3 U W = 0) (hUE : dot3 U E = 0) (hWE : dot3 W E = 0) (hvU : dot3 v U = 0) :
    v = add3 (smul3 (dot3 v W) W) (smul3 (dot3 v E) E) := by
  have hexp := ortho_expand hU hW hE hUW hUE hWE v
  rw [hvU] at hexp
  calc v = add3 (add3 (smul3 0 U) (smul3 (dot3 v W) W)) (smul3 (dot3 v E) E) := hexp
    _ = add3 (smul3 (dot3 v W) W) (smul3 (dot3 v E) E) := by
        apply vec3_eq_of_coords <;> (unfold add3 smul3; dsimp only; ring)

/-- Abstract `t W + 0 E = t W` (zero `set`-unfolding). -/
private lemma add3_smul3_zero {W E : Vec3} {t : ℝ} :
    add3 (smul3 t W) (smul3 0 E) = smul3 t W := by
  apply vec3_eq_of_coords <;> (unfold add3 smul3; dsimp only; ring)

/-- Abstract frame-orthogonality helper for `Ec = (V - ρ U)/σ`, `Eb = (U - ρ V)/σ`
    (prevents `dot3_smul_*` from unfolding local `set` bindings `U, V, W` inside `halfline_40_master`). -/
private lemma frame_Ec_Eb_props {U V W : Vec3} {ρ σ : ℝ}
    (hU : normSq3 U = 1) (hV : normSq3 V = 1) (hW : normSq3 W = 1)
    (hUW : dot3 U W = 0) (hVW : dot3 V W = 0) (hρ : dot3 U V = ρ)
    (hσ_pos : 0 < σ) (hσ_sq : σ ^ 2 = 1 - ρ ^ 2) :
    let Ec := smul3 (1 / σ) (sub3 V (smul3 ρ U))
    let Eb := smul3 (1 / σ) (sub3 U (smul3 ρ V))
    normSq3 Ec = 1 ∧ normSq3 Eb = 1 ∧ dot3 U Ec = 0 ∧ dot3 W Ec = 0 ∧
      dot3 V Eb = 0 ∧ dot3 W Eb = 0 ∧ dot3 Ec Eb = -ρ := by
  intro Ec Eb
  have hEc : normSq3 Ec = 1 := by
    dsimp only [Ec]; rw [normSq3_smul, normSq3_sub, normSq3_smul, dot3_smul_right, hV, hU, dot3_comm V U, hρ]
    field_simp [ne_of_gt hσ_pos]; linarith
  have hEb : normSq3 Eb = 1 := by
    dsimp only [Eb]; rw [normSq3_smul, normSq3_sub, normSq3_smul, dot3_smul_right, hU, hV, hρ]
    field_simp [ne_of_gt hσ_pos]; linarith
  have hUEc : dot3 U Ec = 0 := by
    dsimp only [Ec]; rw [dot3_smul_right, dot3_sub_right, dot3_smul_right, hρ]; unfold normSq3 at hU; rw [hU]; ring
  have hWEc : dot3 W Ec = 0 := by
    dsimp only [Ec]; rw [dot3_smul_right, dot3_sub_right, dot3_smul_right, dot3_comm W V, hVW, dot3_comm W U, hUW]; ring
  have hVEb : dot3 V Eb = 0 := by
    dsimp only [Eb]; rw [dot3_smul_right, dot3_sub_right, dot3_smul_right, dot3_comm V U, hρ]; unfold normSq3 at hV; rw [hV]; ring
  have hWEb : dot3 W Eb = 0 := by
    dsimp only [Eb]; rw [dot3_smul_right, dot3_sub_right, dot3_smul_right, dot3_comm W U, hUW, dot3_comm W V, hVW]; ring
  have hEcEb : dot3 Ec Eb = -ρ := by
    dsimp only [Ec, Eb]
    rw [dot3_smul_left, dot3_smul_right, dot3_sub_left, dot3_sub_right, dot3_sub_right,
        dot3_smul_left, dot3_smul_right, dot3_smul_left, dot3_smul_right, dot3_comm V U, hρ]
    unfold normSq3 at hU hV; rw [hU, hV]
    field_simp [ne_of_gt hσ_pos]
    linear_combination ρ * hσ_sq
  exact ⟨hEc, hEb, hUEc, hWEc, hVEb, hWEb, hEcEb⟩

/-- Abstract cross-dot helper for `A1 = c + α U`, `A2 = c - α U`, `B1 = b + β V`, `B2 = b - β V`
    (prevents `dot3_smul_*` from unfolding local `set` bindings). -/
private lemma cross_dot_identities {A1 A2 B1 B2 c b U V W Ec Eb N : Vec3}
    {α β ρ σ C X B Y : ℝ}
    (hA1 : A1 = add3 c (smul3 α U)) (hA2 : A2 = sub3 c (smul3 α U))
    (hB1 : B1 = add3 b (smul3 β V)) (hB2 : B2 = sub3 b (smul3 β V))
    (hc_exp : c = add3 (smul3 C W) (smul3 X Ec)) (hb_exp : b = add3 (smul3 B W) (smul3 Y Eb))
    (hEc_def : Ec = smul3 (1 / σ) (sub3 V (smul3 ρ U))) (hEb_def : Eb = smul3 (1 / σ) (sub3 U (smul3 ρ V)))
    (hW : normSq3 W = 1) (hWEc : dot3 W Ec = 0) (hWEb : dot3 W Eb = 0) (hEcEb : dot3 Ec Eb = -ρ)
    (hρ : dot3 U V = ρ) (hcU : dot3 c U = 0) (hbV : dot3 b V = 0) (hσ_pos : 0 < σ)
    (hX : dot3 c Ec = X) (hY : dot3 b Eb = Y) :
    let m := C * B - ρ * X * Y
    dot3 c b = m ∧ dot3 c V = σ * X ∧ dot3 b U = σ * Y ∧
      dot3 A1 B1 = m + α * σ * Y + β * σ * X + α * β * ρ ∧
      dot3 A1 B2 = m + α * σ * Y - β * σ * X - α * β * ρ ∧
      dot3 A2 B1 = m - α * σ * Y + β * σ * X - α * β * ρ ∧
      dot3 A2 B2 = m - α * σ * Y - β * σ * X + α * β * ρ ∧
      dot3 N A1 = dot3 N c + α * dot3 N U ∧ dot3 N A2 = dot3 N c - α * dot3 N U ∧
      dot3 N B1 = dot3 N b + β * dot3 N V ∧ dot3 N B2 = dot3 N b - β * dot3 N V ∧
      dot3 N c = dot3 N W * C + dot3 N Ec * X ∧ dot3 N b = dot3 N W * B + dot3 N Eb * Y := by
  intro m
  have hcb_eq : dot3 c b = m := by
    rw [hc_exp, hb_exp, dot3_add_left, dot3_add_right, dot3_add_right,
        dot3_smul_left, dot3_smul_left, dot3_smul_left, dot3_smul_left,
        dot3_smul_right, dot3_smul_right, dot3_smul_right, dot3_smul_right,
        hWEb, dot3_comm Ec W, hWEc, hEcEb]; unfold normSq3 at hW; rw [hW]; dsimp only [m]; ring
  have hcV_eq : dot3 c V = σ * X := by
    have h1 : X = (dot3 c V - ρ * dot3 c U) / σ := by
      rw [← hX, hEc_def, dot3_smul_right, dot3_sub_right, dot3_smul_right]; ring
    rw [hcU, mul_zero, sub_zero] at h1
    field_simp [ne_of_gt hσ_pos] at h1; linarith
  have hbU_eq : dot3 b U = σ * Y := by
    have h1 : Y = (dot3 b U - ρ * dot3 b V) / σ := by
      rw [← hY, hEb_def, dot3_smul_right, dot3_sub_right, dot3_smul_right]; ring
    rw [hbV, mul_zero, sub_zero] at h1
    field_simp [ne_of_gt hσ_pos] at h1; linarith
  have hAB11 : dot3 A1 B1 = m + α * σ * Y + β * σ * X + α * β * ρ := by
    rw [hA1, hB1, dot3_add_left, dot3_add_right, dot3_add_right,
        dot3_smul_left, dot3_smul_right, dot3_smul_left, dot3_smul_right,
        hcb_eq, hcV_eq, dot3_comm U b, hbU_eq, hρ]; ring
  have hAB12 : dot3 A1 B2 = m + α * σ * Y - β * σ * X - α * β * ρ := by
    rw [hA1, hB2, dot3_add_left, dot3_sub_right, dot3_sub_right,
        dot3_smul_left, dot3_smul_right, dot3_smul_left, dot3_smul_right,
        hcb_eq, hcV_eq, dot3_comm U b, hbU_eq, hρ]; ring
  have hAB21 : dot3 A2 B1 = m - α * σ * Y + β * σ * X - α * β * ρ := by
    rw [hA2, hB1, dot3_sub_left, dot3_add_right, dot3_add_right,
        dot3_smul_left, dot3_smul_right, dot3_smul_left, dot3_smul_right,
        hcb_eq, hcV_eq, dot3_comm U b, hbU_eq, hρ]; ring
  have hAB22 : dot3 A2 B2 = m - α * σ * Y - β * σ * X + α * β * ρ := by
    rw [hA2, hB2, dot3_sub_left, dot3_sub_right, dot3_sub_right,
        dot3_smul_left, dot3_smul_right, dot3_smul_left, dot3_smul_right,
        hcb_eq, hcV_eq, dot3_comm U b, hbU_eq, hρ]; ring
  have hNA1 : dot3 N A1 = dot3 N c + α * dot3 N U := by rw [hA1, dot3_add_right, dot3_smul_right]
  have hNA2 : dot3 N A2 = dot3 N c - α * dot3 N U := by rw [hA2, dot3_sub_right, dot3_smul_right]
  have hNB1 : dot3 N B1 = dot3 N b + β * dot3 N V := by rw [hB1, dot3_add_right, dot3_smul_right]
  have hNB2 : dot3 N B2 = dot3 N b - β * dot3 N V := by rw [hB2, dot3_sub_right, dot3_smul_right]
  have hNc_eq : dot3 N c = dot3 N W * C + dot3 N Ec * X := by
    rw [hc_exp, dot3_add_right, dot3_smul_right, dot3_smul_right]; ring
  have hNb_eq : dot3 N b = dot3 N W * B + dot3 N Eb * Y := by
    rw [hb_exp, dot3_add_right, dot3_smul_right, dot3_smul_right]; ring
  exact ⟨hcb_eq, hcV_eq, hbU_eq, hAB11, hAB12, hAB21, hAB22, hNA1, hNA2, hNB1, hNB2, hNc_eq, hNb_eq⟩

/-- **MAIN THEOREM (Optimality + Exact `O(3) × S₅` Uniqueness on `[40, ∞)`):**
    For EVERY real `k ≥ 20` (i.e. EVERY real Riesz exponent `s = 2k ≥ 40`) and EVERY 5 distinct
    points `P : Fin 5 → Vec3` on `S²`:
    1. `Uk k ≤ FkSphere k P` (where `Uk k = FkSphere k (squarePyramid (qStar k))`), and
    2. `FkSphere k P = Uk k` if and only if `P` is congruent to `squarePyramid (qStar k)`
       up to an orthogonal transformation `R ∈ O(3)` and a permutation `σ ∈ S₅`! -/
theorem halfline_40_master {k : ℝ} (hk : 20 ≤ k) {P : Fin 5 → Vec3}
    (hS : ∀ i, OnSphere (P i)) (hD : Pairwise (fun i j => P i ≠ P j)) :
    Uk k ≤ FkSphere k P ∧
      (FkSphere k P = Uk k ↔
        ∃ (σ : Equiv.Perm (Fin 5)) (R : Vec3 → Vec3),
          IsOrtho3 R ∧ ∀ i : Fin 5, R (P (σ i)) = squarePyramid (qStar k) i) := by
  have hk0 : 0 < k := by linarith
  have hq_pos : 0 < qStar k := (qStar_mem_Ioo hk0).1
  have hq_lt1 : qStar k < 1 := (qStar_mem_Ioo hk0).2
  -- Converse of uniqueness holds unconditionally!
  have hconv : (∃ (σ : Equiv.Perm (Fin 5)) (R : Vec3 → Vec3),
      IsOrtho3 R ∧ ∀ i : Fin 5, R (P (σ i)) = squarePyramid (qStar k) i) → FkSphere k P = Uk k := by
    rintro ⟨σ, R, hR, hmap⟩
    calc FkSphere k P = FkSphere k (P ∘ σ) := (FkSphere_perm P σ).symm
      _ = FkSphere k (fun i => R (P (σ i))) := (FkSphere_ortho hR (P ∘ σ)).symm
      _ = FkSphere k (squarePyramid (qStar k)) := by congr 1; funext i; exact hmap i
      _ = Uk k := FkSphere_squarePyramid_eq_Mk hq_pos hq_lt1
  -- If `Uk k < FkSphere k P`, both goals are immediate!
  by_cases hgt : Uk k < FkSphere k P
  · exact ⟨le_of_lt hgt, ⟨fun h => (ne_of_gt hgt h).elim, fun hex => (ne_of_gt hgt (hconv hex)).elim⟩⟩
  push Not at hgt
  -- Now `FkSphere k P ≤ Uk k < min(5.41, B0 k, B1 k)`!
  have hE : FkSphere k P < 541 / 100 := lt_of_le_of_lt hgt (Uk_lt_541 hk)
  have hE_B0 : FkSphere k P < B0 k := lt_of_le_of_lt hgt (Uk_lt_B0 hk)
  have hE_B1 : FkSphere k P < B1 k := lt_of_le_of_lt hgt (Uk_lt_B1 hk)
  -- Pick minimum dot-product pair `p0 ∈ pairs5`!
  have hp5_ne : pairs5.Nonempty := ⟨(0, 1), pair_mem_pairs5 (by decide)⟩
  rcases Finset.exists_min_image pairs5 (fun p => dot3 (P p.1) (P p.2)) hp5_ne with ⟨p0, hp0, hmin⟩
  have hp0_ne : p0.1 ≠ p0.2 := ne_of_lt (Finset.mem_filter.mp hp0).2
  -- Invoke Section 5 headline theorem (`t < 0.16`, `sin d < 0.20`)!
  rcases largest_gap_sin_d_lt_020 hk hS hD hE hp0 hmin with
    ⟨i0, i1, i2, E1, E2, d, φ,
     hi01, hi02, hi12, hi0a, hi0b, hi1a, hi1b, hi2a, hi2b,
     hE1, hE2, hUE1, hUE2, hE1E2,
     ht_pos, ht_16, hα_ge,
     hz0_le, hz1_le, hz2_le, hr0_ge, hr1_ge, hr2_ge,
     hB1_E1, hB1_E2, hB2_E1, hB2_E2, hN_E1, hN_E2,
     hd_lo, hd_hi, _, hsin_abs, hcos_pos, hφ_abs⟩
  set A1 := P p0.1; set A2 := P p0.2; set N := P i0; set B1 := P i1; set B2 := P i2
  set c := smul3 (1 / 2) (add3 A1 A2)
  set t := norm3 c
  set α := Real.sqrt (1 - t ^ 2)
  set U := smul3 (1 / (2 * α)) (sub3 A1 A2)
  have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith
  have hα_pos : 0 < α := Real.sqrt_pos.mpr h1mt2
  have hα_sq : α ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (le_of_lt h1mt2)
  have hα_le1 : α ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg t])
  have ht_sq : t ^ 2 = (1 + dot3 A1 A2) / 2 := by
    unfold t c; rw [norm3_sq, normSq3_smul, normSq3_add, hS p0.1, hS p0.2]; ring
  have hU : normSq3 U = 1 := by
    unfold U; rw [normSq3_smul, normSq3_sub, hS p0.1, hS p0.2]
    have hdot : dot3 A1 A2 = 2 * t ^ 2 - 1 := by linarith
    rw [hdot]; field_simp [ne_of_gt hα_pos]; linarith
  have hcU : dot3 c U = 0 := by
    unfold c U; rw [dot3_smul_left, dot3_smul_right, dot3_add_left, dot3_sub_right, dot3_sub_right]
    have hs1 : dot3 A1 A1 = 1 := hS p0.1; have hs2 : dot3 A2 A2 = 1 := hS p0.2
    rw [hs1, hs2, dot3_comm A2 A1]; ring
  have hA1_eq : A1 = add3 c (smul3 α U) := by
    apply vec3_eq_of_coords <;> (unfold c U add3 sub3 smul3; dsimp only; field_simp [ne_of_gt hα_pos]; ring)
  have hA2_eq : A2 = sub3 c (smul3 α U) := by
    apply vec3_eq_of_coords <;> (unfold c U sub3 add3 smul3; dsimp only; field_simp [ne_of_gt hα_pos]; ring)
  -- Second pair `(B1, B2)`: midpoint `b`, norm `D`, axis `V`!
  set b := smul3 (1 / 2) (add3 B1 B2)
  set D := norm3 b
  have hD_sq : D ^ 2 = (1 + dot3 B1 B2) / 2 := by
    unfold D b; rw [norm3_sq, normSq3_smul, normSq3_add, hS i1, hS i2]; ring
  have hpair_sym : ∀ u v : Fin 5, u ≠ v → ∃ p ∈ pairs5, dot3 (P p.1) (P p.2) = dot3 (P u) (P v) := by
    intro u v huv
    rcases lt_or_gt_of_ne huv with h | h
    · exact ⟨(u, v), pair_mem_pairs5 h, rfl⟩
    · exact ⟨(v, u), pair_mem_pairs5 h, dot3_comm _ _⟩
  have htD : t ≤ D := by
    rcases hpair_sym i1 i2 hi12 with ⟨p12, hp12, hp12_eq⟩
    have hm := hmin p12 hp12; rw [hp12_eq] at hm
    have hsq : t ^ 2 ≤ D ^ 2 := by linarith
    by_contra hlt; push Not at hlt
    have : D ^ 2 < t ^ 2 := by
      rw [← sq_abs D, ← sq_abs t, abs_of_nonneg (norm3_nonneg b), abs_of_pos ht_pos]
      exact sq_lt_sq' (by linarith [norm3_nonneg b]) hlt
    linarith
  have hD_pos : 0 < D := lt_of_lt_of_le ht_pos htD
  -- Upper bound `D < 326 / 1000` from `endpoint_D_sq_bound`!
  set z1 := dot3 B1 U; set z2 := dot3 B2 U
  set r1 := Real.sqrt (1 - z1 ^ 2); set r2 := Real.sqrt (1 - z2 ^ 2)
  have hr1_pos : 0 < r1 := lt_of_lt_of_le (by norm_num) hr1_ge
  have hr2_pos : 0 < r2 := lt_of_lt_of_le (by norm_num) hr2_ge
  have hr1_le1 : r1 ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg z1])
  have hr2_le1 : r2 ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg z2])
  have hD2_lt_10617 : D ^ 2 < 10617 / 100000 := by
    have hr1_sq : r1 ^ 2 + z1 ^ 2 = 1 := by
      have hz2 : z1 ^ 2 ≤ (249 / 1000 : ℝ) ^ 2 := by
        rw [← sq_abs z1]; exact sq_le_sq' (by linarith [abs_nonneg z1]) hz1_le
      rw [Real.sq_sqrt (by linarith)]; ring
    have hr2_sq : r2 ^ 2 + z2 ^ 2 = 1 := by
      have hz2 : z2 ^ 2 ≤ (249 / 1000 : ℝ) ^ 2 := by
        rw [← sq_abs z2]; exact sq_le_sq' (by linarith [abs_nonneg z2]) hz2_le
      rw [Real.sq_sqrt (by linarith)]; ring
    have hB1B2 : dot3 B1 B2 = r1 * r2 * (-Real.cos (2 * d)) + z1 * z2 := by
      have hR := (ortho_of_frame hU hE1 hE2 hUE1 hUE2 hE1E2 B1 B2).symm
      change dot3 B1 B2 = z1 * z2 + dot3 B1 E1 * dot3 B2 E1 + dot3 B1 E2 * dot3 B2 E2 at hR
      rw [hR, hB1_E1, hB2_E1, hB1_E2, hB2_E2, Real.cos_two_mul']; ring
    have hD_ub := endpoint_D_sq_bound hr1_pos hr2_pos hr1_sq hr2_sq (d := d)
    rw [← hB1B2, ← hD_sq] at hD_ub
    have hs2 : Real.sin d ^ 2 < (20 / 100 : ℝ) ^ 2 := by
      rw [← sq_abs (Real.sin d)]; exact sq_lt_sq' (by linarith [abs_nonneg (Real.sin d)]) hsin_abs
    have hw1 : |z1 / r1| ≤ (249 / 1000 : ℝ) / (968 / 1000) := by
      rw [abs_div, abs_of_pos hr1_pos]
      exact le_trans (div_le_div_of_nonneg_right hz1_le (le_of_lt hr1_pos))
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr1_ge)
    have hw2 : |z2 / r2| ≤ (249 / 1000 : ℝ) / (968 / 1000) := by
      rw [abs_div, abs_of_pos hr2_pos]
      exact le_trans (div_le_div_of_nonneg_right hz2_le (le_of_lt hr2_pos))
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr2_ge)
    have havg_sq : ((|z1 / r1| + |z2 / r2|) / 2) ^ 2 ≤ ((249 / 1000 : ℝ) / (968 / 1000)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    linarith [show (20 / 100 : ℝ) ^ 2 + ((249 / 1000) / (968 / 1000)) ^ 2 < 10617 / 100000 by norm_num]
  have hD_326 : D < 326 / 1000 := by
    by_contra hge; push Not at hge
    have : (326 / 1000 : ℝ) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by norm_num) hge 2
    linarith
  set β := Real.sqrt (1 - D ^ 2)
  have h1mD2 : 0 < 1 - D ^ 2 := by linarith
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr h1mD2
  have hβ_sq : β ^ 2 = 1 - D ^ 2 := Real.sq_sqrt (le_of_lt h1mD2)
  have hβ_ge : (9454 / 10000 : ℝ) ≤ β := (Real.le_sqrt (by norm_num) (le_of_lt h1mD2)).mpr (by linarith)
  have hβ_le1 : β ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg D])
  set V := smul3 (1 / (2 * β)) (sub3 B1 B2)
  have hV : normSq3 V = 1 := by
    unfold V; rw [normSq3_smul, normSq3_sub, hS i1, hS i2]
    have hdot : dot3 B1 B2 = 2 * D ^ 2 - 1 := by linarith only [hD_sq]
    rw [hdot]; field_simp [ne_of_gt hβ_pos]; linarith only [hβ_sq]
  have hbV : dot3 b V = 0 := by
    unfold b V; rw [dot3_smul_left, dot3_smul_right, dot3_add_left, dot3_sub_right, dot3_sub_right]
    have hs1 : dot3 B1 B1 = 1 := hS i1; have hs2 : dot3 B2 B2 = 1 := hS i2
    rw [hs1, hs2, dot3_comm B2 B1]; ring
  have hB1_eq : B1 = add3 b (smul3 β V) := by
    apply vec3_eq_of_coords <;> (unfold b V add3 sub3 smul3; dsimp only; field_simp [ne_of_gt hβ_pos]; ring)
  have hB2_eq : B2 = sub3 b (smul3 β V) := by
    apply vec3_eq_of_coords <;> (unfold b V sub3 add3 smul3; dsimp only; field_simp [ne_of_gt hβ_pos]; ring)
  set ρ := dot3 U V
  have hρ_abs : |ρ| ≤ 2635 / 10000 := by
    have hρ_eq : ρ = (z1 - z2) / (2 * β) := by
      unfold ρ V; rw [dot3_smul_right, dot3_sub_right, dot3_comm U B1, dot3_comm U B2]; ring
    rw [hρ_eq, abs_div, abs_of_pos (by linarith : 0 < 2 * β)]
    have hnum : |z1 - z2| ≤ 498 / 1000 := by
      have := abs_sub z1 z2; linarith [abs_le.mp hz1_le, abs_le.mp hz2_le]
    exact le_trans (div_le_div_of_nonneg_right hnum (by linarith))
      (le_trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith : (2 : ℝ) * (9454 / 10000) ≤ 2 * β)) (by norm_num))
  set σ := Real.sqrt (1 - ρ ^ 2)
  have hρ2_le : ρ ^ 2 ≤ (2635 / 10000 : ℝ) ^ 2 := by
    rw [← sq_abs ρ]; exact sq_le_sq' (by linarith [abs_nonneg ρ]) hρ_abs
  have h1mρ2 : 0 < 1 - ρ ^ 2 := by linarith
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr h1mρ2
  have hσ_sq : σ ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (le_of_lt h1mρ2)
  have hσ_ge : (9646 / 10000 : ℝ) ≤ σ := (Real.le_sqrt (by norm_num) (le_of_lt h1mρ2)).mpr (by linarith)
  have hσ_le1 : σ ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg ρ])
  -- Construct `W`, `Ec`, `Eb`!
  set W0 := smul3 (1 / σ) (cross3 U V)
  set sW : ℝ := if dot3 N W0 ≤ 0 then 1 else -1
  have hsW2 : sW ^ 2 = 1 := by unfold sW; split_ifs <;> norm_num
  set W := smul3 sW W0
  have hW : normSq3 W = 1 := by
    unfold W W0; rw [normSq3_smul, normSq3_smul, normSq3_cross, hU, hV, hsW2]
    change 1 * ((1 / σ) ^ 2 * (1 * 1 - ρ ^ 2)) = 1
    field_simp [ne_of_gt hσ_pos]; linarith
  have hUW : dot3 U W = 0 := by
    unfold W W0; rw [dot3_smul_right, dot3_smul_right, dot3_comm U (cross3 U V), dot3_cross_left]; ring
  have hVW : dot3 V W = 0 := by
    unfold W W0; rw [dot3_smul_right, dot3_smul_right, dot3_comm V (cross3 U V), dot3_cross_right]; ring
  have hNW_le : dot3 N W ≤ 0 := by
    unfold W sW; rw [dot3_smul_right]; split_ifs with h <;> linarith
  have hW_diff : dot3 W (sub3 B1 B2) = 0 := by
    have hsub : sub3 B1 B2 = smul3 (2 * β) V := by
      apply vec3_eq_of_coords <;> (unfold V sub3 smul3; dsimp only; field_simp [ne_of_gt hβ_pos])
    rw [hsub, dot3_smul_right (2 * β), dot3_comm W V, hVW, mul_zero]
  set Ec := smul3 (1 / σ) (sub3 V (smul3 ρ U))
  set Eb := smul3 (1 / σ) (sub3 U (smul3 ρ V))
  have ⟨hEc, hEb, hUEc, hWEc, hVEb, hWEb, hEcEb⟩ :
      normSq3 Ec = 1 ∧ normSq3 Eb = 1 ∧ dot3 U Ec = 0 ∧ dot3 W Ec = 0 ∧
        dot3 V Eb = 0 ∧ dot3 W Eb = 0 ∧ dot3 Ec Eb = -ρ :=
    frame_Ec_Eb_props hU hV hW hUW hVW rfl hσ_pos hσ_sq
  -- Coordinates `C, X, B, Y`!
  set C := dot3 c W; set X := dot3 c Ec; set B := dot3 b W; set Y := dot3 b Eb
  have ht2_CX : t ^ 2 = C ^ 2 + X ^ 2 := by
    have hp := parseval_of_frame hU hW hEc hUW hUEc hWEc c
    rw [hcU, ← norm3_sq c] at hp; linarith
  have hD2_BY : D ^ 2 = B ^ 2 + Y ^ 2 := by
    have hp := parseval_of_frame hV hW hEb hVW hVEb hWEb b
    rw [hbV, ← norm3_sq b] at hp; linarith
  have hc_exp : c = add3 (smul3 C W) (smul3 X Ec) :=
    ortho_expand_perp hU hW hEc hUW hUEc hWEc hcU
  have hb_exp : b = add3 (smul3 B W) (smul3 Y Eb) :=
    ortho_expand_perp hV hW hEb hVW hVEb hWEb hbV
  set m := C * B - ρ * X * Y
  have ⟨hcb_eq, hcV_eq, hbU_eq, hAB11, hAB12, hAB21, hAB22, hNA1, hNA2, hNB1, hNB2, hNc_eq, hNb_eq⟩ :=
    cross_dot_identities (N := N) hA1_eq hA2_eq hB1_eq hB2_eq hc_exp hb_exp rfl rfl
      hW hWEc hWEb hEcEb rfl hcU hbV hσ_pos rfl rfl
  -- Invoke trig-free Sec 6.1 bounds on `|B| < 0.20` and `-N · W > 0.90`!
  have ⟨hB_20, hNW_gt⟩ := sec6_trig_free_W_bounds hU hE1 hE2 hUE1 hUE2 hE1E2
    hW hUW hW_diff hNW_le hr0_ge hr1_ge hr2_ge hr1_le1 hr2_le1
    hB1_E1 hB1_E2 hB2_E1 hB2_E2 hN_E1 hN_E2 hd_lo hd_hi hsin_abs hcos_pos hφ_abs
  change |B| < 20 / 100 at hB_20
  have hnEc_abs : |dot3 N Ec| < 44 / 100 := by
    have hp := parseval_of_frame hU hW hEc hUW hUEc hWEc N
    rw [hS i0] at hp
    have hNW2 : (90 / 100 : ℝ) ^ 2 < (dot3 N W) ^ 2 := by
      rw [← neg_sq (dot3 N W)]; exact pow_lt_pow_left₀ hNW_gt (by norm_num) (by norm_num)
    have h2 : (dot3 N Ec) ^ 2 < (44 / 100 : ℝ) ^ 2 := by linarith [sq_nonneg (dot3 N U)]
    rw [← sq_abs (dot3 N Ec)] at h2
    by_contra hge; push Not at hge
    have : (44 / 100 : ℝ) ^ 2 ≤ |dot3 N Ec| ^ 2 := pow_le_pow_left₀ (by norm_num) hge 2
    linarith
  have hnEb_abs : |dot3 N Eb| < 44 / 100 := by
    have hp := parseval_of_frame hV hW hEb hVW hVEb hWEb N
    rw [hS i0] at hp
    have hNW2 : (90 / 100 : ℝ) ^ 2 < (dot3 N W) ^ 2 := by
      rw [← neg_sq (dot3 N W)]; exact pow_lt_pow_left₀ hNW_gt (by norm_num) (by norm_num)
    have h2 : (dot3 N Eb) ^ 2 < (44 / 100 : ℝ) ^ 2 := by linarith [sq_nonneg (dot3 N V)]
    rw [← sq_abs (dot3 N Eb)] at h2
    by_contra hge; push Not at hge
    have : (44 / 100 : ℝ) ^ 2 ≤ |dot3 N Eb| ^ 2 := pow_le_pow_left₀ (by norm_num) hge 2
    linarith
  -- 10-pair exact energy split!
  have h5ne : i0 ≠ p0.1 ∧ i0 ≠ p0.2 ∧ i0 ≠ i1 ∧ i0 ≠ i2 ∧ p0.1 ≠ p0.2 ∧
      p0.1 ≠ i1 ∧ p0.1 ≠ i2 ∧ p0.2 ≠ i1 ∧ p0.2 ≠ i2 ∧ i1 ≠ i2 :=
    ⟨hi0a, hi0b, hi01, hi02, hp0_ne, hi1a.symm, hi2a.symm, hi1b.symm, hi2b.symm, hi12⟩
  have hsplit := FkSphere_split_2_2_1 (k := k) hS hD h5ne
  set E_cross := (1 - dot3 A1 B1) ^ (-k) + (1 - dot3 A1 B2) ^ (-k) +
      (1 - dot3 A2 B1) ^ (-k) + (1 - dot3 A2 B2) ^ (-k)
  set E_apexA := (1 - dot3 N A1) ^ (-k) + (1 - dot3 N A2) ^ (-k)
  set E_apexB := (1 - dot3 N B1) ^ (-k) + (1 - dot3 N B2) ^ (-k)
  set E_apex := E_apexA + E_apexB
  have hdiagA_eq : (1 - dot3 A1 A2) ^ (-k) = (2 * (1 - t ^ 2)) ^ (-k) := by congr 1; linarith
  have hdiagB_eq : (1 - dot3 B1 B2) ^ (-k) = (2 * (1 - D ^ 2)) ^ (-k) := by congr 1; linarith
  have hdiagA_pos : 0 < (1 - dot3 A1 A2) ^ (-k) := Real.rpow_pos_of_pos (by linarith [dot3_lt_one_of_ne (hS p0.1) (hS p0.2) (hD hp0_ne)]) _
  have hdiagB_pos : 0 < (1 - dot3 B1 B2) ^ (-k) := Real.rpow_pos_of_pos (by linarith [dot3_lt_one_of_ne (hS i1) (hS i2) (hD hi12)]) _
  have hEaA_pos : 0 < E_apexA :=
    add_pos (Real.rpow_pos_of_pos (by linarith [dot3_lt_one_of_ne (hS i0) (hS p0.1) (hD hi0a)]) _)
            (Real.rpow_pos_of_pos (by linarith [dot3_lt_one_of_ne (hS i0) (hS p0.2) (hD hi0b)]) _)
  have hEaB_pos : 0 < E_apexB :=
    add_pos (Real.rpow_pos_of_pos (by linarith [dot3_lt_one_of_ne (hS i0) (hS i1) (hD hi01)]) _)
            (Real.rpow_pos_of_pos (by linarith [dot3_lt_one_of_ne (hS i0) (hS i2) (hD hi02)]) _)
  have hF_eq : FkSphere k P = E_cross + E_apex + (2 * (1 - t ^ 2)) ^ (-k) + (2 * (1 - D ^ 2)) ^ (-k) := by
    rw [hsplit, hdiagA_eq, hdiagB_eq]; unfold E_apex E_apexA E_apexB E_cross; ring
  -- Cross `cosh` bounds!
  have h1_lt : m + α * σ * Y + β * σ * X + α * β * ρ < 1 := by rw [← hAB11]; exact dot3_lt_one_of_ne (hS p0.1) (hS i1) (hD hi1a.symm)
  have h2_lt : m + α * σ * Y - β * σ * X - α * β * ρ < 1 := by rw [← hAB12]; exact dot3_lt_one_of_ne (hS p0.1) (hS i2) (hD hi2a.symm)
  have h3_lt : m - α * σ * Y + β * σ * X - α * β * ρ < 1 := by rw [← hAB21]; exact dot3_lt_one_of_ne (hS p0.2) (hS i1) (hD hi1b.symm)
  have h4_lt : m - α * σ * Y - β * σ * X + α * β * ρ < 1 := by rw [← hAB22]; exact dot3_lt_one_of_ne (hS p0.2) (hS i2) (hD hi2b.symm)
  have hEc_Y : 4 * Real.exp (k * m) * Real.cosh (k * α * σ * Y) ≤ E_cross := by
    have h := (ecross_cosh_lb (le_of_lt hk0) h1_lt h2_lt h3_lt h4_lt).1
    unfold E_cross; rw [hAB11, hAB12, hAB21, hAB22]; convert h using 2; ring
  have hEc_X : 4 * Real.exp (k * m) * Real.cosh (k * β * σ * X) ≤ E_cross := by
    have h := (ecross_cosh_lb (m := m) (a := β * σ * X) (b := α * σ * Y) (r := α * β * ρ)
      (le_of_lt hk0) (by linarith only [h1_lt]) (by linarith only [h3_lt])
      (by linarith only [h2_lt]) (by linarith only [h4_lt])).1
    have hswap : (1 - (m + β * σ * X + α * σ * Y + α * β * ρ)) ^ (-k) +
        (1 - (m + β * σ * X - α * σ * Y - α * β * ρ)) ^ (-k) +
        (1 - (m - β * σ * X + α * σ * Y - α * β * ρ)) ^ (-k) +
        (1 - (m - β * σ * X - α * σ * Y + α * β * ρ)) ^ (-k) = E_cross := by
      unfold E_cross; rw [hAB11, hAB12, hAB21, hAB22]; dsimp only [m]
      have e1 : 1 - (C * B - ρ * X * Y + β * σ * X + α * σ * Y + α * β * ρ) =
                1 - (C * B - ρ * X * Y + α * σ * Y + β * σ * X + α * β * ρ) := by ring
      have e2 : 1 - (C * B - ρ * X * Y + β * σ * X - α * σ * Y - α * β * ρ) =
                1 - (C * B - ρ * X * Y - α * σ * Y + β * σ * X - α * β * ρ) := by ring
      have e3 : 1 - (C * B - ρ * X * Y - β * σ * X + α * σ * Y - α * β * ρ) =
                1 - (C * B - ρ * X * Y + α * σ * Y - β * σ * X - α * β * ρ) := by ring
      have e4 : 1 - (C * B - ρ * X * Y - β * σ * X - α * σ * Y + α * β * ρ) =
                1 - (C * B - ρ * X * Y - α * σ * Y - β * σ * X + α * β * ρ) := by ring
      rw [e1, e2, e3, e4]; ring
    have harg : k * (β * σ * X) = k * β * σ * X := by ring
    rw [hswap, harg] at h; exact h
  -- Apex midpoint lower bounds (both `exp` form and `(1 + t)^(-k)` form with equality characterization)!
  have hEaA_mid := rpow_one_sub_neg_midpoint hk0
    (by rw [← hNA1]; exact dot3_lt_one_of_ne (hS i0) (hS p0.1) (hD hi0a))
    (by rw [← hNA2]; exact dot3_lt_one_of_ne (hS i0) (hS p0.2) (hD hi0b))
  rw [← hNA1, ← hNA2] at hEaA_mid
  have hEaB_mid := rpow_one_sub_neg_midpoint hk0
    (by rw [← hNB1]; exact dot3_lt_one_of_ne (hS i0) (hS i1) (hD hi01))
    (by rw [← hNB2]; exact dot3_lt_one_of_ne (hS i0) (hS i2) (hD hi02))
  rw [← hNB1, ← hNB2] at hEaB_mid
  have hEaA_exp : 2 * Real.exp (k * dot3 N c) ≤ E_apexA := by
    have h1 := rpow_one_sub_neg_ge_exp (le_of_lt hk0) (by linarith [dot3_lt_one_of_ne (hS i0) (hS p0.1) (hD hi0a), dot3_lt_one_of_ne (hS i0) (hS p0.2) (hD hi0b), hNA1, hNA2] : dot3 N c < 1)
    linarith [hEaA_mid.1]
  have hEaB_exp : 2 * Real.exp (k * dot3 N b) ≤ E_apexB := by
    have h1 := rpow_one_sub_neg_ge_exp (le_of_lt hk0) (by linarith [dot3_lt_one_of_ne (hS i0) (hS i1) (hD hi01), dot3_lt_one_of_ne (hS i0) (hS i2) (hD hi02), hNB1, hNB2] : dot3 N b < 1)
    linarith [hEaB_mid.1]
  -- Apply Sec 7.1 sign-locking: `0 < C ∧ 0 < B`!
  have hC_abs : |C| < 16 / 100 := by
    have : C ^ 2 ≤ t ^ 2 := by linarith [sq_nonneg X]
    rw [← sq_abs C] at this
    exact lt_of_le_of_lt (le_of_sq_le_sq this (le_of_lt ht_pos)) ht_16
  have hX_abs : |X| < 16 / 100 := by
    have : X ^ 2 ≤ t ^ 2 := by linarith [sq_nonneg C]
    rw [← sq_abs X] at this
    exact lt_of_le_of_lt (le_of_sq_le_sq this (le_of_lt ht_pos)) ht_16
  have hY_abs : |Y| < 326 / 1000 := by
    have : Y ^ 2 ≤ D ^ 2 := by linarith [sq_nonneg B]
    rw [← sq_abs Y] at this
    exact lt_of_le_of_lt (le_of_sq_le_sq this (le_of_lt hD_pos)) hD_326
  have ⟨hC_pos, hB_pos⟩ := sign_locking_CB_pos hk hC_abs hB_20 hX_abs hY_abs hρ_abs
    (by nlinarith only [hα_ge, hσ_ge] : (911 / 1000 : ℝ) ≤ α * σ)
    (by nlinarith only [hβ_ge, hσ_ge] : (911 / 1000 : ℝ) ≤ β * σ)
    hNW_gt hnEc_abs hnEb_abs
    (by
      rw [← hNc_eq]
      have hmul : k * (β * σ) * X = k * β * σ * X := by ring
      rw [hmul]; change 4 * Real.exp (k * m) * Real.cosh (k * β * σ * X) + 2 * Real.exp (k * dot3 N c) < 541 / 100
      linarith only [hE, hF_eq, hEc_X, hEaA_exp, hEaB_pos, hdiagA_pos, hdiagB_pos, hdiagA_eq, hdiagB_eq])
    (by
      rw [← hNb_eq]
      have hmul : k * (α * σ) * Y = k * α * σ * Y := by ring
      rw [hmul]; change 4 * Real.exp (k * m) * Real.cosh (k * α * σ * Y) + 2 * Real.exp (k * dot3 N b) < 541 / 100
      linarith only [hE, hF_eq, hEc_Y, hEaB_exp, hEaA_pos, hdiagA_pos, hdiagB_pos, hdiagA_eq, hdiagB_eq])
  -- Pair-average `< 5/100` bounds for Sec 7.2!
  have hpair_avg : ∀ {u1 v1 u2 v2 : Fin 5}, u1 ≠ v1 → u2 ≠ v2 →
      ({u1, v1} : Finset (Fin 5)) ≠ {u2, v2} → (dot3 (P u1) (P v1) + dot3 (P u2) (P v2)) / 2 < 5 / 100 := by
    intro u1 v1 u2 v2 h1 h2 hset
    have hmk : ∀ a b : Fin 5, a ≠ b → ∃ p ∈ pairs5, dot3 (P p.1) (P p.2) = dot3 (P a) (P b) ∧ ({p.1, p.2} : Finset (Fin 5)) = {a, b} := by
      intro a b hab
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨(a, b), pair_mem_pairs5 h, rfl, rfl⟩
      · exact ⟨(b, a), pair_mem_pairs5 h, dot3_comm _ _, Finset.pair_comm b a⟩
    rcases hmk u1 v1 h1 with ⟨p1, hp1, heq1, hs1⟩
    rcases hmk u2 v2 h2 with ⟨p2, hp2, heq2, hs2⟩
    have hne : p1 ≠ p2 := fun h => hset (by rw [← hs1, h, hs2])
    have ha := avg2_dot_lt_005 hk hS hD hE hp1 hp2 hne
    rw [heq1, heq2] at ha; exact ha
  have hset_ne : ∀ {a b c d : Fin 5}, a ≠ c → a ≠ d → ({a, b} : Finset (Fin 5)) ≠ {c, d} := by
    intro a b c d hac had heq
    have hmem : a ∈ ({c, d} : Finset (Fin 5)) := heq ▸ Finset.mem_insert_self a {b}
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl; exact hac rfl; exact had rfl
  have havgX_p : m + β * σ * X < 5 / 100 := by
    have := hpair_avg hi1a.symm hi1b.symm (hset_ne hp0_ne hi1a.symm); linarith only [this, hAB11, hAB21]
  have havgX_m : m - β * σ * X < 5 / 100 := by
    have := hpair_avg hi2a.symm hi2b.symm (hset_ne hp0_ne hi2a.symm); linarith only [this, hAB12, hAB22]
  have havgY_p : m + α * σ * Y < 5 / 100 := by
    have := hpair_avg hi1a.symm hi2a.symm (by
      intro h; have hm : i1 ∈ ({p0.1, i2} : Finset (Fin 5)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self i1)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h' | h'; exact hi1a h'; exact hi12 h')
    linarith only [this, hAB11, hAB12]
  have havgY_m : m - α * σ * Y < 5 / 100 := by
    have := hpair_avg hi1b.symm hi2b.symm (by
      intro h; have hm : i1 ∈ ({p0.2, i2} : Finset (Fin 5)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self i1)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h' | h'; exact hi1b h'; exact hi12 h')
    linarith only [this, hAB21, hAB22]
  have havgR_p : m + α * β * ρ < 5 / 100 := by
    have := hpair_avg hi1a.symm hi2b.symm (hset_ne hp0_ne hi2a.symm); linarith only [this, hAB11, hAB22]
  have havgR_m : m - α * β * ρ < 5 / 100 := by
    have := hpair_avg hi2a.symm hi1b.symm (hset_ne hp0_ne hi1a.symm); linarith only [this, hAB12, hAB21]
  -- Apex `exp(-k t) + exp(-k D)` lower bound!
  have hNc_ge : -t ≤ dot3 N c := by
    have hcs := abs_dot3_le N c
    have hN1 : norm3 N = 1 := by unfold norm3; rw [hS i0, Real.sqrt_one]
    rw [hN1, one_mul] at hcs; exact (abs_le.mp hcs).1
  have hNb_ge : -D ≤ dot3 N b := by
    have hcs := abs_dot3_le N b
    have hN1 : norm3 N = 1 := by unfold norm3; rw [hS i0, Real.sqrt_one]
    rw [hN1, one_mul] at hcs; exact (abs_le.mp hcs).1
  have hEa_exp_lb : 2 * Real.exp (-k * t) + 2 * Real.exp (-k * D) ≤ E_apex := by
    have h1 : Real.exp (-k * t) ≤ Real.exp (k * dot3 N c) := Real.exp_le_exp.mpr (by nlinarith only [hk0, hNc_ge])
    have h2 : Real.exp (-k * D) ≤ Real.exp (k * dot3 N b) := Real.exp_le_exp.mpr (by nlinarith only [hk0, hNb_ge])
    unfold E_apex; linarith only [h1, h2, hEaA_exp, hEaB_exp]
  -- Invoke Secs 7.2–8 combined bootstrap!
  have ⟨_, hρ_55, hkw_lt1, hD_207, hαs_97, hβs_97, hm_ge_25, hkt_gt⟩ :=
    kw_and_kt_bounds hk ht_pos ht_16 htD hD_326 hC_pos hB_pos (abs_lt.mp hB_20).2
      ht2_CX hD2_BY hα_sq hα_ge hα_le1 hβ_sq hβ_ge hβ_le1 hρ_abs hσ_sq hσ_ge hσ_le1
      havgX_p havgX_m havgY_p havgY_m havgR_p havgR_m hEc_X hEc_Y hEa_exp_lb
      (by linarith only [hE, hF_eq, hdiagA_eq, hdiagB_eq, hdiagA_pos, hdiagB_pos, hEaA_pos, hEaB_pos, show E_apex = E_apexA + E_apexB from rfl])
      (by linarith only [hE_B0, hF_eq, hdiagA_eq, hdiagB_eq, hdiagA_pos, hdiagB_pos])
  -- Invoke Sec 9 tilt dominance!
  have hEc_dom := ecross_tilt_dominance hk ht_pos ht_16 htD hD_207 hkt_gt hC_pos hB_pos
    ht2_CX hD2_BY hα_pos hβ_pos hαs_97 hβs_97 hρ_55 hkw_lt1 hm_ge_25 h1_lt h2_lt h3_lt h4_lt
  have hEc_dom' : 4 * (1 - t * D) ^ (-k) ≤ E_cross ∧ (X ≠ 0 ∨ Y ≠ 0 ∨ ρ ≠ 0 → 4 * (1 - t * D) ^ (-k) < E_cross) := by
    unfold E_cross; rw [hAB11, hAB12, hAB21, hAB22]; exact hEc_dom
  -- Apex `(1 + t)^(-k)` and `(1 + D)^(-k)` bounds with strictness!
  have hNc_lt1 : dot3 N c < 1 := by
    linarith only [hNA1, hNA2, dot3_lt_one_of_ne (hS i0) (hS p0.1) (hD hi0a), dot3_lt_one_of_ne (hS i0) (hS p0.2) (hD hi0b)]
  have hNb_lt1 : dot3 N b < 1 := by
    linarith only [hNB1, hNB2, dot3_lt_one_of_ne (hS i0) (hS i1) (hD hi01), dot3_lt_one_of_ne (hS i0) (hS i2) (hD hi02)]
  have hEaA_t : 2 * (1 + t) ^ (-k) ≤ E_apexA := by
    have hmono : (1 + t) ^ (-k) ≤ (1 - dot3 N c) ^ (-k) :=
      Real.rpow_le_rpow_of_nonpos (by linarith only [hNc_lt1]) (by linarith only [hNc_ge]) (by linarith only [hk0])
    linarith only [hmono, hEaA_mid.1]
  have hEaB_D : 2 * (1 + D) ^ (-k) ≤ E_apexB := by
    have hmono : (1 + D) ^ (-k) ≤ (1 - dot3 N b) ^ (-k) :=
      Real.rpow_le_rpow_of_nonpos (by linarith only [hNb_lt1]) (by linarith only [hNb_ge]) (by linarith only [hk0])
    linarith only [hmono, hEaB_mid.1]
  have hF_eq' : FkSphere k P = E_cross + E_apexA + E_apexB + (2 * (1 - t ^ 2)) ^ (-k) + (2 * (1 - D ^ 2)) ^ (-k) := by
    rw [hF_eq]; unfold E_apex; ring
  -- Sec 10.1: `1 < k * t`!
  have hkt_gt1 : 1 < k * t := by
    by_contra hle; push Not at hle
    have h101 := sec10_1_lower_bound hk ht_pos hD_pos (by nlinarith only [ht_pos, ht_16, hD_pos, hD_207]) hkt_gt hle
    linarith only [h101, hE_B1, hF_eq', hdiagA_eq, hdiagB_eq, hdiagA_pos, hdiagB_pos, hEc_dom'.1, hEaA_t, hEaB_D]
  have hkD_gt1 : 1 < k * D := lt_of_lt_of_le hkt_gt1 (mul_le_mul_of_nonneg_left htD (le_of_lt hk0))
  -- Sec 10.2: Logarithmic symmetrization `Mk k √(t * D) ≤ FkSphere k P`!
  have h102 := sec10_2_log_sym hk0 ht_pos (by linarith only [ht_16]) hD_pos (by linarith only [hD_207]) hkt_gt1 hkD_gt1
  have hqTD_pos : 0 < Real.sqrt (t * D) := Real.sqrt_pos.mpr (mul_pos ht_pos hD_pos)
  have hqTD_lt1 : Real.sqrt (t * D) < 1 := Real.sqrt_lt' (by norm_num) |>.mpr (by nlinarith only [ht_pos, ht_16, hD_pos, hD_207])
  have hMk_min := Mk_unique_min hk0 hqTD_pos hqTD_lt1
  have hG_le_F : 4 * (1 - t * D) ^ (-k) + 2 * (1 + t) ^ (-k) + 2 * (1 + D) ^ (-k) +
      (2 * (1 - t ^ 2)) ^ (-k) + (2 * (1 - D ^ 2)) ^ (-k) ≤ FkSphere k P := by
    linarith only [hF_eq', hEc_dom'.1, hEaA_t, hEaB_D]
  have hUk_le : Uk k ≤ FkSphere k P := by linarith only [hMk_min.1, h102.1, hG_le_F]
  refine ⟨hUk_le, ⟨fun hEq => ?_, hconv⟩⟩
  -- **Sec 10.3: Equality Characterization (`FkSphere k P = Uk k`)!**
  have hEc_eq : E_cross = 4 * (1 - t * D) ^ (-k) := by
    linarith only [hEq, hMk_min.1, h102.1, hEc_dom'.1, hEaA_t, hEaB_D, hF_eq']
  have hEaA_eq : E_apexA = 2 * (1 + t) ^ (-k) := by
    linarith only [hEq, hMk_min.1, h102.1, hEc_dom'.1, hEaA_t, hEaB_D, hF_eq']
  have hEaB_eq : E_apexB = 2 * (1 + D) ^ (-k) := by
    linarith only [hEq, hMk_min.1, h102.1, hEc_dom'.1, hEaA_t, hEaB_D, hF_eq']
  have h102_eq : 4 * (1 - t * D) ^ (-k) + (2 * (1 - t ^ 2)) ^ (-k) + (2 * (1 - D ^ 2)) ^ (-k) +
      2 * (1 + t) ^ (-k) + 2 * (1 + D) ^ (-k) = Mk k (Real.sqrt (t * D)) := by
    linarith only [hEq, hMk_min.1, h102.1, hG_le_F]
  have hMk_eq : Mk k (Real.sqrt (t * D)) = Uk k := by
    linarith only [hEq, hMk_min.1, h102.1, hG_le_F]
  have ht_eq_D : t = D := h102.2 h102_eq
  have ht_eq_q : t = qStar k := by
    have hsq := hMk_min.2.mp hMk_eq
    rw [← ht_eq_D, ← sq, Real.sqrt_sq (le_of_lt ht_pos)] at hsq
    exact hsq
  have hD_eq_q : D = qStar k := ht_eq_D.symm.trans ht_eq_q
  -- Force `X = 0`, `Y = 0`, `ρ = 0`!
  have hXYρ0 : X = 0 ∧ Y = 0 ∧ ρ = 0 := by
    by_cases hX : X = 0
    · by_cases hY : Y = 0
      · by_cases hρ : ρ = 0
        · exact ⟨hX, hY, hρ⟩
        · exfalso; linarith only [hEc_eq, hEc_dom'.2 (Or.inr (Or.inr hρ))]
      · exfalso; linarith only [hEc_eq, hEc_dom'.2 (Or.inr (Or.inl hY))]
    · exfalso; linarith only [hEc_eq, hEc_dom'.2 (Or.inl hX)]
  rcases hXYρ0 with ⟨hX0, hY0, hρ0⟩
  have hCt : C = t := by
    rw [hX0] at ht2_CX
    have h0 : (t - C) * (t + C) = 0 := by nlinarith only [ht2_CX]
    rcases mul_eq_zero.mp h0 with h | h <;> linarith only [h, ht_pos, hC_pos]
  have hBD : B = D := by
    rw [hY0] at hD2_BY
    have h0 : (D - B) * (D + B) = 0 := by nlinarith only [hD2_BY]
    rcases mul_eq_zero.mp h0 with h | h <;> linarith only [h, hD_pos, hB_pos]
  have hc_W : c = smul3 t W := by rw [hc_exp, hCt, hX0]; exact add3_smul3_zero
  have hb_W : b = smul3 D W := by rw [hb_exp, hBD, hY0]; exact add3_smul3_zero
  -- Force `dot3 N U = 0`, `dot3 N V = 0`, `dot3 N W = -1`!
  have hNU0 : dot3 N U = 0 := by
    by_contra hne
    have hlt := hEaA_mid.2 (mul_ne_zero (ne_of_gt hα_pos) hne)
    have hmono : (1 + t) ^ (-k) ≤ (1 - dot3 N c) ^ (-k) :=
      Real.rpow_le_rpow_of_nonpos (by linarith only [hNc_lt1]) (by linarith only [hNc_ge]) (by linarith only [hk0])
    linarith only [hEaA_eq, hlt, hmono]
  have hNV0 : dot3 N V = 0 := by
    by_contra hne
    have hlt := hEaB_mid.2 (mul_ne_zero (ne_of_gt hβ_pos) hne)
    have hmono : (1 + D) ^ (-k) ≤ (1 - dot3 N b) ^ (-k) :=
      Real.rpow_le_rpow_of_nonpos (by linarith only [hNb_lt1]) (by linarith only [hNb_ge]) (by linarith only [hk0])
    linarith only [hEaB_eq, hlt, hmono]
  have hNc_eq_mt : dot3 N c = -t := by
    by_contra hne
    have hgt' : -t < dot3 N c := lt_of_le_of_ne hNc_ge (Ne.symm hne)
    have hlt : (1 + t) ^ (-k) < (1 - dot3 N c) ^ (-k) :=
      Real.rpow_lt_rpow_of_neg (by linarith only [hNc_lt1]) (by linarith only [hgt']) (by linarith only [hk0])
    linarith only [hEaA_eq, hEaA_mid.1, hlt]
  have hNW_m1 : dot3 N W = -1 := by
    rw [hc_W, dot3_smul_right t] at hNc_eq_mt
    have h0 : t * (dot3 N W + 1) = 0 := by linarith only [hNc_eq_mt]
    rcases mul_eq_zero.mp h0 with h | h <;> linarith only [h, ht_pos]
  -- Construct the explicit orthogonal map `R v = (dot3 v U, dot3 v V, dot3 v (neg3 W))` and permutation `σ`!
  set mW := neg3 W
  have hmW : normSq3 mW = 1 := by unfold mW normSq3; rw [dot3_neg_left, dot3_neg_right, neg_neg]; exact hW
  have hUmW : dot3 U mW = 0 := by unfold mW; rw [dot3_neg_right, hUW, neg_zero]
  have hVmW : dot3 V mW = 0 := by unfold mW; rw [dot3_neg_right, hVW, neg_zero]
  have hR_ortho : IsOrtho3 (fun v => (dot3 v U, dot3 v V, dot3 v mW)) :=
    ortho_of_frame hU hV hmW hρ0 hUmW hVmW
  let f : Fin 5 → Fin 5 := ![i0, p0.1, p0.2, i1, i2]
  have hf_inj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp [f] at hab <;>
      first | rfl | exact (h5ne.1 hab).elim | exact (h5ne.1 hab.symm).elim
            | exact (h5ne.2.1 hab).elim | exact (h5ne.2.1 hab.symm).elim
            | exact (h5ne.2.2.1 hab).elim | exact (h5ne.2.2.1 hab.symm).elim
            | exact (h5ne.2.2.2.1 hab).elim | exact (h5ne.2.2.2.1 hab.symm).elim
            | exact (h5ne.2.2.2.2.1 hab).elim | exact (h5ne.2.2.2.2.1 hab.symm).elim
            | exact (h5ne.2.2.2.2.2.1 hab).elim | exact (h5ne.2.2.2.2.2.1 hab.symm).elim
            | exact (h5ne.2.2.2.2.2.2.1 hab).elim | exact (h5ne.2.2.2.2.2.2.1 hab.symm).elim
            | exact (h5ne.2.2.2.2.2.2.2.1 hab).elim | exact (h5ne.2.2.2.2.2.2.2.1 hab.symm).elim
            | exact (h5ne.2.2.2.2.2.2.2.2.1 hab).elim | exact (h5ne.2.2.2.2.2.2.2.2.1 hab.symm).elim
            | exact (h5ne.2.2.2.2.2.2.2.2.2 hab).elim | exact (h5ne.2.2.2.2.2.2.2.2.2 hab.symm).elim
  let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨σ, fun v => (dot3 v U, dot3 v V, dot3 v mW), hR_ortho, ?_⟩
  have hα_eq : α = Real.sqrt (1 - qStar k ^ 2) := by unfold α; rw [ht_eq_q]
  have hβ_eq : β = Real.sqrt (1 - qStar k ^ 2) := by unfold β; rw [hD_eq_q]
  have hUU : dot3 U U = 1 := hU
  have hVV : dot3 V V = 1 := hV
  have hUV0 : dot3 U V = 0 := hρ0
  have hVU : dot3 V U = 0 := by rw [dot3_comm]; exact hρ0
  have hWU : dot3 W U = 0 := by rw [dot3_comm]; exact hUW
  have hWV : dot3 W V = 0 := by rw [dot3_comm]; exact hVW
  have hWmW : dot3 W mW = -1 := by unfold mW; rw [dot3_neg_right]; exact congrArg Neg.neg hW
  intro i; fin_cases i
  · -- `0 ↦ i0 (N)` -> `(0, 0, 1)`
    change (dot3 N U, dot3 N V, dot3 N mW) = (0, 0, 1)
    apply vec3_eq_of_coords <;> dsimp only
    · exact hNU0
    · exact hNV0
    · unfold mW; rw [dot3_neg_right, hNW_m1, neg_neg]
  · -- `1 ↦ p0.1 (A1)` -> `(√(1 - q*²), 0, -q*)`
    change (dot3 A1 U, dot3 A1 V, dot3 A1 mW) = (Real.sqrt (1 - qStar k ^ 2), 0, -qStar k)
    rw [hA1_eq, hc_W]
    apply vec3_eq_of_coords <;> dsimp only
    · rw [dot3_add_left, dot3_smul_left t, dot3_smul_left α, hWU, hUU, hα_eq]; ring
    · rw [dot3_add_left, dot3_smul_left t, dot3_smul_left α, hWV, hUV0]; ring
    · rw [dot3_add_left, dot3_smul_left t, dot3_smul_left α, hWmW, hUmW, ht_eq_q]; ring
  · -- `2 ↦ p0.2 (A2)` -> `(-√(1 - q*²), 0, -q*)`
    change (dot3 A2 U, dot3 A2 V, dot3 A2 mW) = (-Real.sqrt (1 - qStar k ^ 2), 0, -qStar k)
    rw [hA2_eq, hc_W]
    apply vec3_eq_of_coords <;> dsimp only
    · rw [dot3_sub_left, dot3_smul_left t, dot3_smul_left α, hWU, hUU, hα_eq]; ring
    · rw [dot3_sub_left, dot3_smul_left t, dot3_smul_left α, hWV, hUV0]; ring
    · rw [dot3_sub_left, dot3_smul_left t, dot3_smul_left α, hWmW, hUmW, ht_eq_q]; ring
  · -- `3 ↦ i1 (B1)` -> `(0, √(1 - q*²), -q*)`
    change (dot3 B1 U, dot3 B1 V, dot3 B1 mW) = (0, Real.sqrt (1 - qStar k ^ 2), -qStar k)
    rw [hB1_eq, hb_W]
    apply vec3_eq_of_coords <;> dsimp only
    · rw [dot3_add_left, dot3_smul_left D, dot3_smul_left β, hWU, hVU]; ring
    · rw [dot3_add_left, dot3_smul_left D, dot3_smul_left β, hWV, hVV, hβ_eq]; ring
    · rw [dot3_add_left, dot3_smul_left D, dot3_smul_left β, hWmW, hVmW, hD_eq_q]; ring
  · -- `4 ↦ i2 (B2)` -> `(0, -√(1 - q*²), -q*)`
    change (dot3 B2 U, dot3 B2 V, dot3 B2 mW) = (0, -Real.sqrt (1 - qStar k ^ 2), -qStar k)
    rw [hB2_eq, hb_W]
    apply vec3_eq_of_coords <;> dsimp only
    · rw [dot3_sub_left, dot3_smul_left D, dot3_smul_left β, hWU, hVU]; ring
    · rw [dot3_sub_left, dot3_smul_left D, dot3_smul_left β, hWV, hVV, hβ_eq]; ring
    · rw [dot3_sub_left, dot3_smul_left D, dot3_smul_left β, hWmW, hVmW, hD_eq_q]; ring

/-! ## Section 6: Public Headline Theorems (In Terms of Riesz Exponent `s ≥ 40`) -/

/-- **HEADLINE THEOREM 1 (Global Optimality for ALL Real `s ∈ [40, ∞)`):**
    For EVERY real Riesz exponent `s ≥ 40` and EVERY 5 distinct points `P` on `S²`,
    the canonical square pyramid `squarePyramid (qStar (s / 2))` globally minimizes the
    normalized Riesz `s`-energy `FkSphere (s / 2) P = ∑_{i < j} (2 / ‖P i - P j‖²)^(s/2)`! -/
theorem riesz_S2_halfline_40_to_infty_optimal {s : ℝ} (hs : 40 ≤ s) {P : Fin 5 → Vec3}
    (hS : ∀ i, OnSphere (P i)) (hD : Pairwise (fun i j => P i ≠ P j)) :
    FkSphere (s / 2) (squarePyramid (qStar (s / 2))) ≤ FkSphere (s / 2) P := by
  have hk : 20 ≤ s / 2 := by linarith
  have hk0 : 0 < s / 2 := by linarith
  have hq := qStar_mem_Ioo hk0
  rw [FkSphere_squarePyramid_eq_Mk hq.1 hq.2]
  exact (halfline_40_master hk hS hD).1

/-- **HEADLINE THEOREM 2 (Exact `O(3) × S₅` Uniqueness for ALL Real `s ∈ [40, ∞)`):**
    For EVERY real Riesz exponent `s ≥ 40` and EVERY 5 distinct points `P` on `S²`,
    `P` achieves the global minimum Riesz `s`-energy IF AND ONLY IF `P` is congruent to
    `squarePyramid (qStar (s / 2))` up to an orthogonal transformation `R ∈ O(3)` and a permutation `σ ∈ S₅`! -/
theorem riesz_S2_halfline_40_to_infty_unique {s : ℝ} (hs : 40 ≤ s) {P : Fin 5 → Vec3}
    (hS : ∀ i, OnSphere (P i)) (hD : Pairwise (fun i j => P i ≠ P j)) :
    FkSphere (s / 2) P = FkSphere (s / 2) (squarePyramid (qStar (s / 2))) ↔
      ∃ (σ : Equiv.Perm (Fin 5)) (R : Vec3 → Vec3),
        IsOrtho3 R ∧ ∀ i : Fin 5, R (P (σ i)) = squarePyramid (qStar (s / 2)) i := by
  have hk : 20 ≤ s / 2 := by linarith
  have hk0 : 0 < s / 2 := by linarith
  have hq := qStar_mem_Ioo hk0
  rw [FkSphere_squarePyramid_eq_Mk hq.1 hq.2]
  exact (halfline_40_master hk hS hD).2

/-! ## Section 7: Direct Unscaled Energy & Full `O(3)` Semantic Bridge -/

/-- Exact unscaled five-point Riesz `s`-energy `E_s(P) = ∑_{0 ≤ i < j < 5} ‖P i - P j‖₂⁻ˢ`. -/
noncomputable def rieszEnergy (s : ℝ) (P : Fin 5 → Vec3) : ℝ :=
  (Real.sqrt (distSq3 (P 0) (P 1))) ^ (-s) + (Real.sqrt (distSq3 (P 0) (P 2))) ^ (-s) +
  (Real.sqrt (distSq3 (P 0) (P 3))) ^ (-s) + (Real.sqrt (distSq3 (P 0) (P 4))) ^ (-s) +
  (Real.sqrt (distSq3 (P 1) (P 2))) ^ (-s) + (Real.sqrt (distSq3 (P 1) (P 3))) ^ (-s) +
  (Real.sqrt (distSq3 (P 1) (P 4))) ^ (-s) + (Real.sqrt (distSq3 (P 2) (P 3))) ^ (-s) +
  (Real.sqrt (distSq3 (P 2) (P 4))) ^ (-s) + (Real.sqrt (distSq3 (P 3) (P 4))) ^ (-s)

private lemma riesz_term_scale {s : ℝ} {a b : Vec3} (hne : a ≠ b) :
    (2 / distSq3 a b) ^ (s / 2) = (2 : ℝ) ^ (s / 2) * (Real.sqrt (distSq3 a b)) ^ (-s) := by
  have hd : 0 < distSq3 a b := by
    rw [distSq3_eq_normSq3_sub]
    have hne0 : normSq3 (sub3 a b) ≠ 0 := by
      intro h0; apply hne
      exact sub3_eq_zero_iff.mp (normSq3_eq_zero_iff.mp h0)
    exact lt_of_le_of_ne (normSq3_nonneg _) (Ne.symm hne0)
  rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hd), div_eq_mul_inv]
  congr 1
  rw [← Real.rpow_neg (le_of_lt hd), Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hd)]
  congr 1; ring

/-- Exact positive scaling relation `FkSphere (s / 2) P = 2^(s / 2) * rieszEnergy s P`
    for all pairwise distinct configurations `P` in `ℝ³`. -/
theorem FkSphere_eq_two_rpow_mul_rieszEnergy {s : ℝ} {P : Fin 5 → Vec3}
    (hD : Pairwise (fun i j => P i ≠ P j)) :
    FkSphere (s / 2) P = (2 : ℝ) ^ (s / 2) * rieszEnergy s P := by
  unfold FkSphere rieszEnergy
  rw [riesz_term_scale (hD (by decide : (0 : Fin 5) ≠ 1)),
      riesz_term_scale (hD (by decide : (0 : Fin 5) ≠ 2)),
      riesz_term_scale (hD (by decide : (0 : Fin 5) ≠ 3)),
      riesz_term_scale (hD (by decide : (0 : Fin 5) ≠ 4)),
      riesz_term_scale (hD (by decide : (1 : Fin 5) ≠ 2)),
      riesz_term_scale (hD (by decide : (1 : Fin 5) ≠ 3)),
      riesz_term_scale (hD (by decide : (1 : Fin 5) ≠ 4)),
      riesz_term_scale (hD (by decide : (2 : Fin 5) ≠ 3)),
      riesz_term_scale (hD (by decide : (2 : Fin 5) ≠ 4)),
      riesz_term_scale (hD (by decide : (3 : Fin 5) ≠ 4))]
  ring

/-- `IsOrtho3 R` preserves vector addition (hence `R` is additive). -/
theorem isOrtho3_add {R : Vec3 → Vec3} (hR : IsOrtho3 R) (a b : Vec3) :
    R (add3 a b) = add3 (R a) (R b) := by
  apply sub3_eq_zero_iff.mp
  apply normSq3_eq_zero_iff.mp
  rw [normSq3_sub]
  have h1 := hR (add3 a b) (add3 a b)
  have h2 := hR (add3 a b) a
  have h3 := hR (add3 a b) b
  have h4 := hR a a; have h5 := hR a b; have h6 := hR b b
  unfold normSq3 at *
  rw [dot3_add_right, dot3_add_left, dot3_add_right, dot3_add_right,
      dot3_comm (R b) (R a), h1, h2, h3, h4, h5, h6]
  rw [dot3_add_left, dot3_add_right, dot3_add_right, dot3_add_left, dot3_add_left, dot3_comm b a]
  ring

/-- `IsOrtho3 R` preserves scalar multiplication (hence `R` is `ℝ`-linear). -/
theorem isOrtho3_smul {R : Vec3 → Vec3} (hR : IsOrtho3 R) (c : ℝ) (a : Vec3) :
    R (smul3 c a) = smul3 c (R a) := by
  apply sub3_eq_zero_iff.mp
  apply normSq3_eq_zero_iff.mp
  rw [normSq3_sub]
  have h1 := hR (smul3 c a) (smul3 c a)
  have h2 := hR (smul3 c a) a
  have h3 := hR a a
  unfold normSq3 at *
  rw [dot3_smul_right, dot3_smul_left, dot3_smul_right, h1, h2, h3]
  rw [dot3_smul_left, dot3_smul_right, dot3_smul_left]
  ring

/-- Every `IsOrtho3` map has an explicit orthogonal two-sided inverse, proving `IsOrtho3 R`
    is literally equivalent to membership in the orthogonal group `O(3)`. -/
theorem isOrtho3_has_inverse {R : Vec3 → Vec3} (hR : IsOrtho3 R) :
    ∃ Rinv : Vec3 → Vec3, IsOrtho3 Rinv ∧ (∀ v, Rinv (R v) = v) ∧ (∀ v, R (Rinv v) = v) := by
  let e1 : Vec3 := (1, 0, 0)
  let e2 : Vec3 := (0, 1, 0)
  let e3 : Vec3 := (0, 0, 1)
  have he1 : normSq3 (R e1) = 1 := by unfold normSq3; rw [hR]; unfold dot3 e1; ring
  have he2 : normSq3 (R e2) = 1 := by unfold normSq3; rw [hR]; unfold dot3 e2; ring
  have he3 : normSq3 (R e3) = 1 := by unfold normSq3; rw [hR]; unfold dot3 e3; ring
  have h12 : dot3 (R e1) (R e2) = 0 := by rw [hR]; unfold dot3 e1 e2; ring
  have h13 : dot3 (R e1) (R e3) = 0 := by rw [hR]; unfold dot3 e1 e3; ring
  have h23 : dot3 (R e2) (R e3) = 0 := by rw [hR]; unfold dot3 e2 e3; ring
  let Rinv (v : Vec3) : Vec3 := (dot3 v (R e1), dot3 v (R e2), dot3 v (R e3))
  have hRinv_ortho : IsOrtho3 Rinv := ortho_of_frame he1 he2 he3 h12 h13 h23
  have hleft : ∀ v : Vec3, Rinv (R v) = v := by
    intro v; rcases v with ⟨x, y, z⟩
    dsimp only [Rinv]
    rw [hR, hR, hR]
    unfold dot3 e1 e2 e3
    exact vec3_eq_of_coords (by ring) (by ring) (by ring)
  have hright : ∀ v : Vec3, R (Rinv v) = v := by
    intro v
    have hexp := ortho_expand he1 he2 he3 h12 h13 h23 v
    have hdec : Rinv v = add3 (add3 (smul3 (dot3 v (R e1)) e1) (smul3 (dot3 v (R e2)) e2))
        (smul3 (dot3 v (R e3)) e3) := by
      unfold Rinv add3 smul3 e1 e2 e3
      exact vec3_eq_of_coords (by ring) (by ring) (by ring)
    rw [hdec, isOrtho3_add hR, isOrtho3_add hR, isOrtho3_smul hR, isOrtho3_smul hR, isOrtho3_smul hR]
    exact hexp.symm
  exact ⟨Rinv, hRinv_ortho, hleft, hright⟩

theorem isOrtho3_bijective {R : Vec3 → Vec3} (hR : IsOrtho3 R) : Function.Bijective R := by
  rcases isOrtho3_has_inverse hR with ⟨Rinv, _, hleft, hright⟩
  exact ⟨Function.LeftInverse.injective hleft, Function.RightInverse.surjective hright⟩

/-- **Unscaled Global Optimality for ALL Real `s ∈ [40, ∞)`:**
    `E_s(FP(q*(s/2))) ≤ E_s(P)` for every configuration `P` of five distinct points on `S²`. -/
theorem riesz_S2_halfline_40_to_infty_unscaled_optimal {s : ℝ} (hs : 40 ≤ s) {P : Fin 5 → Vec3}
    (hS : ∀ i, OnSphere (P i)) (hD : Pairwise (fun i j => P i ≠ P j)) :
    rieszEnergy s (squarePyramid (qStar (s / 2))) ≤ rieszEnergy s P := by
  have hk0 : 0 < s / 2 := by linarith
  have hq := qStar_mem_Ioo hk0
  have hDsp := squarePyramid_pairwise_ne hq.1 hq.2
  have hopt := riesz_S2_halfline_40_to_infty_optimal hs hS hD
  rw [FkSphere_eq_two_rpow_mul_rieszEnergy hDsp, FkSphere_eq_two_rpow_mul_rieszEnergy hD] at hopt
  exact le_of_mul_le_mul_left hopt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)

/-- **Unscaled Exact `O(3) × S₅` Uniqueness for ALL Real `s ∈ [40, ∞)`:**
    `E_s(P) = E_s(FP(q*(s/2)))` if and only if `P` is congruent to `FP(q*(s/2))` modulo `O(3) × S₅`. -/
theorem riesz_S2_halfline_40_to_infty_unscaled_unique {s : ℝ} (hs : 40 ≤ s) {P : Fin 5 → Vec3}
    (hS : ∀ i, OnSphere (P i)) (hD : Pairwise (fun i j => P i ≠ P j)) :
    rieszEnergy s P = rieszEnergy s (squarePyramid (qStar (s / 2))) ↔
      ∃ (σ : Equiv.Perm (Fin 5)) (R : Vec3 → Vec3),
        IsOrtho3 R ∧ ∀ i : Fin 5, R (P (σ i)) = squarePyramid (qStar (s / 2)) i := by
  have hk0 : 0 < s / 2 := by linarith
  have hq := qStar_mem_Ioo hk0
  have hDsp := squarePyramid_pairwise_ne hq.1 hq.2
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (s / 2) := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
  rw [← riesz_S2_halfline_40_to_infty_unique hs hS hD,
      FkSphere_eq_two_rpow_mul_rieszEnergy hD, FkSphere_eq_two_rpow_mul_rieszEnergy hDsp]
  exact ⟨fun h => congrArg ((2 : ℝ) ^ (s / 2) * ·) h, fun h => mul_left_cancel₀ (ne_of_gt h2pos) h⟩

end RieszContinuousS.HalfLine40
