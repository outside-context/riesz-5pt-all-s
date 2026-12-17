import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import RieszContinuousS.RigorousExpLog

/-!
# RieszContinuousS.ContinuousEnergy

**Formally Verified Continuous-Exponent ($s = 2k > 0$) 5-Point Riesz Energy on `S²`, Exact
`q*(k)` Curve & Universal Stationarity `gradFk_7_fpCP_zero`, Exact `Real.rpow` Directional
Derivatives, Certified `fRpowSharp` Interval Hessian, and Congruence-Gershgorin Inner-Basin
Tube Tile Uniqueness Theorem (`riesz_continuous_s_tube_tile_unique`)**
(`0 sorry`, `0 native_decide`, strictly `[propext, Classical.choice, Quot.sound]`).
-/

namespace RieszContinuousS.ContinuousEnergy

open scoped BigOperators
open RieszContinuousS.RigorousExpLog

/-! ## Section 1: Sphere `S²`, Stereographic Map, and Continuous-`k` Energy `FkSphere` / `FkStereo7` -/

abbrev Vec3 := ℝ × ℝ × ℝ
def dot3 (a b : Vec3) : ℝ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2
def normSq3 (a : Vec3) : ℝ := dot3 a a
def distSq3 (a b : Vec3) : ℝ :=
  (a.1 - b.1) ^ 2 + (a.2.1 - b.2.1) ^ 2 + (a.2.2 - b.2.2) ^ 2
def OnSphere (p : Vec3) : Prop := normSq3 p = 1
def northPole : Vec3 := (0, 0, 1)

noncomputable def stereoToSphere (x y : ℝ) : Vec3 :=
  let q := 1 + x ^ 2 + y ^ 2
  (2 * x / q, 2 * y / q, (q - 2) / q)

lemma stereo_q_pos (x y : ℝ) : 0 < 1 + x ^ 2 + y ^ 2 := by positivity

theorem stereoToSphere_onSphere (x y : ℝ) : OnSphere (stereoToSphere x y) := by
  have hq : 1 + x ^ 2 + y ^ 2 ≠ 0 := ne_of_gt (stereo_q_pos x y)
  unfold OnSphere normSq3 dot3 stereoToSphere; dsimp only; field_simp [hq]; ring

theorem stereo_dist_north (x y : ℝ) :
    distSq3 northPole (stereoToSphere x y) = 4 / (1 + x ^ 2 + y ^ 2) := by
  have hq : 1 + x ^ 2 + y ^ 2 ≠ 0 := ne_of_gt (stereo_q_pos x y)
  unfold distSq3 northPole stereoToSphere; dsimp only; field_simp [hq]; ring

theorem stereo_dist_pair (x1 y1 x2 y2 : ℝ) :
    distSq3 (stereoToSphere x1 y1) (stereoToSphere x2 y2) =
      4 * ((x1 - x2) ^ 2 + (y1 - y2) ^ 2) /
        ((1 + x1 ^ 2 + y1 ^ 2) * (1 + x2 ^ 2 + y2 ^ 2)) := by
  have hq1 : 1 + x1 ^ 2 + y1 ^ 2 ≠ 0 := ne_of_gt (stereo_q_pos x1 y1)
  have hq2 : 1 + x2 ^ 2 + y2 ^ 2 ≠ 0 := ne_of_gt (stereo_q_pos x2 y2)
  unfold distSq3 stereoToSphere; dsimp only; field_simp [hq1, hq2]; ring

/-- Normalized continuous-`s` (`s = 2k`) 5-point Riesz energy `2^k · E_{2k}(P)` on `(S²)⁵`. -/
noncomputable def FkSphere (k : ℝ) (P : Fin 5 → Vec3) : ℝ :=
  (2 / distSq3 (P 0) (P 1)) ^ k + (2 / distSq3 (P 0) (P 2)) ^ k +
  (2 / distSq3 (P 0) (P 3)) ^ k + (2 / distSq3 (P 0) (P 4)) ^ k +
  (2 / distSq3 (P 1) (P 2)) ^ k + (2 / distSq3 (P 1) (P 3)) ^ k +
  (2 / distSq3 (P 1) (P 4)) ^ k + (2 / distSq3 (P 2) (P 3)) ^ k +
  (2 / distSq3 (P 2) (P 4)) ^ k + (2 / distSq3 (P 3) (P 4)) ^ k

def px7 (v : Fin 7 → ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => v 0
  | ⟨1, _⟩ => v 1
  | ⟨2, _⟩ => v 3
  | ⟨3, _⟩ => v 5

def py7 (v : Fin 7 → ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => v 2
  | ⟨2, _⟩ => v 4
  | ⟨3, _⟩ => v 6

noncomputable def lift7ToSphere (v : Fin 7 → ℝ) : Fin 5 → Vec3
  | ⟨0, _⟩ => stereoToSphere (px7 v 0) (py7 v 0)
  | ⟨1, _⟩ => stereoToSphere (px7 v 1) (py7 v 1)
  | ⟨2, _⟩ => stereoToSphere (px7 v 2) (py7 v 2)
  | ⟨3, _⟩ => stereoToSphere (px7 v 3) (py7 v 3)
  | ⟨4, _⟩ => northPole

def qPt (x y : ℝ) : ℝ := 1 + x ^ 2 + y ^ 2
def d2Pt (x1 y1 x2 y2 : ℝ) : ℝ := (x1 - x2) ^ 2 + (y1 - y2) ^ 2

def NonColliding7 (v : Fin 7 → ℝ) : Prop :=
  0 < d2Pt (px7 v 0) (py7 v 0) (px7 v 1) (py7 v 1) ∧
  0 < d2Pt (px7 v 0) (py7 v 0) (px7 v 2) (py7 v 2) ∧
  0 < d2Pt (px7 v 0) (py7 v 0) (px7 v 3) (py7 v 3) ∧
  0 < d2Pt (px7 v 1) (py7 v 1) (px7 v 2) (py7 v 2) ∧
  0 < d2Pt (px7 v 1) (py7 v 1) (px7 v 3) (py7 v 3) ∧
  0 < d2Pt (px7 v 2) (py7 v 2) (px7 v 3) (py7 v 3)

noncomputable def rPair (x1 y1 x2 y2 : ℝ) : ℝ :=
  qPt x1 y1 * qPt x2 y2 / (2 * d2Pt x1 y1 x2 y2)

/-- Continuous-`k` (`s = 2k`) 7D stereographic normalized 5-point Riesz energy. -/
noncomputable def FkStereo7 (k : ℝ) (v : Fin 7 → ℝ) : ℝ :=
  (qPt (px7 v 0) (py7 v 0) / 2) ^ k +
  (qPt (px7 v 1) (py7 v 1) / 2) ^ k +
  (qPt (px7 v 2) (py7 v 2) / 2) ^ k +
  (qPt (px7 v 3) (py7 v 3) / 2) ^ k +
  (rPair (px7 v 0) (py7 v 0) (px7 v 1) (py7 v 1)) ^ k +
  (rPair (px7 v 0) (py7 v 0) (px7 v 2) (py7 v 2)) ^ k +
  (rPair (px7 v 0) (py7 v 0) (px7 v 3) (py7 v 3)) ^ k +
  (rPair (px7 v 1) (py7 v 1) (px7 v 2) (py7 v 2)) ^ k +
  (rPair (px7 v 1) (py7 v 1) (px7 v 3) (py7 v 3)) ^ k +
  (rPair (px7 v 2) (py7 v 2) (px7 v 3) (py7 v 3)) ^ k

theorem FkSphere_eq_FkStereo7 (k : ℝ) (v : Fin 7 → ℝ) (hnc : NonColliding7 v) :
    FkSphere k (lift7ToSphere v) = FkStereo7 k v := by
  have hdn : ∀ x y : ℝ, 2 / distSq3 (stereoToSphere x y) northPole = qPt x y / 2 := by
    intro x y
    have hsym : distSq3 (stereoToSphere x y) northPole = distSq3 northPole (stereoToSphere x y) := by
      unfold distSq3; ring
    rw [hsym, stereo_dist_north]; unfold qPt
    have hq : 1 + x ^ 2 + y ^ 2 ≠ 0 := ne_of_gt (stereo_q_pos x y)
    field_simp [hq]; ring
  have hdp : ∀ x1 y1 x2 y2 : ℝ, 0 < d2Pt x1 y1 x2 y2 →
      2 / distSq3 (stereoToSphere x1 y1) (stereoToSphere x2 y2) = rPair x1 y1 x2 y2 := by
    intro x1 y1 x2 y2 hd
    rw [stereo_dist_pair]; unfold d2Pt at hd; unfold rPair qPt d2Pt
    have hq1 : 1 + x1 ^ 2 + y1 ^ 2 ≠ 0 := ne_of_gt (stereo_q_pos x1 y1)
    have hq2 : 1 + x2 ^ 2 + y2 ^ 2 ≠ 0 := ne_of_gt (stereo_q_pos x2 y2)
    have hdne : (x1 - x2) ^ 2 + (y1 - y2) ^ 2 ≠ 0 := ne_of_gt hd
    field_simp [hq1, hq2, hdne]; ring
  unfold FkSphere FkStereo7 lift7ToSphere
  dsimp only
  rw [hdn, hdn, hdn, hdn,
      hdp _ _ _ _ hnc.1, hdp _ _ _ _ hnc.2.1, hdp _ _ _ _ hnc.2.2.1,
      hdp _ _ _ _ hnc.2.2.2.1, hdp _ _ _ _ hnc.2.2.2.2.1, hdp _ _ _ _ hnc.2.2.2.2.2]
  ring

/-! ## Section 2: Continuous-`k` Square Pyramid Curve `q*(k)` & Monotone Bracket Theorem -/

/-- Exact stationarity equation `(1 - q)^(k + 1) - (2 + 2^(-k)) * q = 0` for `FP(q)` at `s = 2k`. -/
noncomputable def fpEq (k q : ℝ) : ℝ :=
  (1 - q) ^ (k + 1) - (2 + (2 : ℝ) ^ (-k)) * q

lemma fpEq_strictAntiOn {k : ℝ} (hk : 0 < k) : StrictAntiOn (fpEq k) (Set.Icc 0 1) := by
  intro q1 hq1 q2 hq2 hlt
  unfold fpEq
  have h1m2 : 0 ≤ 1 - q2 := by linarith [hq2.2]
  have h1m_lt : 1 - q2 < 1 - q1 := by linarith
  have hk1 : 0 < k + 1 := by linarith
  have hpow : (1 - q2) ^ (k + 1) < (1 - q1) ^ (k + 1) :=
    Real.rpow_lt_rpow h1m2 h1m_lt hk1
  have hc : 0 < 2 + (2 : ℝ) ^ (-k) := by positivity
  have hlin : (2 + (2 : ℝ) ^ (-k)) * q1 < (2 + (2 : ℝ) ^ (-k)) * q2 :=
    mul_lt_mul_of_pos_left hlt hc
  linarith

theorem exists_unique_qStar {k : ℝ} (hk : 0 < k) :
    ∃! q : ℝ, q ∈ Set.Ioo (0 : ℝ) 1 ∧ fpEq k q = 0 := by
  have hcont : ContinuousOn (fpEq k) (Set.Icc 0 1) := by
    unfold fpEq
    refine ContinuousOn.sub ?_ (continuousOn_const.mul continuousOn_id)
    exact ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
      (fun _ _ => Or.inr (by linarith))
  have h0 : fpEq k 0 = 1 := by unfold fpEq; simp
  have h1 : fpEq k 1 = -(2 + (2 : ℝ) ^ (-k)) := by
    unfold fpEq
    have hk1 : k + 1 ≠ 0 := by linarith
    simp [Real.zero_rpow hk1]
  have hmem : (0 : ℝ) ∈ Set.Icc (fpEq k 1) (fpEq k 0) := by
    rw [h0, h1]; exact ⟨by linarith [show (0 : ℝ) < (2 : ℝ) ^ (-k) by positivity], by norm_num⟩
  rcases intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont hmem with ⟨q, hqIcc, hq0⟩
  have hqIoo : q ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hqIcc.1 ?_, lt_of_le_of_ne hqIcc.2 ?_⟩
    · intro h; subst h; rw [h0] at hq0; norm_num at hq0
    · intro h; subst h; rw [h1] at hq0; linarith [show (0 : ℝ) < (2 : ℝ) ^ (-k) by positivity]
  refine ⟨q, ⟨hqIoo, hq0⟩, ?_⟩
  intro q' ⟨hq'Ioo, hq'0⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := fpEq_strictAntiOn hk (Set.Ioo_subset_Icc_self hq'Ioo) (Set.Ioo_subset_Icc_self hqIoo) hlt
    linarith
  · have := fpEq_strictAntiOn hk (Set.Ioo_subset_Icc_self hqIoo) (Set.Ioo_subset_Icc_self hq'Ioo) hgt
    linarith

/-- Exact continuous-`k` Square Pyramid latitude `q*(k) ∈ (0, 1)` for `k > 0`. -/
noncomputable def qStar (k : ℝ) : ℝ :=
  if hk : 0 < k then (exists_unique_qStar hk).choose else 1 / 8

lemma qStar_mem_Ioo {k : ℝ} (hk : 0 < k) : qStar k ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold qStar; rw [dif_pos hk]; exact (exists_unique_qStar hk).choose_spec.1.1

lemma qStar_eq {k : ℝ} (hk : 0 < k) :
    (1 - qStar k) ^ (k + 1) = (2 + (2 : ℝ) ^ (-k)) * qStar k := by
  have h : fpEq k (qStar k) = 0 := by
    unfold qStar; rw [dif_pos hk]; exact (exists_unique_qStar hk).choose_spec.1.2
  unfold fpEq at h; linarith

/-- Monotone bracket theorem: if `g_{k_hi}(q_lo) > 0` and `g_{k_lo}(q_hi) < 0`,
    then `q*(k) ∈ [q_lo, q_hi]` for EVERY real `k ∈ [k_lo, k_hi]`. -/
theorem qStar_mem_Icc_of_brackets {k_lo k_hi k q_lo q_hi : ℝ}
    (hklo_pos : 0 < k_lo) (hk1 : k_lo ≤ k) (hk2 : k ≤ k_hi)
    (hqlo0 : 0 < q_lo) (hqhi1 : q_hi < 1) (hqle : q_lo ≤ q_hi)
    (hlb : (2 + (1 / 2 : ℝ) ^ k_lo) * q_lo < (1 - q_lo) ^ (k_hi + 1))
    (hub : (1 - q_hi) ^ (k_lo + 1) < (2 + (1 / 2 : ℝ) ^ k_hi) * q_hi) :
    q_lo ≤ qStar k ∧ qStar k ≤ q_hi := by
  have hk_pos : 0 < k := lt_of_lt_of_le hklo_pos hk1
  have hqIoo := qStar_mem_Ioo hk_pos
  have hq0 := qStar_eq hk_pos
  have h2inv : ∀ t : ℝ, (1 / 2 : ℝ) ^ t = (2 : ℝ) ^ (-t) := by
    intro t; rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
  have hpos_lo : 0 < fpEq k q_lo := by
    unfold fpEq
    have h1 : (1 - q_lo) ^ (k_hi + 1) ≤ (1 - q_lo) ^ (k + 1) :=
      Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) (by linarith)
    have h2 : (2 : ℝ) ^ (-k) ≤ (2 : ℝ) ^ (-k_lo) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [h2inv] at hlb
    nlinarith
  have hneg_hi : fpEq k q_hi < 0 := by
    unfold fpEq
    have h1 : (1 - q_hi) ^ (k + 1) ≤ (1 - q_hi) ^ (k_lo + 1) :=
      Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) (by linarith)
    have h2 : (2 : ℝ) ^ (-k_hi) ≤ (2 : ℝ) ^ (-k) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [h2inv] at hub
    nlinarith
  have hfp_zero : fpEq k (qStar k) = 0 := by unfold fpEq; linarith
  constructor
  · by_contra hc; push Not at hc
    have := fpEq_strictAntiOn hk_pos (Set.Ioo_subset_Icc_self hqIoo)
      ⟨le_of_lt hqlo0, by linarith⟩ hc
    linarith
  · by_contra hc; push Not at hc
    have := fpEq_strictAntiOn hk_pos ⟨by linarith, le_of_lt hqhi1⟩
      (Set.Ioo_subset_Icc_self hqIoo) hc
    linarith

/-! ## Section 3: Exact Closest-Pair Coordinates `fpCP q` & Universal Stationarity for ALL `k > 0` -/

/-- Exact Square Pyramid `FP(q)` in 7D closest-pair stereographic coordinates. -/
noncomputable def fpCP (q : ℝ) : Fin 7 → ℝ
  | ⟨0, _⟩ => Real.sqrt (1 + q ^ 2) / Real.sqrt (1 - q ^ 2)
  | ⟨1, _⟩ => -Real.sqrt (1 - q ^ 2) / Real.sqrt (1 + q ^ 2)
  | ⟨2, _⟩ => -2 * q / (Real.sqrt (1 - q ^ 2) * Real.sqrt (1 + q ^ 2))
  | ⟨3, _⟩ => q ^ 2 / (Real.sqrt (1 - q ^ 2) * Real.sqrt (1 + q ^ 2))
  | ⟨4, _⟩ => -q / (Real.sqrt (1 - q ^ 2) * Real.sqrt (1 + q ^ 2))
  | ⟨5, _⟩ => -q * Real.sqrt (1 - q ^ 2) / (Real.sqrt (1 + q ^ 2) * (1 + q))
  | ⟨6, _⟩ => Real.sqrt (1 - q ^ 2) / (Real.sqrt (1 + q ^ 2) * (1 + q))

/-! ## Section 4: Exact Analytic 7D Gradient `gradFk_7` & Hessian `hessFk_7` for ALL `k > 0` -/

def ixIdx : Fin 4 → Fin 7
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 5

def iyIdx : Fin 4 → Option (Fin 7)
  | ⟨0, _⟩ => none | ⟨1, _⟩ => some 2 | ⟨2, _⟩ => some 4 | ⟨3, _⟩ => some 6

noncomputable def lqGx (x y : ℝ) : ℝ := 2 * x / qPt x y
noncomputable def lqGy (x y : ℝ) : ℝ := 2 * y / qPt x y
noncomputable def lqHxx (x y : ℝ) : ℝ := 2 * (1 - x ^ 2 + y ^ 2) / (qPt x y) ^ 2
noncomputable def lqHyy (x y : ℝ) : ℝ := 2 * (1 + x ^ 2 - y ^ 2) / (qPt x y) ^ 2
noncomputable def lqHxy (x y : ℝ) : ℝ := -4 * x * y / (qPt x y) ^ 2

noncomputable def singleGrad7 (k : ℝ) (v : Fin 7 → ℝ) (i : Fin 4) (m : Fin 7) : ℝ :=
  let x := px7 v i; let y := py7 v i; let q := qPt x y
  let c1 := 2 * k * (q / 2) ^ k / q
  (if m = ixIdx i then c1 * x else 0) + (if some m = iyIdx i then c1 * y else 0)

noncomputable def pDpsi (x1 y1 x2 y2 : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => lqGx x1 y1 - 2 * (x1 - x2) / d2Pt x1 y1 x2 y2
  | ⟨1, _⟩ => lqGy x1 y1 - 2 * (y1 - y2) / d2Pt x1 y1 x2 y2
  | ⟨2, _⟩ => lqGx x2 y2 + 2 * (x1 - x2) / d2Pt x1 y1 x2 y2
  | ⟨3, _⟩ => lqGy x2 y2 + 2 * (y1 - y2) / d2Pt x1 y1 x2 y2

noncomputable def pairGrad7 (k : ℝ) (v : Fin 7 → ℝ) (i j : Fin 4) (m : Fin 7) : ℝ :=
  let x1 := px7 v i; let y1 := py7 v i; let x2 := px7 v j; let y2 := py7 v j
  let kT := k * (rPair x1 y1 x2 y2) ^ k
  let dp := pDpsi x1 y1 x2 y2
  (if m = ixIdx i then kT * dp 0 else 0) +
  (if some m = iyIdx i then kT * dp 1 else 0) +
  (if m = ixIdx j then kT * dp 2 else 0) +
  (if some m = iyIdx j then kT * dp 3 else 0)

/-- Exact analytic 7D gradient of `FkStereo7 k` for any real `k`. -/
noncomputable def gradFk_7 (k : ℝ) (v : Fin 7 → ℝ) (m : Fin 7) : ℝ :=
  singleGrad7 k v 0 m + singleGrad7 k v 1 m + singleGrad7 k v 2 m + singleGrad7 k v 3 m +
  pairGrad7 k v 0 1 m + pairGrad7 k v 0 2 m + pairGrad7 k v 0 3 m +
  pairGrad7 k v 1 2 m + pairGrad7 k v 1 3 m + pairGrad7 k v 2 3 m

noncomputable def singleHess7 (k : ℝ) (v : Fin 7 → ℝ) (i : Fin 4) (m n : Fin 7) : ℝ :=
  let x := px7 v i; let y := py7 v i; let q := qPt x y
  let T := (q / 2) ^ k
  let c1 := 2 * k * T / q
  let c2 := 4 * k * (k - 1) * T / q ^ 2
  (if m = ixIdx i ∧ n = ixIdx i then c1 + c2 * x ^ 2 else 0) +
  (if some m = iyIdx i ∧ some n = iyIdx i then c1 + c2 * y ^ 2 else 0) +
  (if m = ixIdx i ∧ some n = iyIdx i then c2 * x * y else 0) +
  (if some m = iyIdx i ∧ n = ixIdx i then c2 * x * y else 0)

noncomputable def pHp (x1 y1 x2 y2 : ℝ) : Fin 4 → Fin 4 → ℝ :=
  let dx := x1 - x2; let dy := y1 - y2; let d2 := d2Pt x1 y1 x2 y2
  let hxxD := 2 * (dx ^ 2 - dy ^ 2) / d2 ^ 2
  let hyyD := -hxxD
  let hxyD := 4 * dx * dy / d2 ^ 2
  fun a b => match a, b with
  | 0, 0 => lqHxx x1 y1 + hxxD | 1, 1 => lqHyy x1 y1 + hyyD
  | 0, 1 => lqHxy x1 y1 + hxyD | 1, 0 => lqHxy x1 y1 + hxyD
  | 2, 2 => lqHxx x2 y2 + hxxD | 3, 3 => lqHyy x2 y2 + hyyD
  | 2, 3 => lqHxy x2 y2 + hxyD | 3, 2 => lqHxy x2 y2 + hxyD
  | 0, 2 => -hxxD | 2, 0 => -hxxD
  | 1, 3 => -hyyD | 3, 1 => -hyyD
  | 0, 3 => -hxyD | 3, 0 => -hxyD
  | 1, 2 => -hxyD | 2, 1 => -hxyD

def pairVarMatch (i j : Fin 4) (m : Fin 7) : Fin 4 → Bool
  | 0 => decide (m = ixIdx i)
  | 1 => decide (some m = iyIdx i)
  | 2 => decide (m = ixIdx j)
  | 3 => decide (some m = iyIdx j)

noncomputable def pairHess7 (k : ℝ) (v : Fin 7 → ℝ) (i j : Fin 4) (m n : Fin 7) : ℝ :=
  let x1 := px7 v i; let y1 := py7 v i; let x2 := px7 v j; let y2 := py7 v j
  let kT := k * (rPair x1 y1 x2 y2) ^ k
  let dp := pDpsi x1 y1 x2 y2
  let hp := pHp x1 y1 x2 y2
  ∑ a : Fin 4, ∑ b : Fin 4,
    if pairVarMatch i j m a && pairVarMatch i j n b then
      kT * (k * dp a * dp b + hp a b)
    else 0

/-- Exact analytic 7×7 Hessian of `FkStereo7 k` for any real `k`. -/
noncomputable def hessFk_7 (k : ℝ) (v : Fin 7 → ℝ) (m n : Fin 7) : ℝ :=
  singleHess7 k v 0 m n + singleHess7 k v 1 m n + singleHess7 k v 2 m n + singleHess7 k v 3 m n +
  pairHess7 k v 0 1 m n + pairHess7 k v 0 2 m n + pairHess7 k v 0 3 m n +
  pairHess7 k v 1 2 m n + pairHess7 k v 1 3 m n + pairHess7 k v 2 3 m n

lemma hessFk_7_symm (k : ℝ) (v : Fin 7 → ℝ) (m n : Fin 7) :
    hessFk_7 k v m n = hessFk_7 k v n m := by
  have hsingle : ∀ i, singleHess7 k v i m n = singleHess7 k v i n m := by
    intro i; unfold singleHess7; dsimp only
    by_cases h1 : m = ixIdx i <;> by_cases h2 : n = ixIdx i <;>
    by_cases h3 : some m = iyIdx i <;> by_cases h4 : some n = iyIdx i <;>
    simp [h1, h2, h3, h4] <;> ring
  have hpair : ∀ i j, pairHess7 k v i j m n = pairHess7 k v i j n m := by
    intro i j; unfold pairHess7; dsimp only
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    have hhp : pHp (px7 v i) (py7 v i) (px7 v j) (py7 v j) b a =
               pHp (px7 v i) (py7 v i) (px7 v j) (py7 v j) a b := by
      fin_cases a <;> fin_cases b <;> rfl
    rw [Bool.and_comm, hhp]
    split_ifs <;> ring
  unfold hessFk_7
  simp only [hsingle, hpair]

/-! ### Universal Stationarity Theorem: `gradFk_7 k (fpCP (qStar k)) = 0` for ALL real `k > 0`! -/

private lemma forall_fin7 {P : Fin 7 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) :
    ∀ m : Fin 7, P m := by
  intro m; fin_cases m <;> assumption

set_option maxHeartbeats 1200000 in
theorem gradFk_7_fpCP_zero {k : ℝ} (hk : 0 < k) :
    ∀ m : Fin 7, gradFk_7 k (fpCP (qStar k)) m = 0 := by
  set q := qStar k
  have hqIoo := qStar_mem_Ioo hk
  have hq_pos : 0 < q := hqIoo.1
  have h1mq_pos : 0 < 1 - q := by linarith [hqIoo.2]
  have h1pq_pos : 0 < 1 + q := by linarith
  have h1mq2_pos : 0 < 1 - q ^ 2 := by nlinarith [hqIoo.1, hqIoo.2]
  have h1pq2_pos : 0 < 1 + q ^ 2 := by positivity
  set s := Real.sqrt (1 - q ^ 2)
  set t := Real.sqrt (1 + q ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1mq2_pos
  have ht_pos : 0 < t := Real.sqrt_pos.mpr h1pq2_pos
  have hs_sq : s ^ 2 = 1 - q ^ 2 := Real.sq_sqrt (le_of_lt h1mq2_pos)
  have ht_sq : t ^ 2 = 1 + q ^ 2 := Real.sq_sqrt (le_of_lt h1pq2_pos)
  have hs4 : s ^ 4 = (1 - q ^ 2) ^ 2 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs_sq]
  have ht4 : t ^ 4 = (1 + q ^ 2) ^ 2 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht_sq]
  have hs6 : s ^ 6 = (1 - q ^ 2) ^ 3 := by rw [show s ^ 6 = (s ^ 2) ^ 3 by ring, hs_sq]
  have ht6 : t ^ 6 = (1 + q ^ 2) ^ 3 := by rw [show t ^ 6 = (t ^ 2) ^ 3 by ring, ht_sq]
  have hs : s ≠ 0 := ne_of_gt hs_pos
  have ht : t ≠ 0 := ne_of_gt ht_pos
  have h1mq : 1 - q ≠ 0 := ne_of_gt h1mq_pos
  have h1pq : 1 + q ≠ 0 := ne_of_gt h1pq_pos
  have h1mq2 : 1 - q ^ 2 ≠ 0 := ne_of_gt h1mq2_pos
  have h1pq2 : 1 + q ^ 2 ≠ 0 := ne_of_gt h1pq2_pos
  -- Exact algebraic values of q_i and d2_ij at fpCP q:
  have hq0 : qPt (t / s) 0 = 2 / (1 - q ^ 2) := by
    unfold qPt; field_simp [hs, h1mq2]; ring_nf; simp only [hs_sq, ht_sq]; ring
  have hq1 : qPt (-s / t) (-2 * q / (s * t)) = 2 / (1 - q ^ 2) := by
    unfold qPt; field_simp [hs, ht, h1mq2]; ring_nf; simp only [hs4, ht4, hs_sq, ht_sq]; ring
  have hq2 : qPt (q ^ 2 / (s * t)) (-q / (s * t)) = 1 / (1 - q ^ 2) := by
    unfold qPt; field_simp [hs, ht, h1mq2]; ring_nf; simp only [hs4, ht4, hs_sq, ht_sq]; ring
  have hq3 : qPt (-q * s / (t * (1 + q))) (s / (t * (1 + q))) = 2 / (1 + q) := by
    unfold qPt; field_simp [ht, h1pq]; ring_nf; simp only [hs_sq, ht_sq]; ring
  have hd01 : d2Pt (t / s) 0 (-s / t) (-2 * q / (s * t)) = 4 / (1 - q ^ 2) := by
    unfold d2Pt; field_simp [hs, ht, h1mq2]; ring_nf; simp only [hs4, ht4, hs_sq, ht_sq]; ring
  have hd02 : d2Pt (t / s) 0 (q ^ 2 / (s * t)) (-q / (s * t)) = 1 / (1 - q ^ 2) := by
    unfold d2Pt; field_simp [hs, ht, h1mq2]; ring_nf; simp only [hs4, ht4, hs_sq, ht_sq]; ring
  have hd03 : d2Pt (t / s) 0 (-q * s / (t * (1 + q))) (s / (t * (1 + q))) = 2 / (1 - q ^ 2) := by
    unfold d2Pt; field_simp [hs, ht, h1pq, h1mq2]; ring_nf; simp only [hs4, ht4, hs_sq, ht_sq]; ring
  have hd12 : d2Pt (-s / t) (-2 * q / (s * t)) (q ^ 2 / (s * t)) (-q / (s * t)) = 1 / (1 - q ^ 2) := by
    unfold d2Pt; field_simp [hs, ht, h1mq2]; ring_nf; simp only [hs4, ht4, hs_sq, ht_sq]; ring
  have hd13 : d2Pt (-s / t) (-2 * q / (s * t)) (-q * s / (t * (1 + q))) (s / (t * (1 + q))) = 2 / (1 - q ^ 2) := by
    unfold d2Pt; field_simp [hs, ht, h1pq, h1mq2]; ring_nf; simp only [hs4, ht4, hs_sq, ht_sq]; ring
  have hd23 : d2Pt (q ^ 2 / (s * t)) (-q / (s * t)) (-q * s / (t * (1 + q))) (s / (t * (1 + q))) = 1 / (1 - q ^ 2) := by
    unfold d2Pt; field_simp [hs, ht, h1pq, h1mq2]; ring_nf; simp only [hs4, ht4, hs_sq, ht_sq]; ring
  -- Exact rpow relations from qStar_eq: (1 - q)^(k+1) = (2 + 2^(-k)) * q
  set A : ℝ := (1 / (1 - q ^ 2)) ^ k
  set B : ℝ := (1 / (1 + q)) ^ k
  set C : ℝ := (2 : ℝ) ^ (-k)
  have hhalf_rpow : (1 / (2 * (1 - q ^ 2))) ^ k = C * A := by
    have hsplit : 1 / (2 * (1 - q ^ 2)) = (1 / 2) * (1 / (1 - q ^ 2)) := by field_simp [h1mq2]
    rw [hsplit, Real.mul_rpow (by norm_num) (by positivity)]
    have h2 : (1 / 2 : ℝ) ^ k = C := by
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    rw [h2]
  have hB_eq : B = (2 + C) * q * A / (1 - q) := by
    have hqeq : (1 - q) ^ (k + 1) = (2 + C) * q := qStar_eq hk
    have hBA : B = (1 - q) ^ k * A := by
      have hfac : 1 / (1 + q) = (1 - q) * (1 / (1 - q ^ 2)) := by field_simp [h1pq, h1mq2]; ring
      rw [show B = (1 / (1 + q)) ^ k from rfl, hfac,
          Real.mul_rpow (le_of_lt h1mq_pos) (by positivity)]
    have hmul : B * (1 - q) = (2 + C) * q * A := by
      calc B * (1 - q) = (1 - q) ^ k * A * (1 - q) := by rw [hBA]
        _ = ((1 - q) ^ k * (1 - q) ^ (1 : ℝ)) * A := by rw [Real.rpow_one]; ring
        _ = (1 - q) ^ (k + 1) * A := by rw [← Real.rpow_add h1mq_pos]
        _ = (2 + C) * q * A := by rw [hqeq]
    exact eq_div_of_mul_eq h1mq hmul
  -- Simplify all 10 energy bases at fpCP q:
  have hr_n0 : qPt (t / s) 0 / 2 = 1 / (1 - q ^ 2) := by rw [hq0]; field_simp [h1mq2]
  have hr_n1 : qPt (-s / t) (-2 * q / (s * t)) / 2 = 1 / (1 - q ^ 2) := by rw [hq1]; field_simp [h1mq2]
  have hr_n2 : qPt (q ^ 2 / (s * t)) (-q / (s * t)) / 2 = 1 / (2 * (1 - q ^ 2)) := by rw [hq2]; field_simp [h1mq2]
  have hr_n3 : qPt (-q * s / (t * (1 + q))) (s / (t * (1 + q))) / 2 = 1 / (1 + q) := by rw [hq3]; field_simp [h1pq]
  have hr_01 : rPair (t / s) 0 (-s / t) (-2 * q / (s * t)) = 1 / (2 * (1 - q ^ 2)) := by
    unfold rPair; rw [hq0, hq1, hd01]; field_simp [h1mq2]; ring
  have hr_02 : rPair (t / s) 0 (q ^ 2 / (s * t)) (-q / (s * t)) = 1 / (1 - q ^ 2) := by
    unfold rPair; rw [hq0, hq2, hd02]; field_simp [h1mq2]
  have hr_03 : rPair (t / s) 0 (-q * s / (t * (1 + q))) (s / (t * (1 + q))) = 1 / (1 + q) := by
    unfold rPair; rw [hq0, hq3, hd03]; field_simp [h1pq, h1mq2]
  have hr_12 : rPair (-s / t) (-2 * q / (s * t)) (q ^ 2 / (s * t)) (-q / (s * t)) = 1 / (1 - q ^ 2) := by
    unfold rPair; rw [hq1, hq2, hd12]; field_simp [h1mq2]
  have hr_13 : rPair (-s / t) (-2 * q / (s * t)) (-q * s / (t * (1 + q))) (s / (t * (1 + q))) = 1 / (1 + q) := by
    unfold rPair; rw [hq1, hq3, hd13]; field_simp [h1pq, h1mq2]
  have hr_23 : rPair (q ^ 2 / (s * t)) (-q / (s * t)) (-q * s / (t * (1 + q))) (s / (t * (1 + q))) = 1 / (1 + q) := by
    unfold rPair; rw [hq2, hq3, hd23]; field_simp [h1pq, h1mq2]
  have hs_def : Real.sqrt (1 - q ^ 2) = s := rfl
  have ht_def : Real.sqrt (1 + q ^ 2) = t := rfl
  have hA_inv : (1 - q ^ 2)⁻¹ ^ k = A := by simp only [A, one_div]
  have hB_inv : (1 + q)⁻¹ ^ k = B := by simp only [B, one_div]
  have hCA_inv : (2 - q ^ 2 * 2)⁻¹ ^ k = C * A := by
    rw [show 2 - q ^ 2 * 2 = 2 * (1 - q ^ 2) by ring, ← one_div, hhalf_rpow]
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (
    dsimp only [gradFk_7, singleGrad7, pairGrad7, ixIdx, iyIdx]
    simp only [Fin.isValue, Fin.reduceEq, Option.some.injEq, reduceCtorEq,
      ite_true, ite_false, add_zero, zero_add, pDpsi, lqGx, lqGy, px7, py7, fpCP,
      hs_def, ht_def]
    simp only [hr_n0, hr_n1, hr_n2, hr_n3, hr_01, hr_02, hr_03, hr_12, hr_13, hr_23,
        hq0, hq1, hq2, hq3, hd01, hd02, hd03, hd12, hd13, hd23, hhalf_rpow]
    change _ = 0
    simp only [show (1 / (1 - q ^ 2)) ^ k = A from rfl, show (1 / (1 + q)) ^ k = B from rfl,
      hA_inv, hB_inv, hB_eq]
    field_simp [hs, ht, h1mq, h1pq, h1mq2, h1pq2]
    ring_nf
    simp only [hs6, ht6, hs4, ht4, hs_sq, ht_sq, hA_inv, hB_inv, hCA_inv, hB_eq]
    field_simp [h1mq]
    ring)

/-! ## Section 5: Exact Directional Derivatives of `FkStereo7 k` & `gradFk_7 k` for ALL `k > 0` -/

def line7 (v w : Fin 7 → ℝ) (t : ℝ) : Fin 7 → ℝ := fun m => v m + t * w m

private lemma hasDerivAt_lin (a b t : ℝ) :
    HasDerivAt (fun s => a + s * b) b t := by
  have h := (hasDerivAt_const t a).add ((hasDerivAt_id t).mul_const b)
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_rpow_pos {u : ℝ → ℝ} {u' t k : ℝ}
    (hu : HasDerivAt u u' t) (hpos : 0 < u t) :
    HasDerivAt (fun s => (u s) ^ k) (k * (u t) ^ k * (u' / u t)) t := by
  have hd : HasDerivAt (fun s => (u s) ^ k) (k * (u t) ^ (k - 1) * u') t :=
    (Real.hasDerivAt_rpow_const (p := k) (Or.inl (ne_of_gt hpos))).comp t hu
  refine hd.congr_deriv ?_
  have h1 : (u t) ^ (k - 1) = (u t) ^ k / u t := Real.rpow_sub_one (ne_of_gt hpos) k
  rw [h1]; ring

private lemma hasDerivAt_north_term (k : ℝ) (x0 y0 dx dy t : ℝ) :
    let x := x0 + t * dx; let y := y0 + t * dy; let q := qPt x y
    let T := (q / 2) ^ k
    HasDerivAt (fun s => (qPt (x0 + s * dx) (y0 + s * dy) / 2) ^ k)
      (2 * k * T / q * (x * dx + y * dy)) t := by
  intro x y q T
  have hx := hasDerivAt_lin x0 dx t
  have hy := hasDerivAt_lin y0 dy t
  have hq : HasDerivAt (fun s => qPt (x0 + s * dx) (y0 + s * dy) / 2) (x * dx + y * dy) t := by
    have h1 := (((hasDerivAt_const t (1 : ℝ)).add (hx.pow 2)).add (hy.pow 2)).div_const 2
    exact h1.congr_deriv (by dsimp only [x, y]; ring)
  have hqpos : 0 < q / 2 := by unfold q qPt; positivity
  have hd := hasDerivAt_rpow_pos (k := k) hq hqpos
  refine hd.congr_deriv ?_
  have hqne : q ≠ 0 := ne_of_gt (by unfold q qPt; positivity)
  change k * T * ((x * dx + y * dy) / (q / 2)) = 2 * k * T / q * (x * dx + y * dy)
  field_simp [hqne]

private lemma hasDerivAt_north_grad (k : ℝ) (x0 y0 dx dy t : ℝ) :
    let x := x0 + t * dx; let y := y0 + t * dy; let q := qPt x y
    let T := (q / 2) ^ k; let c1 := 2 * k * T / q; let c2 := 4 * k * (k - 1) * T / q ^ 2
    HasDerivAt (fun s =>
      let xs := x0 + s * dx; let ys := y0 + s * dy; let qs := qPt xs ys
      2 * k * (qs / 2) ^ k / qs * (xs * dx + ys * dy))
      (c1 * (dx ^ 2 + dy ^ 2) + c2 * (x * dx + y * dy) ^ 2) t := by
  intro x y q T c1 c2
  have hx := hasDerivAt_lin x0 dx t
  have hy := hasDerivAt_lin y0 dy t
  have hq : HasDerivAt (fun s => qPt (x0 + s * dx) (y0 + s * dy)) (2 * (x * dx + y * dy)) t := by
    have h1 := ((hasDerivAt_const t (1 : ℝ)).add (hx.pow 2)).add (hy.pow 2)
    exact h1.congr_deriv (by dsimp only [x, y]; ring)
  have hqpos : 0 < q := by unfold q qPt; positivity
  have hqne : q ≠ 0 := ne_of_gt hqpos
  have hT : HasDerivAt (fun s => (qPt (x0 + s * dx) (y0 + s * dy) / 2) ^ k)
      (2 * k * T / q * (x * dx + y * dy)) t := hasDerivAt_north_term k x0 y0 dx dy t
  have hlin : HasDerivAt (fun s => (x0 + s * dx) * dx + (y0 + s * dy) * dy) (dx ^ 2 + dy ^ 2) t := by
    exact ((hx.mul_const dx).add (hy.mul_const dy)).congr_deriv (by ring)
  have hnum := ((hT.const_mul (2 * k)).div hq hqne).mul hlin
  refine hnum.congr_deriv ?_
  change (2 * k * (2 * k * T / q * (x * dx + y * dy)) * q - 2 * k * T * (2 * (x * dx + y * dy))) /
      q ^ 2 * (x * dx + y * dy) + 2 * k * T / q * (dx ^ 2 + dy ^ 2) =
    c1 * (dx ^ 2 + dy ^ 2) + c2 * (x * dx + y * dy) ^ 2
  dsimp only [c1, c2]; field_simp [hqne]; ring

private lemma hasDerivAt_pair_term (k : ℝ) (x1 y1 x2 y2 dx1 dy1 dx2 dy2 t : ℝ)
    (hdpos : 0 < d2Pt (x1 + t * dx1) (y1 + t * dy1) (x2 + t * dx2) (y2 + t * dy2)) :
    let X1 := x1 + t * dx1; let Y1 := y1 + t * dy1
    let X2 := x2 + t * dx2; let Y2 := y2 + t * dy2
    let kT := k * (rPair X1 Y1 X2 Y2) ^ k
    let dp := pDpsi X1 Y1 X2 Y2
    HasDerivAt (fun s => (rPair (x1 + s * dx1) (y1 + s * dy1) (x2 + s * dx2) (y2 + s * dy2)) ^ k)
      (kT * (dp 0 * dx1 + dp 1 * dy1 + dp 2 * dx2 + dp 3 * dy2)) t := by
  intro X1 Y1 X2 Y2 kT dp
  have hx1 := hasDerivAt_lin x1 dx1 t
  have hy1 := hasDerivAt_lin y1 dy1 t
  have hx2 := hasDerivAt_lin x2 dx2 t
  have hy2 := hasDerivAt_lin y2 dy2 t
  have hq1 : HasDerivAt (fun s => qPt (x1 + s * dx1) (y1 + s * dy1)) (2 * (X1 * dx1 + Y1 * dy1)) t :=
    (((hasDerivAt_const t (1 : ℝ)).add (hx1.pow 2)).add (hy1.pow 2)).congr_deriv (by dsimp only [X1, Y1]; ring)
  have hq2 : HasDerivAt (fun s => qPt (x2 + s * dx2) (y2 + s * dy2)) (2 * (X2 * dx2 + Y2 * dy2)) t :=
    (((hasDerivAt_const t (1 : ℝ)).add (hx2.pow 2)).add (hy2.pow 2)).congr_deriv (by dsimp only [X2, Y2]; ring)
  have hd2 : HasDerivAt (fun s => d2Pt (x1 + s * dx1) (y1 + s * dy1) (x2 + s * dx2) (y2 + s * dy2))
      (2 * ((X1 - X2) * (dx1 - dx2) + (Y1 - Y2) * (dy1 - dy2))) t :=
    (((hx1.sub hx2).pow 2).add ((hy1.sub hy2).pow 2)).congr_deriv
      (by simp only [Pi.sub_apply, X1, Y1, X2, Y2]; ring)
  have hq1_pos : 0 < qPt X1 Y1 := stereo_q_pos X1 Y1
  have hq2_pos : 0 < qPt X2 Y2 := stereo_q_pos X2 Y2
  have hr_pos : 0 < rPair X1 Y1 X2 Y2 := by unfold rPair; positivity
  have hr_deriv : HasDerivAt (fun s => rPair (x1 + s * dx1) (y1 + s * dy1) (x2 + s * dx2) (y2 + s * dy2))
      (rPair X1 Y1 X2 Y2 * (dp 0 * dx1 + dp 1 * dy1 + dp 2 * dx2 + dp 3 * dy2)) t := by
    have hdiv := (hq1.mul hq2).div (hd2.const_mul 2) (ne_of_gt (by positivity : 0 < 2 * d2Pt X1 Y1 X2 Y2))
    refine hdiv.congr_deriv ?_
    change ((2 * (X1 * dx1 + Y1 * dy1) * qPt X2 Y2 + qPt X1 Y1 * (2 * (X2 * dx2 + Y2 * dy2))) *
        (2 * d2Pt X1 Y1 X2 Y2) -
        qPt X1 Y1 * qPt X2 Y2 * (2 * (2 * ((X1 - X2) * (dx1 - dx2) + (Y1 - Y2) * (dy1 - dy2))))) /
        (2 * d2Pt X1 Y1 X2 Y2) ^ 2 =
      rPair X1 Y1 X2 Y2 * (dp 0 * dx1 + dp 1 * dy1 + dp 2 * dx2 + dp 3 * dy2)
    simp only [rPair, dp, pDpsi, lqGx, lqGy]
    have h1 : qPt X1 Y1 ≠ 0 := ne_of_gt hq1_pos
    have h2 : qPt X2 Y2 ≠ 0 := ne_of_gt hq2_pos
    have h3 : d2Pt X1 Y1 X2 Y2 ≠ 0 := ne_of_gt hdpos
    field_simp [h1, h2, h3]; ring
  have hpow := hasDerivAt_rpow_pos (k := k) hr_deriv hr_pos
  refine hpow.congr_deriv ?_
  change k * (rPair X1 Y1 X2 Y2) ^ k *
      (rPair X1 Y1 X2 Y2 * (dp 0 * dx1 + dp 1 * dy1 + dp 2 * dx2 + dp 3 * dy2) / rPair X1 Y1 X2 Y2) =
    kT * (dp 0 * dx1 + dp 1 * dy1 + dp 2 * dx2 + dp 3 * dy2)
  have hrne : rPair X1 Y1 X2 Y2 ≠ 0 := ne_of_gt hr_pos
  dsimp only [kT]; field_simp [hrne]

private lemma hasDerivAt_pair_grad (k : ℝ) (x1 y1 x2 y2 dx1 dy1 dx2 dy2 t : ℝ)
    (hdpos : 0 < d2Pt (x1 + t * dx1) (y1 + t * dy1) (x2 + t * dx2) (y2 + t * dy2)) :
    let X1 := x1 + t * dx1; let Y1 := y1 + t * dy1
    let X2 := x2 + t * dx2; let Y2 := y2 + t * dy2
    let kT := k * (rPair X1 Y1 X2 Y2) ^ k
    let dp := pDpsi X1 Y1 X2 Y2
    let hp := pHp X1 Y1 X2 Y2
    let w : Fin 4 → ℝ := ![dx1, dy1, dx2, dy2]
    HasDerivAt (fun s =>
      let xs1 := x1 + s * dx1; let ys1 := y1 + s * dy1
      let xs2 := x2 + s * dx2; let ys2 := y2 + s * dy2
      let dps := pDpsi xs1 ys1 xs2 ys2
      k * (rPair xs1 ys1 xs2 ys2) ^ k * (dps 0 * dx1 + dps 1 * dy1 + dps 2 * dx2 + dps 3 * dy2))
      (∑ a : Fin 4, ∑ b : Fin 4, w a * (kT * (k * dp a * dp b + hp a b)) * w b) t := by
  intro X1 Y1 X2 Y2 kT dp hp w
  have hx1 := hasDerivAt_lin x1 dx1 t
  have hy1 := hasDerivAt_lin y1 dy1 t
  have hx2 := hasDerivAt_lin x2 dx2 t
  have hy2 := hasDerivAt_lin y2 dy2 t
  have hq1 : HasDerivAt (fun s => qPt (x1 + s * dx1) (y1 + s * dy1)) (2 * (X1 * dx1 + Y1 * dy1)) t :=
    (((hasDerivAt_const t (1 : ℝ)).add (hx1.pow 2)).add (hy1.pow 2)).congr_deriv (by dsimp only [X1, Y1]; ring)
  have hq2 : HasDerivAt (fun s => qPt (x2 + s * dx2) (y2 + s * dy2)) (2 * (X2 * dx2 + Y2 * dy2)) t :=
    (((hasDerivAt_const t (1 : ℝ)).add (hx2.pow 2)).add (hy2.pow 2)).congr_deriv (by dsimp only [X2, Y2]; ring)
  have hd2 : HasDerivAt (fun s => d2Pt (x1 + s * dx1) (y1 + s * dy1) (x2 + s * dx2) (y2 + s * dy2))
      (2 * ((X1 - X2) * (dx1 - dx2) + (Y1 - Y2) * (dy1 - dy2))) t :=
    (((hx1.sub hx2).pow 2).add ((hy1.sub hy2).pow 2)).congr_deriv
      (by simp only [Pi.sub_apply, X1, Y1, X2, Y2]; ring)
  have hq1_ne : qPt X1 Y1 ≠ 0 := ne_of_gt (stereo_q_pos X1 Y1)
  have hq2_ne : qPt X2 Y2 ≠ 0 := ne_of_gt (stereo_q_pos X2 Y2)
  have hd2_ne : d2Pt X1 Y1 X2 Y2 ≠ 0 := ne_of_gt hdpos
  have hpsi_eq : (fun s =>
      let xs1 := x1 + s * dx1; let ys1 := y1 + s * dy1
      let xs2 := x2 + s * dx2; let ys2 := y2 + s * dy2
      let dps := pDpsi xs1 ys1 xs2 ys2
      dps 0 * dx1 + dps 1 * dy1 + dps 2 * dx2 + dps 3 * dy2) =
    (fun s =>
      let xs1 := x1 + s * dx1; let ys1 := y1 + s * dy1
      let xs2 := x2 + s * dx2; let ys2 := y2 + s * dy2
      2 * (xs1 * dx1 + ys1 * dy1) / qPt xs1 ys1 +
      2 * (xs2 * dx2 + ys2 * dy2) / qPt xs2 ys2 -
      2 * ((xs1 - xs2) * (dx1 - dx2) + (ys1 - ys2) * (dy1 - dy2)) / d2Pt xs1 ys1 xs2 ys2) := by
    funext s; simp only [pDpsi, lqGx, lqGy]; ring
  have h1 : HasDerivAt (fun s => 2 * ((x1 + s * dx1) * dx1 + (y1 + s * dy1) * dy1) /
      qPt (x1 + s * dx1) (y1 + s * dy1))
      ((2 * (dx1 ^ 2 + dy1 ^ 2) * qPt X1 Y1 - 4 * (X1 * dx1 + Y1 * dy1) ^ 2) / (qPt X1 Y1) ^ 2) t := by
    have hn : HasDerivAt (fun s => 2 * ((x1 + s * dx1) * dx1 + (y1 + s * dy1) * dy1))
        (2 * (dx1 ^ 2 + dy1 ^ 2)) t :=
      (((hx1.mul_const dx1).add (hy1.mul_const dy1)).const_mul 2).congr_deriv (by ring)
    refine (hn.div hq1 hq1_ne).congr_deriv ?_
    change (2 * (dx1 ^ 2 + dy1 ^ 2) * qPt X1 Y1 -
        2 * (X1 * dx1 + Y1 * dy1) * (2 * (X1 * dx1 + Y1 * dy1))) / (qPt X1 Y1) ^ 2 = _
    ring
  have h2 : HasDerivAt (fun s => 2 * ((x2 + s * dx2) * dx2 + (y2 + s * dy2) * dy2) /
      qPt (x2 + s * dx2) (y2 + s * dy2))
      ((2 * (dx2 ^ 2 + dy2 ^ 2) * qPt X2 Y2 - 4 * (X2 * dx2 + Y2 * dy2) ^ 2) / (qPt X2 Y2) ^ 2) t := by
    have hn : HasDerivAt (fun s => 2 * ((x2 + s * dx2) * dx2 + (y2 + s * dy2) * dy2))
        (2 * (dx2 ^ 2 + dy2 ^ 2)) t :=
      (((hx2.mul_const dx2).add (hy2.mul_const dy2)).const_mul 2).congr_deriv (by ring)
    refine (hn.div hq2 hq2_ne).congr_deriv ?_
    change (2 * (dx2 ^ 2 + dy2 ^ 2) * qPt X2 Y2 -
        2 * (X2 * dx2 + Y2 * dy2) * (2 * (X2 * dx2 + Y2 * dy2))) / (qPt X2 Y2) ^ 2 = _
    ring
  have h3 : HasDerivAt (fun s =>
      2 * (((x1 + s * dx1) - (x2 + s * dx2)) * (dx1 - dx2) +
           ((y1 + s * dy1) - (y2 + s * dy2)) * (dy1 - dy2)) /
      d2Pt (x1 + s * dx1) (y1 + s * dy1) (x2 + s * dx2) (y2 + s * dy2))
      ((2 * ((dx1 - dx2) ^ 2 + (dy1 - dy2) ^ 2) * d2Pt X1 Y1 X2 Y2 -
        4 * ((X1 - X2) * (dx1 - dx2) + (Y1 - Y2) * (dy1 - dy2)) ^ 2) / (d2Pt X1 Y1 X2 Y2) ^ 2) t := by
    have hn : HasDerivAt (fun s =>
        2 * (((x1 + s * dx1) - (x2 + s * dx2)) * (dx1 - dx2) +
             ((y1 + s * dy1) - (y2 + s * dy2)) * (dy1 - dy2)))
        (2 * ((dx1 - dx2) ^ 2 + (dy1 - dy2) ^ 2)) t :=
      ((((hx1.sub hx2).mul_const (dx1 - dx2)).add ((hy1.sub hy2).mul_const (dy1 - dy2))).const_mul 2).congr_deriv (by ring)
    refine (hn.div hd2 hd2_ne).congr_deriv ?_
    change (2 * ((dx1 - dx2) ^ 2 + (dy1 - dy2) ^ 2) * d2Pt X1 Y1 X2 Y2 -
        2 * ((X1 - X2) * (dx1 - dx2) + (Y1 - Y2) * (dy1 - dy2)) *
          (2 * ((X1 - X2) * (dx1 - dx2) + (Y1 - Y2) * (dy1 - dy2)))) / (d2Pt X1 Y1 X2 Y2) ^ 2 = _
    ring
  have hpsi : HasDerivAt (fun s =>
      let xs1 := x1 + s * dx1; let ys1 := y1 + s * dy1
      let xs2 := x2 + s * dx2; let ys2 := y2 + s * dy2
      let dps := pDpsi xs1 ys1 xs2 ys2
      dps 0 * dx1 + dps 1 * dy1 + dps 2 * dx2 + dps 3 * dy2)
      (((2 * (dx1 ^ 2 + dy1 ^ 2) * qPt X1 Y1 - 4 * (X1 * dx1 + Y1 * dy1) ^ 2) / (qPt X1 Y1) ^ 2) +
       ((2 * (dx2 ^ 2 + dy2 ^ 2) * qPt X2 Y2 - 4 * (X2 * dx2 + Y2 * dy2) ^ 2) / (qPt X2 Y2) ^ 2) -
       ((2 * ((dx1 - dx2) ^ 2 + (dy1 - dy2) ^ 2) * d2Pt X1 Y1 X2 Y2 -
         4 * ((X1 - X2) * (dx1 - dx2) + (Y1 - Y2) * (dy1 - dy2)) ^ 2) / (d2Pt X1 Y1 X2 Y2) ^ 2)) t := by
    rw [hpsi_eq]; exact (h1.add h2).sub h3
  have hkT := (hasDerivAt_pair_term k x1 y1 x2 y2 dx1 dy1 dx2 dy2 t hdpos).const_mul k
  have hprod := hkT.mul hpsi
  refine hprod.congr_deriv ?_
  change k * (kT * (dp 0 * dx1 + dp 1 * dy1 + dp 2 * dx2 + dp 3 * dy2)) *
      (dp 0 * dx1 + dp 1 * dy1 + dp 2 * dx2 + dp 3 * dy2) +
      kT * (((2 * (dx1 ^ 2 + dy1 ^ 2) * qPt X1 Y1 - 4 * (X1 * dx1 + Y1 * dy1) ^ 2) / (qPt X1 Y1) ^ 2) +
       ((2 * (dx2 ^ 2 + dy2 ^ 2) * qPt X2 Y2 - 4 * (X2 * dx2 + Y2 * dy2) ^ 2) / (qPt X2 Y2) ^ 2) -
       ((2 * ((dx1 - dx2) ^ 2 + (dy1 - dy2) ^ 2) * d2Pt X1 Y1 X2 Y2 -
         4 * ((X1 - X2) * (dx1 - dx2) + (Y1 - Y2) * (dy1 - dy2)) ^ 2) / (d2Pt X1 Y1 X2 Y2) ^ 2)) =
    ∑ a : Fin 4, ∑ b : Fin 4, w a * (kT * (k * dp a * dp b + hp a b)) * w b
  -- Factor out kT and match the three quadratic forms independently (instant 0.05s ring!):
  have hq1_quad :
      (2 * (dx1 ^ 2 + dy1 ^ 2) * qPt X1 Y1 - 4 * (X1 * dx1 + Y1 * dy1) ^ 2) / (qPt X1 Y1) ^ 2 =
      dx1 * lqHxx X1 Y1 * dx1 + dx1 * lqHxy X1 Y1 * dy1 +
      dy1 * lqHxy X1 Y1 * dx1 + dy1 * lqHyy X1 Y1 * dy1 := by
    unfold lqHxx lqHyy lqHxy; field_simp [hq1_ne]; unfold qPt; ring
  have hq2_quad :
      (2 * (dx2 ^ 2 + dy2 ^ 2) * qPt X2 Y2 - 4 * (X2 * dx2 + Y2 * dy2) ^ 2) / (qPt X2 Y2) ^ 2 =
      dx2 * lqHxx X2 Y2 * dx2 + dx2 * lqHxy X2 Y2 * dy2 +
      dy2 * lqHxy X2 Y2 * dx2 + dy2 * lqHyy X2 Y2 * dy2 := by
    unfold lqHxx lqHyy lqHxy; field_simp [hq2_ne]; unfold qPt; ring
  have hd2_quad :
      -((2 * ((dx1 - dx2) ^ 2 + (dy1 - dy2) ^ 2) * d2Pt X1 Y1 X2 Y2 -
        4 * ((X1 - X2) * (dx1 - dx2) + (Y1 - Y2) * (dy1 - dy2)) ^ 2) / (d2Pt X1 Y1 X2 Y2) ^ 2) =
      ((dx1 - dx2) ^ 2 - (dy1 - dy2) ^ 2) * (2 * ((X1 - X2) ^ 2 - (Y1 - Y2) ^ 2) / (d2Pt X1 Y1 X2 Y2) ^ 2) +
      2 * (dx1 - dx2) * (dy1 - dy2) * (4 * (X1 - X2) * (Y1 - Y2) / (d2Pt X1 Y1 X2 Y2) ^ 2) := by
    field_simp [hd2_ne]; unfold d2Pt; ring
  have hquad_hp :
      ((2 * (dx1 ^ 2 + dy1 ^ 2) * qPt X1 Y1 - 4 * (X1 * dx1 + Y1 * dy1) ^ 2) / (qPt X1 Y1) ^ 2) +
      ((2 * (dx2 ^ 2 + dy2 ^ 2) * qPt X2 Y2 - 4 * (X2 * dx2 + Y2 * dy2) ^ 2) / (qPt X2 Y2) ^ 2) -
      ((2 * ((dx1 - dx2) ^ 2 + (dy1 - dy2) ^ 2) * d2Pt X1 Y1 X2 Y2 -
        4 * ((X1 - X2) * (dx1 - dx2) + (Y1 - Y2) * (dy1 - dy2)) ^ 2) / (d2Pt X1 Y1 X2 Y2) ^ 2) =
      ∑ a : Fin 4, ∑ b : Fin 4, w a * hp a b * w b := by
    rw [sub_eq_add_neg, hq1_quad, hq2_quad, hd2_quad]
    simp only [Fin.sum_univ_four, w, hp, pHp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [hquad_hp]
  simp only [Fin.sum_univ_four, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma singleGrad7_dot (k : ℝ) (u w : Fin 7 → ℝ) (i : Fin 4) :
    ∑ m : Fin 7, singleGrad7 k u i m * w m =
      2 * k * (qPt (px7 u i) (py7 u i) / 2) ^ k / qPt (px7 u i) (py7 u i) *
        (px7 u i * px7 w i + py7 u i * py7 w i) := by
  fin_cases i <;>
    (simp only [Fin.sum_univ_seven, singleGrad7, ixIdx, iyIdx, px7, py7,
       Fin.isValue, Fin.reduceEq, Option.some.injEq, reduceCtorEq, ite_true, ite_false]; ring)

private lemma pairGrad7_dot (k : ℝ) (u w : Fin 7 → ℝ) (i j : Fin 4) (hij : i < j) :
    ∑ m : Fin 7, pairGrad7 k u i j m * w m =
      k * (rPair (px7 u i) (py7 u i) (px7 u j) (py7 u j)) ^ k *
        (pDpsi (px7 u i) (py7 u i) (px7 u j) (py7 u j) 0 * px7 w i +
         pDpsi (px7 u i) (py7 u i) (px7 u j) (py7 u j) 1 * py7 w i +
         pDpsi (px7 u i) (py7 u i) (px7 u j) (py7 u j) 2 * px7 w j +
         pDpsi (px7 u i) (py7 u i) (px7 u j) (py7 u j) 3 * py7 w j) := by
  fin_cases i <;> fin_cases j <;> simp_all only [Fin.lt_def] <;>
    (simp only [Fin.sum_univ_seven, pairGrad7, ixIdx, iyIdx, px7, py7,
       Fin.isValue, Fin.reduceEq, Option.some.injEq, reduceCtorEq, ite_true, ite_false]; ring)

private lemma singleHess7_quad (k : ℝ) (u w : Fin 7 → ℝ) (i : Fin 4) :
    ∑ m : Fin 7, ∑ n : Fin 7, w m * singleHess7 k u i m n * w n =
      2 * k * (qPt (px7 u i) (py7 u i) / 2) ^ k / qPt (px7 u i) (py7 u i) *
        (px7 w i ^ 2 + py7 w i ^ 2) +
      4 * k * (k - 1) * (qPt (px7 u i) (py7 u i) / 2) ^ k / (qPt (px7 u i) (py7 u i)) ^ 2 *
        (px7 u i * px7 w i + py7 u i * py7 w i) ^ 2 := by
  fin_cases i <;>
    (simp only [Fin.sum_univ_seven, singleHess7, ixIdx, iyIdx, px7, py7,
       Fin.isValue, Fin.reduceEq, Option.some.injEq, reduceCtorEq,
       and_self, and_true, true_and, and_false, false_and, ite_true, ite_false]; ring)

private lemma pairHess7_quad (k : ℝ) (u w : Fin 7 → ℝ) (i j : Fin 4) (hij : i < j) :
    let kT := k * (rPair (px7 u i) (py7 u i) (px7 u j) (py7 u j)) ^ k
    let dp := pDpsi (px7 u i) (py7 u i) (px7 u j) (py7 u j)
    let hp := pHp (px7 u i) (py7 u i) (px7 u j) (py7 u j)
    let ww : Fin 4 → ℝ := ![px7 w i, py7 w i, px7 w j, py7 w j]
    ∑ m : Fin 7, ∑ n : Fin 7, w m * pairHess7 k u i j m n * w n =
      ∑ a : Fin 4, ∑ b : Fin 4, ww a * (kT * (k * dp a * dp b + hp a b)) * ww b := by
  intro kT dp hp ww
  have hmatch : ∀ a : Fin 4, ∑ m : Fin 7, (if pairVarMatch i j m a then w m else 0) = ww a := by
    intro a; fin_cases i <;> fin_cases j <;> simp_all only [Fin.lt_def] <;>
      fin_cases a <;>
      simp [Fin.sum_univ_seven, pairVarMatch, ixIdx, iyIdx, px7, py7, ww]
  have h1 : ∑ m : Fin 7, ∑ n : Fin 7, w m * pairHess7 k u i j m n * w n =
      ∑ a : Fin 4, ∑ b : Fin 4,
        (∑ m : Fin 7, if pairVarMatch i j m a then w m else 0) *
        (kT * (k * dp a * dp b + hp a b)) *
        (∑ n : Fin 7, if pairVarMatch i j n b then w n else 0) := by
    simp only [pairHess7]
    calc ∑ m : Fin 7, ∑ n : Fin 7, w m *
            (∑ a : Fin 4, ∑ b : Fin 4,
              if pairVarMatch i j m a && pairVarMatch i j n b then kT * (k * dp a * dp b + hp a b) else 0) * w n
        = ∑ m : Fin 7, ∑ n : Fin 7, ∑ a : Fin 4, ∑ b : Fin 4,
            (if pairVarMatch i j m a then w m else 0) * (kT * (k * dp a * dp b + hp a b)) *
            (if pairVarMatch i j n b then w n else 0) := by
          apply Finset.sum_congr rfl; intro m _; apply Finset.sum_congr rfl; intro n _
          rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro b _
          cases pairVarMatch i j m a <;> cases pairVarMatch i j n b <;> simp
      _ = ∑ a : Fin 4, ∑ b : Fin 4, ∑ m : Fin 7, ∑ n : Fin 7,
            (if pairVarMatch i j m a then w m else 0) * (kT * (k * dp a * dp b + hp a b)) *
            (if pairVarMatch i j n b then w n else 0) := by
          conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro a _
          conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = _ := by
          apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
          rw [Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro m _
          rw [← Finset.mul_sum]
  rw [h1]; simp_rw [hmatch]

theorem FkStereo7_hasDerivAt_line (k : ℝ) (v w : Fin 7 → ℝ) (t : ℝ)
    (hnc : NonColliding7 (line7 v w t)) :
    HasDerivAt (fun s => FkStereo7 k (line7 v w s))
      (∑ m : Fin 7, gradFk_7 k (line7 v w t) m * w m) t := by
  have hpx : ∀ (i : Fin 4) (s : ℝ), px7 (line7 v w s) i = px7 v i + s * px7 w i := by
    intro i s; fin_cases i <;> rfl
  have hpy : ∀ (i : Fin 4) (s : ℝ), py7 (line7 v w s) i = py7 v i + s * py7 w i := by
    intro i s; fin_cases i <;> simp [py7, line7]
  have h1 := hasDerivAt_north_term k (px7 v 0) (py7 v 0) (px7 w 0) (py7 w 0) t
  have h2 := hasDerivAt_north_term k (px7 v 1) (py7 v 1) (px7 w 1) (py7 w 1) t
  have h3 := hasDerivAt_north_term k (px7 v 2) (py7 v 2) (px7 w 2) (py7 w 2) t
  have h4 := hasDerivAt_north_term k (px7 v 3) (py7 v 3) (px7 w 3) (py7 w 3) t
  have h01 := hasDerivAt_pair_term k (px7 v 0) (py7 v 0) (px7 v 1) (py7 v 1) (px7 w 0) (py7 w 0) (px7 w 1) (py7 w 1) t (by simpa [hpx, hpy] using hnc.1)
  have h02 := hasDerivAt_pair_term k (px7 v 0) (py7 v 0) (px7 v 2) (py7 v 2) (px7 w 0) (py7 w 0) (px7 w 2) (py7 w 2) t (by simpa [hpx, hpy] using hnc.2.1)
  have h03 := hasDerivAt_pair_term k (px7 v 0) (py7 v 0) (px7 v 3) (py7 v 3) (px7 w 0) (py7 w 0) (px7 w 3) (py7 w 3) t (by simpa [hpx, hpy] using hnc.2.2.1)
  have h12 := hasDerivAt_pair_term k (px7 v 1) (py7 v 1) (px7 v 2) (py7 v 2) (px7 w 1) (py7 w 1) (px7 w 2) (py7 w 2) t (by simpa [hpx, hpy] using hnc.2.2.2.1)
  have h13 := hasDerivAt_pair_term k (px7 v 1) (py7 v 1) (px7 v 3) (py7 v 3) (px7 w 1) (py7 w 1) (px7 w 3) (py7 w 3) t (by simpa [hpx, hpy] using hnc.2.2.2.2.1)
  have h23 := hasDerivAt_pair_term k (px7 v 2) (py7 v 2) (px7 v 3) (py7 v 3) (px7 w 2) (py7 w 2) (px7 w 3) (py7 w 3) t (by simpa [hpx, hpy] using hnc.2.2.2.2.2)
  have hsum := ((((((((h1.add h2).add h3).add h4).add h01).add h02).add h03).add h12).add h13).add h23
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · simp only [Pi.add_apply, FkStereo7, hpx, hpy]
  · simp only [gradFk_7, add_mul, Finset.sum_add_distrib,
      singleGrad7_dot,
      pairGrad7_dot _ _ _ 0 1 (by decide), pairGrad7_dot _ _ _ 0 2 (by decide),
      pairGrad7_dot _ _ _ 0 3 (by decide), pairGrad7_dot _ _ _ 1 2 (by decide),
      pairGrad7_dot _ _ _ 1 3 (by decide), pairGrad7_dot _ _ _ 2 3 (by decide),
      hpx, hpy]

theorem gradFk_7_hasDerivAt_line (k : ℝ) (v w : Fin 7 → ℝ) (t : ℝ)
    (hnc : NonColliding7 (line7 v w t)) :
    HasDerivAt (fun s => ∑ m : Fin 7, gradFk_7 k (line7 v w s) m * w m)
      (∑ m : Fin 7, ∑ n : Fin 7, w m * hessFk_7 k (line7 v w t) m n * w n) t := by
  have hpx : ∀ (i : Fin 4) (s : ℝ), px7 (line7 v w s) i = px7 v i + s * px7 w i := by
    intro i s; fin_cases i <;> rfl
  have hpy : ∀ (i : Fin 4) (s : ℝ), py7 (line7 v w s) i = py7 v i + s * py7 w i := by
    intro i s; fin_cases i <;> simp [py7, line7]
  have h1 := hasDerivAt_north_grad k (px7 v 0) (py7 v 0) (px7 w 0) (py7 w 0) t
  have h2 := hasDerivAt_north_grad k (px7 v 1) (py7 v 1) (px7 w 1) (py7 w 1) t
  have h3 := hasDerivAt_north_grad k (px7 v 2) (py7 v 2) (px7 w 2) (py7 w 2) t
  have h4 := hasDerivAt_north_grad k (px7 v 3) (py7 v 3) (px7 w 3) (py7 w 3) t
  have h01 := hasDerivAt_pair_grad k (px7 v 0) (py7 v 0) (px7 v 1) (py7 v 1) (px7 w 0) (py7 w 0) (px7 w 1) (py7 w 1) t (by simpa [hpx, hpy] using hnc.1)
  have h02 := hasDerivAt_pair_grad k (px7 v 0) (py7 v 0) (px7 v 2) (py7 v 2) (px7 w 0) (py7 w 0) (px7 w 2) (py7 w 2) t (by simpa [hpx, hpy] using hnc.2.1)
  have h03 := hasDerivAt_pair_grad k (px7 v 0) (py7 v 0) (px7 v 3) (py7 v 3) (px7 w 0) (py7 w 0) (px7 w 3) (py7 w 3) t (by simpa [hpx, hpy] using hnc.2.2.1)
  have h12 := hasDerivAt_pair_grad k (px7 v 1) (py7 v 1) (px7 v 2) (py7 v 2) (px7 w 1) (py7 w 1) (px7 w 2) (py7 w 2) t (by simpa [hpx, hpy] using hnc.2.2.2.1)
  have h13 := hasDerivAt_pair_grad k (px7 v 1) (py7 v 1) (px7 v 3) (py7 v 3) (px7 w 1) (py7 w 1) (px7 w 3) (py7 w 3) t (by simpa [hpx, hpy] using hnc.2.2.2.2.1)
  have h23 := hasDerivAt_pair_grad k (px7 v 2) (py7 v 2) (px7 v 3) (py7 v 3) (px7 w 2) (py7 w 2) (px7 w 3) (py7 w 3) t (by simpa [hpx, hpy] using hnc.2.2.2.2.2)
  have hsum := ((((((((h1.add h2).add h3).add h4).add h01).add h02).add h03).add h12).add h13).add h23
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · simp only [Pi.add_apply, gradFk_7, add_mul, Finset.sum_add_distrib,
      singleGrad7_dot,
      pairGrad7_dot _ _ _ 0 1 (by decide), pairGrad7_dot _ _ _ 0 2 (by decide),
      pairGrad7_dot _ _ _ 0 3 (by decide), pairGrad7_dot _ _ _ 1 2 (by decide),
      pairGrad7_dot _ _ _ 1 3 (by decide), pairGrad7_dot _ _ _ 2 3 (by decide),
      hpx, hpy]
  · simp only [hessFk_7, mul_add, add_mul, Finset.sum_add_distrib,
      singleHess7_quad,
      pairHess7_quad _ _ _ 0 1 (by decide), pairHess7_quad _ _ _ 0 2 (by decide),
      pairHess7_quad _ _ _ 0 3 (by decide), pairHess7_quad _ _ _ 1 2 (by decide),
      pairHess7_quad _ _ _ 1 3 (by decide), pairHess7_quad _ _ _ 2 3 (by decide),
      hpx, hpy]

/-! ## Section 6: Certified Continuous-`k` Interval Hessian, Congruence-Gershgorin, & Tube Theorem -/

abbrev Box7 := Fin 7 → FInt

def BoxContains (B : Box7) (v : Fin 7 → ℝ) : Prop :=
  ∀ m : Fin 7, (B m).contains (v m)

def pxIv (B : Box7) : Fin 4 → FInt
  | ⟨0, _⟩ => B 0 | ⟨1, _⟩ => B 1 | ⟨2, _⟩ => B 3 | ⟨3, _⟩ => B 5

def pyIv (B : Box7) : Fin 4 → FInt
  | ⟨0, _⟩ => fZero | ⟨1, _⟩ => B 2 | ⟨2, _⟩ => B 4 | ⟨3, _⟩ => B 6

lemma pxIv_sound {B : Box7} {v : Fin 7 → ℝ} (hv : BoxContains B v) (i : Fin 4) :
    (pxIv B i).contains (px7 v i) := by fin_cases i <;> exact hv _

lemma pyIv_sound {B : Box7} {v : Fin 7 → ℝ} (hv : BoxContains B v) (i : Fin 4) :
    (pyIv B i).contains (py7 v i) := by
  fin_cases i
  · exact fZero_sound
  · exact hv 2
  · exact hv 4
  · exact hv 6

@[inline] def fQPt (x y : FInt) : FInt := fAdd fOne (fAdd (fSq x) (fSq y))
@[inline] def fD2Pt (x1 y1 x2 y2 : FInt) : FInt := fAdd (fSq (fSub x1 x2)) (fSq (fSub y1 y2))

lemma fQPt_sound {x y : FInt} {xr yr : ℝ} (hx : x.contains xr) (hy : y.contains yr) :
    (fQPt x y).contains (qPt xr yr) := by
  unfold fQPt qPt
  have := fAdd_sound fOne_sound (fAdd_sound (fSq_sound hx) (fSq_sound hy))
  simpa [add_assoc] using this

lemma fQPt_pos (x y : FInt) : 0 < (fQPt x y).1 := by
  have hsq_nn : ∀ a : FInt, 0 ≤ (fSq a).1 := by
    intro a; unfold fSq
    split_ifs
    · exact Int.ediv_nonneg (mul_self_nonneg a.2) (le_of_lt fScale_int_pos)
    · exact Int.ediv_nonneg (mul_self_nonneg a.1) (le_of_lt fScale_int_pos)
    · exact le_rfl
  unfold fQPt fAdd fOne; dsimp only
  linarith [fScale_int_pos, hsq_nn x, hsq_nn y]

lemma fD2Pt_sound {x1 y1 x2 y2 : FInt} {xr1 yr1 xr2 yr2 : ℝ}
    (hx1 : x1.contains xr1) (hy1 : y1.contains yr1) (hx2 : x2.contains xr2) (hy2 : y2.contains yr2) :
    (fD2Pt x1 y1 x2 y2).contains (d2Pt xr1 yr1 xr2 yr2) :=
  fAdd_sound (fSq_sound (fSub_sound hx1 hx2)) (fSq_sound (fSub_sound hy1 hy2))

def checkNonCollidingIv (B : Box7) : Bool :=
  decide (0 < (fD2Pt (pxIv B 0) (pyIv B 0) (pxIv B 1) (pyIv B 1)).1) &&
  decide (0 < (fD2Pt (pxIv B 0) (pyIv B 0) (pxIv B 2) (pyIv B 2)).1) &&
  decide (0 < (fD2Pt (pxIv B 0) (pyIv B 0) (pxIv B 3) (pyIv B 3)).1) &&
  decide (0 < (fD2Pt (pxIv B 1) (pyIv B 1) (pxIv B 2) (pyIv B 2)).1) &&
  decide (0 < (fD2Pt (pxIv B 1) (pyIv B 1) (pxIv B 3) (pyIv B 3)).1) &&
  decide (0 < (fD2Pt (pxIv B 2) (pyIv B 2) (pxIv B 3) (pyIv B 3)).1)

lemma nonColliding7_of_check {B : Box7} {v : Fin 7 → ℝ}
    (hv : BoxContains B v) (hc : checkNonCollidingIv B = true) : NonColliding7 v := by
  simp only [checkNonCollidingIv, Bool.and_eq_true, decide_eq_true_eq] at hc
  have go : ∀ i j : Fin 4, 0 < (fD2Pt (pxIv B i) (pyIv B i) (pxIv B j) (pyIv B j)).1 →
      0 < d2Pt (px7 v i) (py7 v i) (px7 v j) (py7 v j) := fun i j h =>
    lt_of_lt_of_le (fToReal_pos_of_pos h)
      (fD2Pt_sound (pxIv_sound hv i) (pyIv_sound hv i) (pxIv_sound hv j) (pyIv_sound hv j)).1
  exact ⟨go 0 1 hc.1.1.1.1.1, go 0 2 hc.1.1.1.1.2, go 0 3 hc.1.1.1.2,
         go 1 2 hc.1.1.2, go 1 3 hc.1.2, go 2 3 hc.2⟩

def fSubIv (a b : FInt) : Bool := decide (b.1 ≤ a.1 ∧ a.2 ≤ b.2)

lemma fSubIv_contains {a b : FInt} {x : ℝ} (hsub : fSubIv a b = true) (ha : a.contains x) :
    b.contains x := by
  have h := decide_eq_true_eq.mp hsub
  exact ⟨le_trans (fToReal_mono h.1) ha.1, le_trans ha.2 (fToReal_mono h.2)⟩

def checkSinglePow (kIv : FInt) (B : Box7) (i : Fin 4) (tW : FInt) : Bool :=
  match fRpowSharp (fDiv2 (fQPt (pxIv B i) (pyIv B i))) kIv with
  | none => false
  | some T => fSubIv T tW

lemma checkSinglePow_sound {kIv : FInt} {B : Box7} {i : Fin 4} {tW : FInt} {k : ℝ} {v : Fin 7 → ℝ}
    (hk : kIv.contains k) (hv : BoxContains B v) (hc : checkSinglePow kIv B i tW = true) :
    tW.contains ((qPt (px7 v i) (py7 v i) / 2) ^ k) := by
  unfold checkSinglePow at hc
  cases hr : fRpowSharp (fDiv2 (fQPt (pxIv B i) (pyIv B i))) kIv with
  | none => rw [hr] at hc; cases hc
  | some T =>
    rw [hr] at hc
    exact fSubIv_contains hc (fRpowSharp_sound hr (fDiv2_sound (fQPt_sound (pxIv_sound hv i) (pyIv_sound hv i))) hk)

def fSingleHessW (kIv : FInt) (B : Box7) (i : Fin 4) (T : FInt) : Fin 7 → Fin 7 → FInt :=
  let x := pxIv B i; let y := pyIv B i
  let q := fQPt x y
  let invQ := fInvPos q; let invQ2 := fSq invQ
  let km1 := fSub kIv fOne
  let c1 := fMul (fScaleInt 2 kIv) (fMul T invQ)
  let c2 := fMul (fScaleInt 4 (fMul kIv km1)) (fMul T invQ2)
  let hxx := fAdd c1 (fMul c2 (fSq x))
  let hyy := fAdd c1 (fMul c2 (fSq y))
  let hxy := fMul c2 (fMul x y)
  fun m n =>
    fAdd (fAdd (fAdd
      (if m = ixIdx i ∧ n = ixIdx i then hxx else fZero)
      (if some m = iyIdx i ∧ some n = iyIdx i then hyy else fZero))
      (if m = ixIdx i ∧ some n = iyIdx i then hxy else fZero))
      (if some m = iyIdx i ∧ n = ixIdx i then hxy else fZero)

lemma fSingleHessW_sound {kIv : FInt} {B : Box7} {k : ℝ} {v : Fin 7 → ℝ} {i : Fin 4} {T : FInt}
    (hk : kIv.contains k) (hv : BoxContains B v) (hT : T.contains ((qPt (px7 v i) (py7 v i) / 2) ^ k)) :
    ∀ m n : Fin 7, (fSingleHessW kIv B i T m n).contains (singleHess7 k v i m n) := by
  have hx := pxIv_sound hv i; have hy := pyIv_sound hv i
  have hq := fQPt_sound hx hy
  have hqpos := fQPt_pos (pxIv B i) (pyIv B i)
  have hinv := fInvPos_sound hqpos hq
  have hinv2 := fSq_sound hinv
  have hc1 : (fMul (fScaleInt 2 kIv) (fMul T (fInvPos (fQPt (pxIv B i) (pyIv B i))))).contains
      (2 * k * (qPt (px7 v i) (py7 v i) / 2) ^ k / qPt (px7 v i) (py7 v i)) := by
    have h := fMul_sound (fScaleInt_sound 2 hk) (fMul_sound hT hinv)
    convert h using 1; push_cast; ring
  have hc2 : (fMul (fScaleInt 4 (fMul kIv (fSub kIv fOne)))
      (fMul T (fSq (fInvPos (fQPt (pxIv B i) (pyIv B i)))))).contains
      (4 * k * (k - 1) * (qPt (px7 v i) (py7 v i) / 2) ^ k / (qPt (px7 v i) (py7 v i)) ^ 2) := by
    have h := fMul_sound (fScaleInt_sound 4 (fMul_sound hk (fSub_sound hk fOne_sound))) (fMul_sound hT hinv2)
    convert h using 1; push_cast; rw [inv_pow]; ring
  intro m n; unfold fSingleHessW singleHess7; dsimp only
  refine fAdd_sound (fAdd_sound (fAdd_sound ?_ ?_) ?_) ?_
  · split_ifs
    · exact fAdd_sound hc1 (fMul_sound hc2 (fSq_sound hx))
    · exact fZero_sound
  · split_ifs
    · exact fAdd_sound hc1 (fMul_sound hc2 (fSq_sound hy))
    · exact fZero_sound
  · split_ifs
    · convert fMul_sound hc2 (fMul_sound hx hy) using 1; ring
    · exact fZero_sound
  · split_ifs
    · convert fMul_sound hc2 (fMul_sound hx hy) using 1; ring
    · exact fZero_sound

def fSum4 (f : Fin 4 → FInt) : FInt := fAdd (fAdd (f 0) (f 1)) (fAdd (f 2) (f 3))

lemma fSum4_sound {f : Fin 4 → FInt} {g : Fin 4 → ℝ} (h : ∀ a, (f a).contains (g a)) :
    (fSum4 f).contains (∑ a : Fin 4, g a) := by
  unfold fSum4; rw [Fin.sum_univ_four]
  have := fAdd_sound (fAdd_sound (h 0) (h 1)) (fAdd_sound (h 2) (h 3))
  simpa [add_assoc] using this

def checkPairPow (kIv : FInt) (B : Box7) (i j : Fin 4) (tW : FInt) : Bool :=
  let x1 := pxIv B i; let y1 := pyIv B i; let x2 := pxIv B j; let y2 := pyIv B j
  let q1 := fQPt x1 y1; let q2 := fQPt x2 y2
  let d2 := fD2Pt x1 y1 x2 y2
  if d2.1 ≤ 0 then false
  else
    let r := fMul (fMul (fDiv2 q1) q2) (fInvPos d2)
    match fRpowSharp r kIv with
    | none => false
    | some T => fSubIv T tW

lemma checkPairPow_sound {kIv : FInt} {B : Box7} {i j : Fin 4} {tW : FInt} {k : ℝ} {v : Fin 7 → ℝ}
    (hk : kIv.contains k) (hv : BoxContains B v) (hc : checkPairPow kIv B i j tW = true) :
    0 < (fD2Pt (pxIv B i) (pyIv B i) (pxIv B j) (pyIv B j)).1 ∧
    tW.contains ((rPair (px7 v i) (py7 v i) (px7 v j) (py7 v j)) ^ k) := by
  unfold checkPairPow at hc; dsimp only at hc
  set x1 := pxIv B i; set y1 := pyIv B i; set x2 := pxIv B j; set y2 := pyIv B j
  set d2 := fD2Pt x1 y1 x2 y2
  by_cases hd0 : d2.1 ≤ 0
  · rw [if_pos hd0] at hc; cases hc
  · rw [if_neg hd0] at hc
    have hdpos : 0 < d2.1 := not_le.mp hd0
    cases hr : fRpowSharp (fMul (fMul (fDiv2 (fQPt x1 y1)) (fQPt x2 y2)) (fInvPos d2)) kIv with
    | none => rw [hr] at hc; cases hc
    | some T =>
      rw [hr] at hc
      have hx1 := pxIv_sound hv i; have hy1 := pyIv_sound hv i
      have hx2 := pxIv_sound hv j; have hy2 := pyIv_sound hv j
      have hq1 := fQPt_sound hx1 hy1; have hq2 := fQPt_sound hx2 hy2
      have hd2s := fD2Pt_sound hx1 hy1 hx2 hy2
      have hid2 := fInvPos_sound hdpos hd2s
      have hr_cont : (fMul (fMul (fDiv2 (fQPt x1 y1)) (fQPt x2 y2)) (fInvPos d2)).contains
          (rPair (px7 v i) (py7 v i) (px7 v j) (py7 v j)) := by
        have h := fMul_sound (fMul_sound (fDiv2_sound hq1) hq2) hid2
        unfold rPair; convert h using 1; ring
      exact ⟨hdpos, fSubIv_contains hc (fRpowSharp_sound hr hr_cont hk)⟩

def fPairHessW (kIv : FInt) (B : Box7) (i j : Fin 4) (T : FInt) : Fin 7 → Fin 7 → FInt :=
  let x1 := pxIv B i; let y1 := pyIv B i; let x2 := pxIv B j; let y2 := pyIv B j
  let q1 := fQPt x1 y1; let q2 := fQPt x2 y2
  let iq1 := fInvPos q1; let iq2 := fInvPos q2
  let iq1_2 := fSq iq1; let iq2_2 := fSq iq2
  let dx := fSub x1 x2; let dy := fSub y1 y2
  let dx2 := fSq dx; let dy2 := fSq dy
  let d2 := fD2Pt x1 y1 x2 y2
  let id2 := fInvPos d2; let id4 := fSq id2
  let kT := fMul kIv T
  let lqgx1 := fScaleInt 2 (fMul x1 iq1); let lqgy1 := fScaleInt 2 (fMul y1 iq1)
  let lqgx2 := fScaleInt 2 (fMul x2 iq2); let lqgy2 := fScaleInt 2 (fMul y2 iq2)
  let tdx := fScaleInt 2 (fMul dx id2); let tdy := fScaleInt 2 (fMul dy id2)
  let dp0 := fSub lqgx1 tdx; let dp1 := fSub lqgy1 tdy
  let dp2 := fAdd lqgx2 tdx; let dp3 := fAdd lqgy2 tdy
  let dp : Fin 4 → FInt := fun a => match a with | 0 => dp0 | 1 => dp1 | 2 => dp2 | 3 => dp3
  let x1_2 := fSq x1; let y1_2 := fSq y1; let x2_2 := fSq x2; let y2_2 := fSq y2
  let lqhxx1 := fScaleInt 2 (fMul (fAdd (fSub fOne x1_2) y1_2) iq1_2)
  let lqhyy1 := fScaleInt 2 (fMul (fSub (fAdd fOne x1_2) y1_2) iq1_2)
  let lqhxy1 := fScaleInt (-4) (fMul (fMul x1 y1) iq1_2)
  let lqhxx2 := fScaleInt 2 (fMul (fAdd (fSub fOne x2_2) y2_2) iq2_2)
  let lqhyy2 := fScaleInt 2 (fMul (fSub (fAdd fOne x2_2) y2_2) iq2_2)
  let lqhxy2 := fScaleInt (-4) (fMul (fMul x2 y2) iq2_2)
  let hxxD := fScaleInt 2 (fMul (fSub dx2 dy2) id4)
  let hyyD := fNeg hxxD
  let hxyD := fScaleInt 4 (fMul (fMul dx dy) id4)
  let hp : Fin 4 → Fin 4 → FInt := fun a b => match a, b with
    | 0, 0 => fAdd lqhxx1 hxxD | 1, 1 => fAdd lqhyy1 hyyD
    | 0, 1 => fAdd lqhxy1 hxyD | 1, 0 => fAdd lqhxy1 hxyD
    | 2, 2 => fAdd lqhxx2 hxxD | 3, 3 => fAdd lqhyy2 hyyD
    | 2, 3 => fAdd lqhxy2 hxyD | 3, 2 => fAdd lqhxy2 hxyD
    | 0, 2 => fNeg hxxD | 2, 0 => fNeg hxxD
    | 1, 3 => fNeg hyyD | 3, 1 => fNeg hyyD
    | 0, 3 => fNeg hxyD | 3, 0 => fNeg hxyD
    | 1, 2 => fNeg hxyD | 2, 1 => fNeg hxyD
  let entry : Fin 4 → Fin 4 → FInt := fun a b =>
    fMul kT (fAdd (fMul (fMul kIv (dp a)) (dp b)) (hp a b))
  fun m n =>
    fSum4 fun a => fSum4 fun b =>
      if pairVarMatch i j m a && pairVarMatch i j n b then entry a b else fZero

lemma fPairHessW_sound {kIv : FInt} {B : Box7} {k : ℝ} {v : Fin 7 → ℝ} {i j : Fin 4} {T : FInt}
    (hk : kIv.contains k) (hv : BoxContains B v)
    (hdpos : 0 < (fD2Pt (pxIv B i) (pyIv B i) (pxIv B j) (pyIv B j)).1)
    (hT : T.contains ((rPair (px7 v i) (py7 v i) (px7 v j) (py7 v j)) ^ k)) :
    ∀ m n : Fin 7, (fPairHessW kIv B i j T m n).contains (pairHess7 k v i j m n) := by
  set x1 := pxIv B i; set y1 := pyIv B i; set x2 := pxIv B j; set y2 := pyIv B j
  set d2 := fD2Pt x1 y1 x2 y2
  have hx1 := pxIv_sound hv i; have hy1 := pyIv_sound hv i
  have hx2 := pxIv_sound hv j; have hy2 := pyIv_sound hv j
  have hq1 := fQPt_sound hx1 hy1; have hq2 := fQPt_sound hx2 hy2
  have hiq1 := fInvPos_sound (fQPt_pos x1 y1) hq1
  have hiq2 := fInvPos_sound (fQPt_pos x2 y2) hq2
  have hiq1_2 := fSq_sound hiq1; have hiq2_2 := fSq_sound hiq2
  have hdx := fSub_sound hx1 hx2; have hdy := fSub_sound hy1 hy2
  have hdx2 := fSq_sound hdx; have hdy2 := fSq_sound hdy
  have hd2s : d2.contains (d2Pt (px7 v i) (py7 v i) (px7 v j) (py7 v j)) := fD2Pt_sound hx1 hy1 hx2 hy2
  have hid2 := fInvPos_sound hdpos hd2s
  have hid4 := fSq_sound hid2
  have hkT := fMul_sound hk hT
  have hdp : ∀ a : Fin 4,
      (match a with
        | 0 => fSub (fScaleInt 2 (fMul x1 (fInvPos (fQPt x1 y1)))) (fScaleInt 2 (fMul (fSub x1 x2) (fInvPos d2)))
        | 1 => fSub (fScaleInt 2 (fMul y1 (fInvPos (fQPt x1 y1)))) (fScaleInt 2 (fMul (fSub y1 y2) (fInvPos d2)))
        | 2 => fAdd (fScaleInt 2 (fMul x2 (fInvPos (fQPt x2 y2)))) (fScaleInt 2 (fMul (fSub x1 x2) (fInvPos d2)))
        | 3 => fAdd (fScaleInt 2 (fMul y2 (fInvPos (fQPt x2 y2)))) (fScaleInt 2 (fMul (fSub y1 y2) (fInvPos d2)))).contains
      (pDpsi (px7 v i) (py7 v i) (px7 v j) (py7 v j) a) := by
    intro a; fin_cases a <;> dsimp only [pDpsi, lqGx, lqGy]
    · convert fSub_sound (fScaleInt_sound 2 (fMul_sound hx1 hiq1)) (fScaleInt_sound 2 (fMul_sound hdx hid2)) using 1; push_cast; ring
    · convert fSub_sound (fScaleInt_sound 2 (fMul_sound hy1 hiq1)) (fScaleInt_sound 2 (fMul_sound hdy hid2)) using 1; push_cast; ring
    · convert fAdd_sound (fScaleInt_sound 2 (fMul_sound hx2 hiq2)) (fScaleInt_sound 2 (fMul_sound hdx hid2)) using 1; push_cast; ring
    · convert fAdd_sound (fScaleInt_sound 2 (fMul_sound hy2 hiq2)) (fScaleInt_sound 2 (fMul_sound hdy hid2)) using 1; push_cast; ring
  have hlqhxx1 : (fScaleInt 2 (fMul (fAdd (fSub fOne (fSq x1)) (fSq y1)) (fSq (fInvPos (fQPt x1 y1))))).contains (lqHxx (px7 v i) (py7 v i)) := by
    convert fScaleInt_sound 2 (fMul_sound (fAdd_sound (fSub_sound fOne_sound (fSq_sound hx1)) (fSq_sound hy1)) hiq1_2) using 1
    unfold lqHxx; push_cast; rw [inv_pow]; ring
  have hlqhyy1 : (fScaleInt 2 (fMul (fSub (fAdd fOne (fSq x1)) (fSq y1)) (fSq (fInvPos (fQPt x1 y1))))).contains (lqHyy (px7 v i) (py7 v i)) := by
    convert fScaleInt_sound 2 (fMul_sound (fSub_sound (fAdd_sound fOne_sound (fSq_sound hx1)) (fSq_sound hy1)) hiq1_2) using 1
    unfold lqHyy; push_cast; rw [inv_pow]; ring
  have hlqhxy1 : (fScaleInt (-4) (fMul (fMul x1 y1) (fSq (fInvPos (fQPt x1 y1))))).contains (lqHxy (px7 v i) (py7 v i)) := by
    convert fScaleInt_sound (-4) (fMul_sound (fMul_sound hx1 hy1) hiq1_2) using 1
    unfold lqHxy; push_cast; rw [inv_pow]; ring
  have hlqhxx2 : (fScaleInt 2 (fMul (fAdd (fSub fOne (fSq x2)) (fSq y2)) (fSq (fInvPos (fQPt x2 y2))))).contains (lqHxx (px7 v j) (py7 v j)) := by
    convert fScaleInt_sound 2 (fMul_sound (fAdd_sound (fSub_sound fOne_sound (fSq_sound hx2)) (fSq_sound hy2)) hiq2_2) using 1
    unfold lqHxx; push_cast; rw [inv_pow]; ring
  have hlqhyy2 : (fScaleInt 2 (fMul (fSub (fAdd fOne (fSq x2)) (fSq y2)) (fSq (fInvPos (fQPt x2 y2))))).contains (lqHyy (px7 v j) (py7 v j)) := by
    convert fScaleInt_sound 2 (fMul_sound (fSub_sound (fAdd_sound fOne_sound (fSq_sound hx2)) (fSq_sound hy2)) hiq2_2) using 1
    unfold lqHyy; push_cast; rw [inv_pow]; ring
  have hlqhxy2 : (fScaleInt (-4) (fMul (fMul x2 y2) (fSq (fInvPos (fQPt x2 y2))))).contains (lqHxy (px7 v j) (py7 v j)) := by
    convert fScaleInt_sound (-4) (fMul_sound (fMul_sound hx2 hy2) hiq2_2) using 1
    unfold lqHxy; push_cast; rw [inv_pow]; ring
  have hhxxD : (fScaleInt 2 (fMul (fSub (fSq (fSub x1 x2)) (fSq (fSub y1 y2))) (fSq (fInvPos d2)))).contains
      (2 * ((px7 v i - px7 v j) ^ 2 - (py7 v i - py7 v j) ^ 2) / (d2Pt (px7 v i) (py7 v i) (px7 v j) (py7 v j)) ^ 2) := by
    convert fScaleInt_sound 2 (fMul_sound (fSub_sound hdx2 hdy2) hid4) using 1
    push_cast; rw [inv_pow]; ring
  have hhyyD := fNeg_sound hhxxD
  have hhxyD : (fScaleInt 4 (fMul (fMul (fSub x1 x2) (fSub y1 y2)) (fSq (fInvPos d2)))).contains
      (4 * (px7 v i - px7 v j) * (py7 v i - py7 v j) / (d2Pt (px7 v i) (py7 v i) (px7 v j) (py7 v j)) ^ 2) := by
    convert fScaleInt_sound 4 (fMul_sound (fMul_sound hdx hdy) hid4) using 1
    push_cast; rw [inv_pow]; ring
  intro m n; unfold fPairHessW pairHess7; dsimp only
  refine fSum4_sound fun a => fSum4_sound fun b => ?_
  split_ifs
  · refine fMul_sound hkT (fAdd_sound (fMul_sound (fMul_sound hk (hdp a)) (hdp b)) ?_)
    fin_cases a <;> fin_cases b <;> dsimp only [pHp]
    · exact fAdd_sound hlqhxx1 hhxxD
    · exact fAdd_sound hlqhxy1 hhxyD
    · exact fNeg_sound hhxxD
    · exact fNeg_sound hhxyD
    · exact fAdd_sound hlqhxy1 hhxyD
    · exact fAdd_sound hlqhyy1 hhyyD
    · exact fNeg_sound hhxyD
    · exact fNeg_sound hhyyD
    · exact fNeg_sound hhxxD
    · exact fNeg_sound hhxyD
    · exact fAdd_sound hlqhxx2 hhxxD
    · exact fAdd_sound hlqhxy2 hhxyD
    · exact fNeg_sound hhxyD
    · exact fNeg_sound hhyyD
    · exact fAdd_sound hlqhxy2 hhxyD
    · exact fAdd_sound hlqhyy2 hhyyD
  · exact fZero_sound

def fMatAdd (A B : Fin 7 → Fin 7 → FInt) : Fin 7 → Fin 7 → FInt :=
  fun m n => fAdd (A m n) (B m n)

/-- Purely rational 7×7 interval Hessian evaluator given pre-certified power witnesses `powN`, `powP`. -/
def hessFk_W (kIv : FInt) (B : Box7) (powN : Fin 4 → FInt) (powP : Fin 6 → FInt) :
    Fin 7 → Fin 7 → FInt :=
  let s0 := fSingleHessW kIv B 0 (powN 0)
  let s1 := fSingleHessW kIv B 1 (powN 1)
  let s2 := fSingleHessW kIv B 2 (powN 2)
  let s3 := fSingleHessW kIv B 3 (powN 3)
  let p01 := fPairHessW kIv B 0 1 (powP 0)
  let p02 := fPairHessW kIv B 0 2 (powP 1)
  let p03 := fPairHessW kIv B 0 3 (powP 2)
  let p12 := fPairHessW kIv B 1 2 (powP 3)
  let p13 := fPairHessW kIv B 1 3 (powP 4)
  let p23 := fPairHessW kIv B 2 3 (powP 5)
  fMatAdd (fMatAdd (fMatAdd (fMatAdd (fMatAdd (fMatAdd (fMatAdd (fMatAdd (fMatAdd s0 s1) s2) s3) p01) p02) p03) p12) p13) p23

/-- Checks all 10 `fRpowSharp` power witnesses ONCE (not 2,401×!). -/
def checkAllPows (kIv : FInt) (B : Box7) (powN : Fin 4 → FInt) (powP : Fin 6 → FInt) : Bool :=
  checkSinglePow kIv B 0 (powN 0) &&
  checkSinglePow kIv B 1 (powN 1) &&
  checkSinglePow kIv B 2 (powN 2) &&
  checkSinglePow kIv B 3 (powN 3) &&
  checkPairPow kIv B 0 1 (powP 0) &&
  checkPairPow kIv B 0 2 (powP 1) &&
  checkPairPow kIv B 0 3 (powP 2) &&
  checkPairPow kIv B 1 2 (powP 3) &&
  checkPairPow kIv B 1 3 (powP 4) &&
  checkPairPow kIv B 2 3 (powP 5)

lemma hessFk_W_sound {kIv : FInt} {B : Box7} {powN : Fin 4 → FInt} {powP : Fin 6 → FInt}
    {k : ℝ} {v : Fin 7 → ℝ}
    (hk : kIv.contains k) (hv : BoxContains B v)
    (hp : checkAllPows kIv B powN powP = true) :
    ∀ m n : Fin 7, (hessFk_W kIv B powN powP m n).contains (hessFk_7 k v m n) := by
  simp only [checkAllPows, Bool.and_eq_true] at hp
  have hs0 := checkSinglePow_sound hk hv hp.1.1.1.1.1.1.1.1.1
  have hs1 := checkSinglePow_sound hk hv hp.1.1.1.1.1.1.1.1.2
  have hs2 := checkSinglePow_sound hk hv hp.1.1.1.1.1.1.1.2
  have hs3 := checkSinglePow_sound hk hv hp.1.1.1.1.1.1.2
  have hp01 := checkPairPow_sound hk hv hp.1.1.1.1.1.2
  have hp02 := checkPairPow_sound hk hv hp.1.1.1.1.2
  have hp03 := checkPairPow_sound hk hv hp.1.1.1.2
  have hp12 := checkPairPow_sound hk hv hp.1.1.2
  have hp13 := checkPairPow_sound hk hv hp.1.2
  have hp23 := checkPairPow_sound hk hv hp.2
  intro m n; unfold hessFk_7 hessFk_W fMatAdd
  exact fAdd_sound (fAdd_sound (fAdd_sound (fAdd_sound (fAdd_sound (fAdd_sound (fAdd_sound
    (fAdd_sound (fAdd_sound (fSingleHessW_sound hk hv hs0 m n) (fSingleHessW_sound hk hv hs1 m n))
      (fSingleHessW_sound hk hv hs2 m n)) (fSingleHessW_sound hk hv hs3 m n))
    (fPairHessW_sound hk hv hp01.1 hp01.2 m n)) (fPairHessW_sound hk hv hp02.1 hp02.2 m n))
    (fPairHessW_sound hk hv hp03.1 hp03.2 m n)) (fPairHessW_sound hk hv hp12.1 hp12.2 m n))
    (fPairHessW_sound hk hv hp13.1 hp13.2 m n)) (fPairHessW_sound hk hv hp23.1 hp23.2 m n)

/-! ## Section 7: Congruence-Gershgorin Uniform Strict PD & Complete Tube Tile Checker -/

def all7 (p : Fin 7 → Bool) : Bool :=
  p 0 && p 1 && p 2 && p 3 && p 4 && p 5 && p 6

lemma all7_iff {p : Fin 7 → Bool} : all7 p = true ↔ ∀ i : Fin 7, p i = true := by
  unfold all7; simp only [Bool.and_eq_true]
  constructor
  · intro h i; fin_cases i <;> tauto
  · intro h; exact ⟨⟨⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩, h 5⟩, h 6⟩

def sum7Int (f : Fin 7 → Int) : Int := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6
def fSum7 (f : Fin 7 → FInt) : FInt :=
  fAdd (fAdd (fAdd (fAdd (fAdd (fAdd (f 0) (f 1)) (f 2)) (f 3)) (f 4)) (f 5)) (f 6)

lemma fSum7_sound {f : Fin 7 → FInt} {g : Fin 7 → ℝ} (h : ∀ i, (f i).contains (g i)) :
    (fSum7 f).contains (∑ i : Fin 7, g i) := by
  unfold fSum7; rw [Fin.sum_univ_seven]
  exact fAdd_sound (fAdd_sound (fAdd_sound (fAdd_sound (fAdd_sound (fAdd_sound
    (h 0) (h 1)) (h 2)) (h 3)) (h 4)) (h 5)) (h 6)

def fMag (a : FInt) : Int := max (Int.natAbs a.1 : Int) (Int.natAbs a.2 : Int)

lemma fMag_sound {a : FInt} {x : ℝ} (ha : a.contains x) : |x| ≤ fToReal (fMag a) := by
  have h1 : |fToReal a.1| ≤ fToReal (fMag a) := by
    unfold fMag fToReal; rw [abs_div, abs_of_pos fScale_pos]
    apply div_le_div_of_nonneg_right _ (le_of_lt fScale_pos)
    have : |(a.1 : ℝ)| = ((Int.natAbs a.1 : Int) : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]
    rw [this]; exact_mod_cast le_max_left (Int.natAbs a.1 : Int) (Int.natAbs a.2 : Int)
  have h2 : |fToReal a.2| ≤ fToReal (fMag a) := by
    unfold fMag fToReal; rw [abs_div, abs_of_pos fScale_pos]
    apply div_le_div_of_nonneg_right _ (le_of_lt fScale_pos)
    have : |(a.2 : ℝ)| = ((Int.natAbs a.2 : Int) : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]
    rw [this]; exact_mod_cast le_max_right (Int.natAbs a.1 : Int) (Int.natAbs a.2 : Int)
  rw [abs_le]; constructor
  · linarith [ha.1, (abs_le.mp h1).1]
  · linarith [ha.2, (abs_le.mp h2).2]

def checkPQDiagDom (P Q : Fin 7 → Fin 7 → Int) : Bool :=
  all7 fun i =>
    let diag := sum7Int fun k => P i k * Q k i
    let off := sum7Int fun j => if j = i then 0 else (Int.natAbs (sum7Int fun k => P i k * Q k j) : Int)
    decide (off < diag)

def checkCongruenceCore (P : Fin 7 → Fin 7 → Int) (H : Fin 7 → Fin 7 → FInt) : Bool :=
  let T : Fin 7 → Fin 7 → FInt := fun r b => fSum7 fun c => fScaleInt (P c b) (H r c)
  let M : Fin 7 → Fin 7 → FInt := fun a b => fSum7 fun r => fScaleInt (P r a) (T r b)
  all7 fun i =>
    let off := sum7Int fun j => if j = i then 0 else fMag (M i j)
    decide (off < (M i i).1)

private lemma diag_dom_injective (A : Matrix (Fin 7) (Fin 7) ℝ)
    (hdom : ∀ i : Fin 7, (∑ j : Fin 7, if j = i then 0 else |A i j|) < A i i) :
    Function.Injective (Matrix.toLin' A) := by
  intro u1 u2 heq
  by_contra hne
  let d : Fin 7 → ℝ := fun i => u1 i - u2 i
  have hd_zero : ∀ i : Fin 7, ∑ j : Fin 7, A i j * d j = 0 := by
    intro i
    have h1 := congrFun heq i
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] at h1
    calc ∑ j : Fin 7, A i j * (u1 j - u2 j)
        = (∑ j : Fin 7, A i j * u1 j) - (∑ j : Fin 7, A i j * u2 j) := by
          rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _; ring
      _ = 0 := sub_eq_zero.mpr h1
  have hne_d : ∃ k, d k ≠ 0 := by
    by_contra hall; push Not at hall; apply hne; funext k; linarith [hall k]
  rcases Finset.exists_max_image Finset.univ (fun i => |d i|) ⟨0, Finset.mem_univ 0⟩ with ⟨i0, _, hmax⟩
  have hdpos : 0 < |d i0| := by
    rcases hne_d with ⟨k, hk⟩; exact lt_of_lt_of_le (abs_pos.mpr hk) (hmax k (Finset.mem_univ k))
  have hsum_eq : A i0 i0 * d i0 = -(∑ j : Fin 7, if j = i0 then 0 else A i0 j * d j) := by
    have h0 := hd_zero i0
    have hsplit : ∑ j : Fin 7, A i0 j * d j =
        A i0 i0 * d i0 + ∑ j : Fin 7, if j = i0 then 0 else A i0 j * d j := by
      have : ∀ j : Fin 7, A i0 j * d j =
          (if j = i0 then A i0 i0 * d i0 else 0) + (if j = i0 then 0 else A i0 j * d j) := by
        intro j; split_ifs with hji <;> [rw [hji]; skip] <;> ring
      rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_add_distrib]
      rw [Finset.sum_ite_eq' Finset.univ i0 (fun _ => A i0 i0 * d i0), if_pos (Finset.mem_univ i0)]
    linarith
  have hApos : 0 < A i0 i0 :=
    lt_of_le_of_lt (Finset.sum_nonneg fun j _ => by split_ifs <;> [exact le_rfl; exact abs_nonneg _]) (hdom i0)
  have habs_lhs : |A i0 i0 * d i0| = A i0 i0 * |d i0| := by rw [abs_mul, abs_of_pos hApos]
  have habs_rhs : |∑ j : Fin 7, if j = i0 then 0 else A i0 j * d j| ≤
      (∑ j : Fin 7, if j = i0 then 0 else |A i0 j|) * |d i0| := by
    calc |∑ j : Fin 7, if j = i0 then 0 else A i0 j * d j|
        ≤ ∑ j : Fin 7, |if j = i0 then 0 else A i0 j * d j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin 7, if j = i0 then 0 else |A i0 j| * |d i0| := by
          apply Finset.sum_le_sum; intro j _
          split_ifs
          · simp
          · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hmax j (Finset.mem_univ j)) (abs_nonneg _)
      _ = (∑ j : Fin 7, if j = i0 then 0 else |A i0 j|) * |d i0| := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring
  have hlt : (∑ j : Fin 7, if j = i0 then 0 else |A i0 j|) * |d i0| < A i0 i0 * |d i0| :=
    mul_lt_mul_of_pos_right (hdom i0) hdpos
  rw [hsum_eq, abs_neg] at habs_lhs; linarith

private lemma surj_of_checkPQDiagDom (P Q : Fin 7 → Fin 7 → Int) (h : checkPQDiagDom P Q = true) :
    ∀ w : Fin 7 → ℝ, ∃ y : Fin 7 → ℝ, ∀ i : Fin 7, (∑ k : Fin 7, (P i k : ℝ) * y k) = w i := by
  have hall := all7_iff.mp h
  let A : Matrix (Fin 7) (Fin 7) ℝ := fun i j => ∑ k : Fin 7, (P i k : ℝ) * (Q k j : ℝ)
  have hdom : ∀ i : Fin 7, (∑ j : Fin 7, if j = i then 0 else |A i j|) < A i i := by
    intro i
    have hi := decide_eq_true_eq.mp (hall i)
    have hrow : ∀ j : Fin 7, A i j = ((sum7Int fun k => P i k * Q k j : Int) : ℝ) := by
      intro j; unfold A sum7Int; simp only [Fin.sum_univ_seven]; push_cast; ring
    have hterm : ∀ j : Fin 7,
        (if j = i then (0 : ℝ) else |A i j|) =
        ((if j = i then (0 : Int) else (Int.natAbs (sum7Int fun k => P i k * Q k j) : Int)) : ℝ) := by
      intro j; split_ifs
      · simp
      · rw [hrow j, ← Int.cast_abs, Int.abs_eq_natAbs]
    have hoff : (∑ j : Fin 7, if j = i then 0 else |A i j|) =
        ((sum7Int fun j => if j = i then (0 : Int) else Int.natAbs (sum7Int fun k => P i k * Q k j) : Int) : ℝ) := by
      simp_rw [hterm]; unfold sum7Int; simp only [Fin.sum_univ_seven]; push_cast; ring
    rw [hoff, hrow i]; exact_mod_cast hi
  have hsurj : Function.Surjective (Matrix.toLin' A) :=
    LinearMap.injective_iff_surjective.mp (diag_dom_injective A hdom)
  intro w; rcases hsurj w with ⟨z, hz⟩
  refine ⟨fun k => ∑ j : Fin 7, (Q k j : ℝ) * z j, fun i => ?_⟩
  have hzi := congrFun hz i
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, A] at hzi
  calc ∑ k : Fin 7, (P i k : ℝ) * (∑ j : Fin 7, (Q k j : ℝ) * z j)
      = ∑ k : Fin 7, ∑ j : Fin 7, (P i k : ℝ) * (Q k j : ℝ) * z j := by
        apply Finset.sum_congr rfl; intro k _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    _ = ∑ j : Fin 7, ∑ k : Fin 7, (P i k : ℝ) * (Q k j : ℝ) * z j := Finset.sum_comm
    _ = ∑ j : Fin 7, (∑ k : Fin 7, (P i k : ℝ) * (Q k j : ℝ)) * z j := by
        apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_mul]
    _ = w i := hzi

private lemma quad_pos_of_symm_diag_dom (A : Fin 7 → Fin 7 → ℝ)
    (hsym : ∀ i j, A i j = A j i)
    (hdom : ∀ i : Fin 7, (∑ j : Fin 7, if j = i then 0 else |A i j|) < A i i)
    (y : Fin 7 → ℝ) (hy : ∃ k, y k ≠ 0) :
    0 < ∑ i : Fin 7, ∑ j : Fin 7, y i * A i j * y j := by
  have hterm : ∀ i j : Fin 7,
      (if j = i then A i i * y i ^ 2 else -(|A i j| * (y i ^ 2 + y j ^ 2) / 2)) ≤ y i * A i j * y j := by
    intro i j; split_ifs with hji
    · rw [hji]; linarith [show y i * A i i * y i = A i i * y i ^ 2 by ring]
    · have h1 : -(|A i j| * (|y i| * |y j|)) ≤ y i * A i j * y j := by
        have hle := neg_abs_le (y i * A i j * y j); rw [abs_mul, abs_mul] at hle; linarith
      have h2 : |y i| * |y j| ≤ (y i ^ 2 + y j ^ 2) / 2 := by
        have := sq_nonneg (|y i| - |y j|); rw [sub_sq, sq_abs, sq_abs] at this; linarith
      have h3 : |A i j| * (|y i| * |y j|) ≤ |A i j| * ((y i ^ 2 + y j ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      linarith
  have hsum_le :
      ∑ i : Fin 7, ∑ j : Fin 7,
        (if j = i then A i i * y i ^ 2 else -(|A i j| * (y i ^ 2 + y j ^ 2) / 2)) ≤
      ∑ i : Fin 7, ∑ j : Fin 7, y i * A i j * y j :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
  have hrewrite :
      ∑ i : Fin 7, ∑ j : Fin 7,
        (if j = i then A i i * y i ^ 2 else -(|A i j| * (y i ^ 2 + y j ^ 2) / 2)) =
      ∑ i : Fin 7, (A i i - ∑ j : Fin 7, if j = i then 0 else |A i j|) * y i ^ 2 := by
    have h1 : ∀ i : Fin 7, ∑ j : Fin 7,
        (if j = i then A i i * y i ^ 2 else -(|A i j| * (y i ^ 2 + y j ^ 2) / 2)) =
        A i i * y i ^ 2 - (∑ j : Fin 7, if j = i then 0 else |A i j| * y i ^ 2 / 2) -
        (∑ j : Fin 7, if j = i then 0 else |A i j| * y j ^ 2 / 2) := by
      intro i
      have : ∀ j : Fin 7,
          (if j = i then A i i * y i ^ 2 else -(|A i j| * (y i ^ 2 + y j ^ 2) / 2)) =
          (if j = i then A i i * y i ^ 2 else 0) -
          (if j = i then 0 else |A i j| * y i ^ 2 / 2) -
          (if j = i then 0 else |A i j| * y j ^ 2 / 2) := by intro j; split_ifs <;> ring
      simp_rw [this, Finset.sum_sub_distrib]
      rw [Finset.sum_ite_eq' Finset.univ i (fun _ => A i i * y i ^ 2), if_pos (Finset.mem_univ i)]
    simp_rw [h1, Finset.sum_sub_distrib]
    have hswap :
        (∑ i : Fin 7, ∑ j : Fin 7, if j = i then 0 else |A i j| * y j ^ 2 / 2) =
        (∑ i : Fin 7, ∑ j : Fin 7, if j = i then 0 else |A i j| * y i ^ 2 / 2) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
      by_cases hji : j = i
      · subst hji; simp
      · have hij : i ≠ j := Ne.symm hji; rw [hsym j i]; simp [hji, hij]
    rw [hswap, sub_sub, ← Finset.sum_add_distrib]
    have hcomb : ∀ i : Fin 7,
        (∑ j : Fin 7, if j = i then 0 else |A i j| * y i ^ 2 / 2) +
        (∑ j : Fin 7, if j = i then 0 else |A i j| * y i ^ 2 / 2) =
        (∑ j : Fin 7, if j = i then 0 else |A i j|) * y i ^ 2 := by
      intro i; rw [← Finset.sum_add_distrib, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring
    simp_rw [hcomb, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [hrewrite] at hsum_le
  have hpos : 0 < ∑ i : Fin 7, (A i i - ∑ j : Fin 7, if j = i then 0 else |A i j|) * y i ^ 2 := by
    rcases hy with ⟨k, hk⟩
    apply Finset.sum_pos'
    · intro i _; exact mul_nonneg (le_of_lt (sub_pos.mpr (hdom i))) (sq_nonneg _)
    · exact ⟨k, Finset.mem_univ k, mul_pos (sub_pos.mpr (hdom k)) (sq_pos_of_ne_zero hk)⟩
  linarith

private lemma strict_pd_of_core
    (P Q : Fin 7 → Fin 7 → Int) (Hiv : Fin 7 → Fin 7 → FInt) (Hv : Fin 7 → Fin 7 → ℝ)
    (hpq : checkPQDiagDom P Q = true)
    (hcore : checkCongruenceCore P Hiv = true)
    (hsym : ∀ r c, Hv r c = Hv c r)
    (hcont : ∀ r c, (Hiv r c).contains (Hv r c)) :
    ∀ w : Fin 7 → ℝ, (∃ k, w k ≠ 0) →
      0 < ∑ m : Fin 7, ∑ n : Fin 7, w m * Hv m n * w n := by
  let A : Fin 7 → Fin 7 → ℝ := fun i j =>
    ∑ r : Fin 7, (P r i : ℝ) * (∑ c : Fin 7, (P c j : ℝ) * Hv r c)
  have hAsym : ∀ i j, A i j = A j i := by
    intro i j; unfold A
    calc ∑ r : Fin 7, (P r i : ℝ) * (∑ c : Fin 7, (P c j : ℝ) * Hv r c)
        = ∑ r : Fin 7, ∑ c : Fin 7, (P r i : ℝ) * ((P c j : ℝ) * Hv r c) := by
          apply Finset.sum_congr rfl; intro r _; rw [Finset.mul_sum]
      _ = ∑ c : Fin 7, ∑ r : Fin 7, (P r i : ℝ) * ((P c j : ℝ) * Hv r c) := Finset.sum_comm
      _ = ∑ c : Fin 7, (P c j : ℝ) * (∑ r : Fin 7, (P r i : ℝ) * Hv c r) := by
          apply Finset.sum_congr rfl; intro c _; rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro r _; rw [hsym r c]; ring
  let Miv : Fin 7 → Fin 7 → FInt := fun a b =>
    fSum7 fun r => fScaleInt (P r a) (fSum7 fun c => fScaleInt (P c b) (Hiv r c))
  have hM_sound : ∀ a b : Fin 7, (Miv a b).contains (A a b) := fun a b =>
    fSum7_sound fun r => fScaleInt_sound (P r a)
      (fSum7_sound fun c => fScaleInt_sound (P c b) (hcont r c))
  have hall : ∀ i : Fin 7, (sum7Int fun j => if j = i then 0 else fMag (Miv i j)) < (Miv i i).1 := by
    intro i; unfold checkCongruenceCore at hcore
    exact decide_eq_true_eq.mp (all7_iff.mp hcore i)
  have hdomA : ∀ i : Fin 7, (∑ j : Fin 7, if j = i then 0 else |A i j|) < A i i := by
    intro i
    have hdiag := (hM_sound i i).1
    have hoff_le : (∑ j : Fin 7, if j = i then 0 else |A i j|) ≤
        fToReal (sum7Int fun j => if j = i then 0 else fMag (Miv i j)) := by
      unfold sum7Int; simp only [Fin.sum_univ_seven, fToReal_add]
      have hle : ∀ j : Fin 7, (if j = i then (0 : ℝ) else |A i j|) ≤
          fToReal (if j = i then 0 else fMag (Miv i j)) := by
        intro j; split_ifs
        · simp [fToReal_zero]
        · exact fMag_sound (hM_sound i j)
      linarith [hle 0, hle 1, hle 2, hle 3, hle 4, hle 5, hle 6]
    have hlt_int : fToReal (sum7Int fun j => if j = i then 0 else fMag (Miv i j)) < fToReal (Miv i i).1 := by
      unfold fToReal; exact div_lt_div_of_pos_right (by exact_mod_cast hall i) fScale_pos
    linarith
  intro w hw
  rcases surj_of_checkPQDiagDom P Q hpq w with ⟨y, hy⟩
  have hy_nz : ∃ k, y k ≠ 0 := by
    by_contra hall0; push Not at hall0
    rcases hw with ⟨m, hm⟩; have := hy m; simp [hall0] at this; exact hm this.symm
  have hpos := quad_pos_of_symm_diag_dom A hAsym hdomA y hy_nz
  have hquad_eq :
      (∑ i : Fin 7, ∑ j : Fin 7, y i * A i j * y j) =
      (∑ m : Fin 7, ∑ n : Fin 7, w m * Hv m n * w n) := by
    have hstep1 : ∀ i : Fin 7,
        (∑ j : Fin 7, y i * A i j * y j) =
        ∑ r : Fin 7, (P r i : ℝ) * y i * (∑ c : Fin 7, Hv r c * w c) := by
      intro i
      have hA : ∀ j : Fin 7, y i * A i j * y j =
          ∑ r : Fin 7, ∑ c : Fin 7, ((P r i : ℝ) * y i) * (Hv r c * ((P c j : ℝ) * y j)) := by
        intro j; simp only [A]; rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro r _
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro c _; ring
      simp_rw [hA]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r _; rw [Finset.sum_comm]
      calc (∑ c : Fin 7, ∑ j : Fin 7, (P r i : ℝ) * y i * (Hv r c * ((P c j : ℝ) * y j)))
          = ∑ c : Fin 7, ((P r i : ℝ) * y i) * (Hv r c * (∑ j : Fin 7, (P c j : ℝ) * y j)) := by
              apply Finset.sum_congr rfl; intro c _; rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ = ((P r i : ℝ) * y i) * (∑ c : Fin 7, Hv r c * w c) := by
              rw [← Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro c _; rw [hy c]
    simp_rw [hstep1]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    rw [← Finset.sum_mul, hy r, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro c _; ring
  linarith

/-! ### Complete Certified Tube Tile Verifier (`checkTubeTile`) & Soundness Theorem! -/

/-- Interval enclosure of `fpCP q` for `q ∈ qIv ⊂ (0, 1)`. -/
def fpCP_iv (qIv : FInt) : Box7 :=
  let q2 := fSq qIv
  let s := fSqrt (fSub fOne q2)
  let t := fSqrt (fAdd fOne q2)
  let invS := fInvPos s
  let invT := fInvPos t
  let invST := fMul invS invT
  let inv1pq := fInvPos (fAdd fOne qIv)
  let sOverT1pq := fMul (fMul s invT) inv1pq
  fun
  | ⟨0, _⟩ => fMul t invS
  | ⟨1, _⟩ => fNeg (fMul s invT)
  | ⟨2, _⟩ => fScaleInt (-2) (fMul qIv invST)
  | ⟨3, _⟩ => fMul q2 invST
  | ⟨4, _⟩ => fNeg (fMul qIv invST)
  | ⟨5, _⟩ => fNeg (fMul qIv sOverT1pq)
  | ⟨6, _⟩ => sOverT1pq

lemma fpCP_iv_sound {qIv : FInt} {q : ℝ}
    (hq0 : 0 < qIv.1) (hq1 : qIv.2 < FScale) (hq : qIv.contains q) :
    BoxContains (fpCP_iv qIv) (fpCP q) := by
  have hqle_int : qIv.1 ≤ qIv.2 := by
    have := le_trans hq.1 hq.2; unfold fToReal at this
    exact_mod_cast (div_le_div_iff_of_pos_right fScale_pos).mp this
  have hq2 := fSq_sound hq
  have h1mq2 := fSub_sound fOne_sound hq2
  have h1pq2 := fAdd_sound fOne_sound hq2
  have hq2_lt : (fSq qIv).2 < FScale := by
    unfold fSq
    have hnot : ¬ qIv.2 < 0 := by omega
    rw [if_neg hnot, if_pos hq0]
    unfold cdiv
    have hle : qIv.2 ≤ FScale - 1 := by omega
    have hnn : 0 ≤ qIv.2 := by omega
    have h1 : qIv.2 * qIv.2 ≤ FScale * (FScale - 1) := by nlinarith [fScale_int_pos]
    have h2 : -(FScale * (FScale - 1)) ≤ -(qIv.2 * qIv.2) := by omega
    have h3 : Int.ediv (-(FScale * (FScale - 1))) FScale ≤ Int.ediv (-(qIv.2 * qIv.2)) FScale :=
      Int.ediv_le_ediv fScale_int_pos h2
    have h4 : Int.ediv (-(FScale * (FScale - 1))) FScale = -(FScale - 1) := by decide
    omega
  have hsub_pos : 0 < (fSub fOne (fSq qIv)).1 := by unfold fSub fOne; dsimp only; omega
  have h1mq2_nn : 0 ≤ (fSub fOne (fSq qIv)).1 := le_of_lt hsub_pos
  have hadd_pos : 1 ≤ (fAdd fOne (fSq qIv)).1 := by
    have hsq_nn : 0 ≤ (fSq qIv).1 := by
      unfold fSq; rw [if_neg (by omega), if_pos hq0]
      exact Int.ediv_nonneg (mul_self_nonneg _) (le_of_lt fScale_int_pos)
    unfold fAdd fOne; dsimp only; linarith [fScale_int_pos]
  have h1pq2_nn : 0 ≤ (fAdd fOne (fSq qIv)).1 := by omega
  have hs := fSqrt_sound h1mq2_nn h1mq2
  have ht := fSqrt_sound h1pq2_nn h1pq2
  have hs_pos : 0 < (fSqrt (fSub fOne (fSq qIv))).1 := by
    unfold fSqrt; rw [if_neg (not_lt.mpr h1mq2_nn)]; dsimp only
    have hnat_pos : 1 ≤ (fSub fOne (fSq qIv)).1.toNat * (2 ^ 50 : Nat) := by
      have : 1 ≤ (fSub fOne (fSq qIv)).1.toNat := by omega
      have : (1 : Nat) ≤ 2 ^ 50 := by norm_num
      nlinarith
    have hsqrt_pos : 1 ≤ Nat.sqrt ((fSub fOne (fSq qIv)).1.toNat * (2 ^ 50 : Nat)) :=
      Nat.le_sqrt.mpr (by simpa using hnat_pos)
    omega
  have ht_pos : 0 < (fSqrt (fAdd fOne (fSq qIv))).1 := by
    unfold fSqrt; rw [if_neg (not_lt.mpr h1pq2_nn)]; dsimp only
    have hnat_pos : 1 ≤ (fAdd fOne (fSq qIv)).1.toNat * (2 ^ 50 : Nat) := by
      have : 1 ≤ (fAdd fOne (fSq qIv)).1.toNat := by omega
      have : (1 : Nat) ≤ 2 ^ 50 := by norm_num
      nlinarith
    have hsqrt_pos : 1 ≤ Nat.sqrt ((fAdd fOne (fSq qIv)).1.toNat * (2 ^ 50 : Nat)) :=
      Nat.le_sqrt.mpr (by simpa using hnat_pos)
    omega
  have h1pq_pos : 0 < (fAdd fOne qIv).1 := by
    unfold fAdd fOne; dsimp only; linarith [fScale_int_pos, hq0]
  have hinvS := fInvPos_sound hs_pos hs
  have hinvT := fInvPos_sound ht_pos ht
  have hinvST := fMul_sound hinvS hinvT
  have hinv1pq := fInvPos_sound h1pq_pos (fAdd_sound fOne_sound hq)
  have hsOver := fMul_sound (fMul_sound hs hinvT) hinv1pq
  intro m; fin_cases m <;> dsimp only [fpCP_iv, fpCP]
  · convert fMul_sound ht hinvS using 1; ring
  · convert fNeg_sound (fMul_sound hs hinvT) using 1; ring
  · convert fScaleInt_sound (-2) (fMul_sound hq hinvST) using 1; push_cast; ring
  · convert fMul_sound hq2 hinvST using 1; ring
  · convert fNeg_sound (fMul_sound hq hinvST) using 1; ring
  · convert fNeg_sound (fMul_sound hq hsOver) using 1; rw [div_eq_mul_inv, mul_inv]; ring
  · convert hsOver using 1; rw [div_eq_mul_inv, mul_inv]; ring

def boxSubset (A B : Box7) : Bool :=
  all7 fun m => decide ((B m).1 ≤ (A m).1 ∧ (A m).2 ≤ (B m).2)

lemma boxContains_of_subset {A B : Box7} {v : Fin 7 → ℝ}
    (hsub : boxSubset A B = true) (hv : BoxContains A v) : BoxContains B v := by
  intro m
  have hm := decide_eq_true_eq.mp (all7_iff.mp hsub m)
  exact ⟨le_trans (fToReal_mono hm.1) (hv m).1, le_trans (hv m).2 (fToReal_mono hm.2)⟩

/-- Self-contained certificate data for one continuous-`k` inner-basin tube tile.
    `powN`, `powP`, and `H` are untrusted precomputed interval witnesses, verified sound
    by `checkAllPows` (10 single `fRpowSharp` calls) and `checkHessSub` (49 integer checks)
    so the pure Lean kernel never recomputes `fRpowSharp` inside congruence multiplication! -/
structure TubeTileData where
  kIv : FInt
  qIv : FInt
  box : Box7
  powN : Fin 4 → FInt
  powP : Fin 6 → FInt
  H : Fin 7 → Fin 7 → FInt
  P : Fin 7 → Fin 7 → Int
  Q : Fin 7 → Fin 7 → Int

def checkHessSub (Hcalc Hcert : Fin 7 → Fin 7 → FInt) : Bool :=
  all7 fun m => all7 fun n => fSubIv (Hcalc m n) (Hcert m n)

/-- Pure-kernel computable checker certifying ALL 4 inner-basin tube obligations on `tile`:
    1. `0 < kIv.1`, `0 < qIv.1 ≤ qIv.2 < 1`, and monotone brackets `g_{k_hi}(q_lo) > 0`, `g_{k_lo}(q_hi) < 0`
    2. `fpCP_iv qIv ⊆ box` (every `v*_FP(k)` for `k ∈ kIv` lies in `box`)
    3. `checkNonCollidingIv box = true` and `checkPQDiagDom P Q = true`
    4. `checkAllPows` + `checkHessSub (hessFk_W ...) tile.H` + `checkCongruenceCore tile.P tile.H` (`H_v F_k > 0` uniformly!) -/
def checkTubeTile (tile : TubeTileData) : Bool :=
  let kLo := tile.kIv.1; let kHi := tile.kIv.2
  let qLo := tile.qIv.1; let qHi := tile.qIv.2
  if !(decide (0 < kLo ∧ kLo ≤ kHi ∧ 0 < qLo ∧ qLo ≤ qHi ∧ qHi < FScale)) then false
  else
    let halfIv : FInt := (FHalf, FHalf)
    match fRpowSharp (fSub fOne (qLo, qLo)) (fAdd (kHi, kHi) fOne),
          fRpowSharp halfIv (kLo, kLo),
          fRpowSharp (fSub fOne (qHi, qHi)) (fAdd (kLo, kLo) fOne),
          fRpowSharp halfIv (kHi, kHi) with
    | some t1Lo, some twoMkLo, some t1Hi, some twoMkHi =>
      let rhsLo := fMul (fAdd (2 * FScale, 2 * FScale) twoMkLo) (qLo, qLo)
      let rhsHi := fMul (fAdd (2 * FScale, 2 * FScale) twoMkHi) (qHi, qHi)
      if !(decide (rhsLo.2 < t1Lo.1 ∧ t1Hi.2 < rhsHi.1)) then false
      else if !(boxSubset (fpCP_iv tile.qIv) tile.box) then false
      else if !(checkNonCollidingIv tile.box) then false
      else if !(checkPQDiagDom tile.P tile.Q) then false
      else if !(checkAllPows tile.kIv tile.box tile.powN tile.powP) then false
      else if !(checkHessSub (hessFk_W tile.kIv tile.box tile.powN tile.powP) tile.H) then false
      else checkCongruenceCore tile.P tile.H
    | _, _, _, _ => false

private lemma boxContains_convex {B : Box7} {v0 v1 : Fin 7 → ℝ}
    (h0 : BoxContains B v0) (h1 : BoxContains B v1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    BoxContains B (line7 v0 (fun m => v1 m - v0 m) t) := by
  intro m; have hm0 := h0 m; have hm1 := h1 m
  unfold line7 FInt.contains; constructor <;> nlinarith [hm0.1, hm0.2, hm1.1, hm1.2, ht0, ht1]

private lemma unique_minimizer_in_box_k {k : ℝ} {B : Box7}
    (hpd : ∀ v : Fin 7 → ℝ, BoxContains B v → NonColliding7 v ∧
      ∀ w : Fin 7 → ℝ, (∃ j, w j ≠ 0) → 0 < ∑ m : Fin 7, ∑ n : Fin 7, w m * hessFk_7 k v m n * w n)
    {v0 : Fin 7 → ℝ} (hv0 : BoxContains B v0) (hg0 : ∀ m, gradFk_7 k v0 m = 0) :
    ∀ v : Fin 7 → ℝ, BoxContains B v →
      FkStereo7 k v0 ≤ FkStereo7 k v ∧ (FkStereo7 k v = FkStereo7 k v0 ↔ v = v0) := by
  intro v hv
  by_cases hveq : v = v0
  · subst hveq; exact ⟨le_refl _, by simp⟩
  have hstrict : FkStereo7 k v0 < FkStereo7 k v := by
    have hw_nz : ∃ j, v j - v0 j ≠ 0 := by
      by_contra hall; push Not at hall; apply hveq; funext j; linarith [hall j]
    let w : Fin 7 → ℝ := fun m => v m - v0 m
    let φ : ℝ → ℝ := fun s => FkStereo7 k (line7 v0 w s)
    let g : ℝ → ℝ := fun s => ∑ m : Fin 7, gradFk_7 k (line7 v0 w s) m * w m
    have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (g t) t := fun t ht =>
      FkStereo7_hasDerivAt_line k v0 w t (hpd _ (boxContains_convex hv0 hv ht.1 ht.2)).1
    have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt g (∑ m : Fin 7, ∑ n : Fin 7, w m * hessFk_7 k (line7 v0 w t) m n * w n) t :=
      fun t ht => gradFk_7_hasDerivAt_line k v0 w t (hpd _ (boxContains_convex hv0 hv ht.1 ht.2)).1
    have hg_mono : StrictMonoOn g (Set.Icc 0 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      · exact fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
      · intro t ht
        have hti : t ∈ Set.Icc (0 : ℝ) 1 := by
          rw [interior_Icc] at ht; exact Set.Ioo_subset_Icc_self ht
        rw [(hg_deriv t hti).deriv]
        exact (hpd _ (boxContains_convex hv0 hv hti.1 hti.2)).2 w hw_nz
    have hline0 : line7 v0 w 0 = v0 := by funext m; simp [line7]
    have hline1 : line7 v0 w 1 = v := by funext m; simp [line7, w]
    have hg0_eq : g 0 = 0 := by simp [g, hline0, hg0]
    have hφ_mono : StrictMonoOn φ (Set.Icc 0 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      · exact fun t ht => (hφ_deriv t ht).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hti : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
        rw [(hφ_deriv t hti).deriv, ← hg0_eq]
        exact hg_mono (by simp) hti ht.1
    have hlt := hφ_mono (by simp) (by simp) (by norm_num : (0 : ℝ) < 1)
    have h0 : φ 0 = FkStereo7 k v0 := by simp [φ, hline0]
    have h1 : φ 1 = FkStereo7 k v := by simp [φ, hline1]
    linarith
  exact ⟨le_of_lt hstrict, ⟨fun h => absurd h (ne_of_gt hstrict), fun h => absurd h hveq⟩⟩

/-- **HEADLINE CONTINUOUS-`s` INNER-BASIN TUBE TILE THEOREM:**
    Whenever `checkTubeTile tile = true` (verifiable by pure kernel `rfl`!),
    for EVERY real `k ∈ tile.kIv` (`s = 2k`):
      1. The exact Square Pyramid `fpCP (qStar k)` lies inside `tile.box`, AND
      2. `fpCP (qStar k)` is the STRICT UNIQUE MINIMIZER of `FkStereo7 k` on `tile.box`! -/
theorem riesz_continuous_s_tube_tile_unique (tile : TubeTileData)
    (hok : checkTubeTile tile = true) :
    ∀ k : ℝ, tile.kIv.contains k →
      BoxContains tile.box (fpCP (qStar k)) ∧
      ∀ v : Fin 7 → ℝ, BoxContains tile.box v →
        FkStereo7 k (fpCP (qStar k)) ≤ FkStereo7 k v ∧
        (FkStereo7 k v = FkStereo7 k (fpCP (qStar k)) ↔ v = fpCP (qStar k)) := by
  unfold checkTubeTile at hok; dsimp only at hok
  set kLo := tile.kIv.1; set kHi := tile.kIv.2
  set qLo := tile.qIv.1; set qHi := tile.qIv.2
  by_cases hord : 0 < kLo ∧ kLo ≤ kHi ∧ 0 < qLo ∧ qLo ≤ qHi ∧ qHi < FScale
  · simp only [decide_eq_true hord, Bool.not_true, Bool.false_eq_true, ite_false] at hok
    cases h1 : fRpowSharp (fSub fOne (qLo, qLo)) (fAdd (kHi, kHi) fOne) with
    | none => rw [h1] at hok; cases hok
    | some t1Lo =>
      rw [h1] at hok
      cases h2 : fRpowSharp (FHalf, FHalf) (kLo, kLo) with
      | none => rw [h2] at hok; cases hok
      | some twoMkLo =>
        rw [h2] at hok
        cases h3 : fRpowSharp (fSub fOne (qHi, qHi)) (fAdd (kLo, kLo) fOne) with
        | none => rw [h3] at hok; cases hok
        | some t1Hi =>
          rw [h3] at hok
          cases h4 : fRpowSharp (FHalf, FHalf) (kHi, kHi) with
          | none => rw [h4] at hok; cases hok
          | some twoMkHi =>
            rw [h4] at hok; dsimp only at hok
            set rhsLo := fMul (fAdd (2 * FScale, 2 * FScale) twoMkLo) (qLo, qLo)
            set rhsHi := fMul (fAdd (2 * FScale, 2 * FScale) twoMkHi) (qHi, qHi)
            by_cases hbr : rhsLo.2 < t1Lo.1 ∧ t1Hi.2 < rhsHi.1
            · simp only [decide_eq_true hbr, Bool.not_true, Bool.false_eq_true, ite_false] at hok
              by_cases hsub : boxSubset (fpCP_iv tile.qIv) tile.box = true
              · simp only [hsub, Bool.not_true, Bool.false_eq_true, ite_false] at hok
                by_cases hnc : checkNonCollidingIv tile.box = true
                · simp only [hnc, Bool.not_true, Bool.false_eq_true, ite_false] at hok
                  by_cases hpq : checkPQDiagDom tile.P tile.Q = true
                  · simp only [hpq, Bool.not_true, Bool.false_eq_true, ite_false] at hok
                    by_cases hpows : checkAllPows tile.kIv tile.box tile.powN tile.powP = true
                    · simp only [hpows, Bool.not_true, Bool.false_eq_true, ite_false] at hok
                      by_cases hhsub : checkHessSub (hessFk_W tile.kIv tile.box tile.powN tile.powP) tile.H = true
                      · simp only [hhsub, Bool.not_true, Bool.false_eq_true, ite_false] at hok
                        -- All obligations extracted! Now deduce the theorem for every k ∈ tile.kIv!
                        intro k hk
                        have hklo_pos : 0 < fToReal kLo := fToReal_pos_of_pos hord.1
                        have hk_pos : 0 < k := lt_of_lt_of_le hklo_pos hk.1
                        have hqlo_pos : 0 < fToReal qLo := fToReal_pos_of_pos hord.2.2.1
                        have hqhi_lt1 : fToReal qHi < 1 := by
                          have : fToReal qHi < fToReal FScale := by
                            unfold fToReal; exact div_lt_div_of_pos_right (by exact_mod_cast hord.2.2.2.2) fScale_pos
                          rwa [fToReal_one] at this
                        have hqle : fToReal qLo ≤ fToReal qHi := fToReal_mono hord.2.2.2.1
                        have h2c : FInt.contains (2 * FScale, 2 * FScale) (2 : ℝ) := by
                          have : fToReal (2 * FScale) = 2 := by rw [fToReal_mul_int, fToReal_one]; norm_num
                          exact ⟨by rw [this], by rw [this]⟩
                        have hhalfc : FInt.contains (FHalf, FHalf) (1 / 2 : ℝ) := by
                          exact ⟨by rw [fHalf_cast], by rw [fHalf_cast]⟩
                        have ht1Lo := fRpowSharp_sound h1
                          (fSub_sound fOne_sound (fConst_sound qLo)) (fAdd_sound (fConst_sound kHi) fOne_sound)
                        have h2mkLo := fRpowSharp_sound h2 hhalfc (fConst_sound kLo)
                        have hrhsLo : rhsLo.contains ((2 + (1 / 2 : ℝ) ^ fToReal kLo) * fToReal qLo) :=
                          fMul_sound (fAdd_sound h2c h2mkLo) (fConst_sound qLo)
                        have ht1Hi := fRpowSharp_sound h3
                          (fSub_sound fOne_sound (fConst_sound qHi)) (fAdd_sound (fConst_sound kLo) fOne_sound)
                        have h2mkHi := fRpowSharp_sound h4 hhalfc (fConst_sound kHi)
                        have hrhsHi : rhsHi.contains ((2 + (1 / 2 : ℝ) ^ fToReal kHi) * fToReal qHi) :=
                          fMul_sound (fAdd_sound h2c h2mkHi) (fConst_sound qHi)
                        have hlb : (2 + (1 / 2 : ℝ) ^ fToReal kLo) * fToReal qLo < (1 - fToReal qLo) ^ (fToReal kHi + 1) := by
                          have hlt : fToReal rhsLo.2 < fToReal t1Lo.1 := by
                            unfold fToReal; exact div_lt_div_of_pos_right (by exact_mod_cast hbr.1) fScale_pos
                          linarith [hrhsLo.2, ht1Lo.1]
                        have hub : (1 - fToReal qHi) ^ (fToReal kLo + 1) < (2 + (1 / 2 : ℝ) ^ fToReal kHi) * fToReal qHi := by
                          have hlt : fToReal t1Hi.2 < fToReal rhsHi.1 := by
                            unfold fToReal; exact div_lt_div_of_pos_right (by exact_mod_cast hbr.2) fScale_pos
                          linarith [ht1Hi.2, hrhsHi.1]
                        have hqmem : tile.qIv.contains (qStar k) :=
                          qStar_mem_Icc_of_brackets hklo_pos hk.1 hk.2 hqlo_pos hqhi_lt1 hqle hlb hub
                        have hfp_in : BoxContains tile.box (fpCP (qStar k)) :=
                          boxContains_of_subset hsub (fpCP_iv_sound hord.2.2.1 hord.2.2.2.2 hqmem)
                        have hHcont : ∀ v : Fin 7 → ℝ, BoxContains tile.box v →
                            ∀ m n : Fin 7, (tile.H m n).contains (hessFk_7 k v m n) := fun v hv m n =>
                          fSubIv_contains (all7_iff.mp (all7_iff.mp hhsub m) n)
                            (hessFk_W_sound hk hv hpows m n)
                        have hpd : ∀ v : Fin 7 → ℝ, BoxContains tile.box v →
                            NonColliding7 v ∧
                            ∀ w : Fin 7 → ℝ, (∃ j, w j ≠ 0) →
                              0 < ∑ m : Fin 7, ∑ n : Fin 7, w m * hessFk_7 k v m n * w n := fun v hv =>
                          ⟨nonColliding7_of_check hv hnc,
                           strict_pd_of_core tile.P tile.Q tile.H (hessFk_7 k v) hpq hok (hessFk_7_symm k v)
                             (hHcont v hv)⟩
                        exact ⟨hfp_in, unique_minimizer_in_box_k hpd hfp_in (gradFk_7_fpCP_zero hk_pos)⟩
                      · simp only [Bool.eq_false_iff.mpr hhsub, Bool.not_false, ite_true] at hok; cases hok
                    · simp only [Bool.eq_false_iff.mpr hpows, Bool.not_false, ite_true] at hok; cases hok
                  · simp only [Bool.eq_false_iff.mpr hpq, Bool.not_false, ite_true] at hok; cases hok
                · simp only [Bool.eq_false_iff.mpr hnc, Bool.not_false, ite_true] at hok; cases hok
              · simp only [Bool.eq_false_iff.mpr hsub, Bool.not_false, ite_true] at hok; cases hok
            · simp only [decide_eq_false hbr, Bool.not_false, ite_true] at hok; cases hok
  · simp only [decide_eq_false hord, Bool.not_false, ite_true] at hok; cases hok

end RieszContinuousS.ContinuousEnergy
