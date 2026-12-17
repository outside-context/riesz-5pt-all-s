import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import RieszContinuousS.ContinuousEnergy
import RieszContinuousS.HalfLine40Scalar
import RieszContinuousS.RigorousExpLog
import RieszContinuousS.KernelRfl

/-!
# RieszContinuousS.HalfLine40Geom

**100% Pure-Kernel Lean `v4.36.0` 3D Sphere Geometry, Gram Localization (`t ≤ 0.16`),
and Weighted-Entropy Valley Exclusion (`sin d < 0.20`) for ALL `s ≥ 40` (`k ≥ 20`)**
(`0 sorry`, `0 native_decide`, strictly `[propext, Classical.choice, Quot.sound]`).

Formalizes Sections 3–5 of the Two-Pair Quantitative Symmetrization proof:
1. 3D vector algebra (`add3`, `sub3`, `smul3`, `cross3`, `norm3`, `IsOrtho3`),
   `squarePyramid q`, exact identity `FkSphere k (squarePyramid q) = Mk k q`,
   and explicit `O(3)` frame construction (`ortho_of_frame`).
2. Section 3 (`dot_lt_085`, `sum_pos_dots_lt_010`, `avg2_dot_lt_005`, `avg4_dot_lt_00152`).
3. Section 4 (`gram_sum_sq_ge_five_thirds`, `gram_sum_ge_neg_five_halves`,
   and the 3-row finite bootstrap proving `0 < t ≤ 16 / 100` for the minimum-midpoint pair).
4. Section 5 (`entropy_vertex_min`, `largest_gap_sin_d_lt_020`): weighted-entropy exclusion
   of the non-square Tammes valley, proving `sin d < 1 / 5` for the largest cyclic gap!
-/

namespace RieszContinuousS.HalfLine40Geom

set_option maxHeartbeats 1200000

open RieszContinuousS.ContinuousEnergy
open RieszContinuousS.HalfLine40Scalar
open RieszContinuousS.RigorousExpLog

/-! ## Section 1: 3D Vector Algebra, `IsOrtho3`, and `squarePyramid` -/

def add3 (a b : Vec3) : Vec3 := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
def sub3 (a b : Vec3) : Vec3 := (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)
def neg3 (a : Vec3) : Vec3 := (-a.1, -a.2.1, -a.2.2)
def smul3 (c : ℝ) (a : Vec3) : Vec3 := (c * a.1, c * a.2.1, c * a.2.2)
def cross3 (a b : Vec3) : Vec3 :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1,
   a.2.2 * b.1 - a.1 * b.2.2,
   a.1 * b.2.1 - a.2.1 * b.1)
noncomputable def norm3 (a : Vec3) : ℝ := Real.sqrt (normSq3 a)

def IsOrtho3 (R : Vec3 → Vec3) : Prop :=
  ∀ u v : Vec3, dot3 (R u) (R v) = dot3 u v

lemma dot3_comm (a b : Vec3) : dot3 a b = dot3 b a := by unfold dot3; ring
lemma dot3_add_left (a b c : Vec3) : dot3 (add3 a b) c = dot3 a c + dot3 b c := by unfold dot3 add3; ring
lemma dot3_add_right (a b c : Vec3) : dot3 a (add3 b c) = dot3 a b + dot3 a c := by unfold dot3 add3; ring
lemma dot3_sub_left (a b c : Vec3) : dot3 (sub3 a b) c = dot3 a c - dot3 b c := by unfold dot3 sub3; ring
lemma dot3_sub_right (a b c : Vec3) : dot3 a (sub3 b c) = dot3 a b - dot3 a c := by unfold dot3 sub3; ring
lemma dot3_neg_left (a b : Vec3) : dot3 (neg3 a) b = -dot3 a b := by unfold dot3 neg3; ring
lemma dot3_neg_right (a b : Vec3) : dot3 a (neg3 b) = -dot3 a b := by unfold dot3 neg3; ring
lemma dot3_smul_left (t : ℝ) (a b : Vec3) : dot3 (smul3 t a) b = t * dot3 a b := by unfold dot3 smul3; ring
lemma dot3_smul_right (t : ℝ) (a b : Vec3) : dot3 a (smul3 t b) = t * dot3 a b := by unfold dot3 smul3; ring
lemma dot3_cross_left (a b : Vec3) : dot3 (cross3 a b) a = 0 := by unfold dot3 cross3; ring
lemma dot3_cross_right (a b : Vec3) : dot3 (cross3 a b) b = 0 := by unfold dot3 cross3; ring
lemma normSq3_nonneg (a : Vec3) : 0 ≤ normSq3 a := by
  unfold normSq3 dot3; nlinarith [sq_nonneg a.1, sq_nonneg a.2.1, sq_nonneg a.2.2]
lemma norm3_nonneg (a : Vec3) : 0 ≤ norm3 a := Real.sqrt_nonneg _
lemma norm3_sq (a : Vec3) : (norm3 a) ^ 2 = normSq3 a := Real.sq_sqrt (normSq3_nonneg a)
lemma normSq3_smul (t : ℝ) (a : Vec3) : normSq3 (smul3 t a) = t ^ 2 * normSq3 a := by unfold normSq3 dot3 smul3; ring
lemma normSq3_add (a b : Vec3) : normSq3 (add3 a b) = normSq3 a + 2 * dot3 a b + normSq3 b := by unfold normSq3 dot3 add3; ring
lemma normSq3_sub (a b : Vec3) : normSq3 (sub3 a b) = normSq3 a - 2 * dot3 a b + normSq3 b := by unfold normSq3 dot3 sub3; ring
lemma normSq3_cross (a b : Vec3) : normSq3 (cross3 a b) = normSq3 a * normSq3 b - (dot3 a b) ^ 2 := by
  unfold normSq3 dot3 cross3; ring

lemma cauchy_schwarz_3 (a b : Vec3) : (dot3 a b) ^ 2 ≤ normSq3 a * normSq3 b := by
  have h := normSq3_nonneg (cross3 a b)
  rw [normSq3_cross] at h; linarith

lemma abs_dot3_le (a b : Vec3) : |dot3 a b| ≤ norm3 a * norm3 b := by
  have h1 : |dot3 a b| ^ 2 ≤ (norm3 a * norm3 b) ^ 2 := by
    rw [sq_abs, mul_pow, norm3_sq, norm3_sq]; exact cauchy_schwarz_3 a b
  exact le_of_sq_le_sq h1 (mul_nonneg (norm3_nonneg a) (norm3_nonneg b))

lemma vec3_eq_of_coords {a b : Vec3} (h1 : a.1 = b.1) (h2 : a.2.1 = b.2.1) (h3 : a.2.2 = b.2.2) : a = b := by
  rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩; dsimp at h1 h2 h3; rw [h1, h2, h3]

lemma normSq3_eq_zero_iff {a : Vec3} : normSq3 a = 0 ↔ a = (0, 0, 0) := by
  constructor
  · intro h; unfold normSq3 dot3 at h
    exact vec3_eq_of_coords (by nlinarith [sq_nonneg a.1, sq_nonneg a.2.1, sq_nonneg a.2.2])
      (by nlinarith [sq_nonneg a.1, sq_nonneg a.2.1, sq_nonneg a.2.2])
      (by nlinarith [sq_nonneg a.1, sq_nonneg a.2.1, sq_nonneg a.2.2])
  · intro h; subst h; unfold normSq3 dot3; ring

lemma sub3_eq_zero_iff {a b : Vec3} : sub3 a b = (0, 0, 0) ↔ a = b := by
  constructor
  · intro h
    have h1 : a.1 - b.1 = 0 := congrArg Prod.fst h
    have h2 : a.2.1 - b.2.1 = 0 := congrArg (fun p : Vec3 => p.2.1) h
    have h3 : a.2.2 - b.2.2 = 0 := congrArg (fun p : Vec3 => p.2.2) h
    exact vec3_eq_of_coords (by linarith) (by linarith) (by linarith)
  · intro h; subst h; unfold sub3; simp only [sub_self]

lemma add3_eq_zero_iff {a b : Vec3} : add3 a b = (0, 0, 0) ↔ b = neg3 a := by
  constructor
  · intro h
    have h1 : a.1 + b.1 = 0 := congrArg Prod.fst h
    have h2 : a.2.1 + b.2.1 = 0 := congrArg (fun p : Vec3 => p.2.1) h
    have h3 : a.2.2 + b.2.2 = 0 := congrArg (fun p : Vec3 => p.2.2) h
    exact vec3_eq_of_coords (by unfold neg3; linarith) (by unfold neg3; linarith) (by unfold neg3; linarith)
  · intro h; subst h; unfold add3 neg3; simp only [add_neg_cancel]

lemma distSq3_eq_normSq3_sub (a b : Vec3) : distSq3 a b = normSq3 (sub3 a b) := by
  unfold distSq3 normSq3 dot3 sub3; ring

lemma distSq3_onSphere {a b : Vec3} (ha : OnSphere a) (hb : OnSphere b) :
    distSq3 a b = 2 * (1 - dot3 a b) := by
  unfold OnSphere normSq3 dot3 at ha hb; unfold distSq3 dot3; linarith

lemma dot3_lt_one_of_ne {a b : Vec3} (ha : OnSphere a) (hb : OnSphere b) (hne : a ≠ b) :
    dot3 a b < 1 := by
  have hpos : 0 < distSq3 a b := by
    rw [distSq3_eq_normSq3_sub]
    have hne0 : normSq3 (sub3 a b) ≠ 0 := by
      intro h0; apply hne
      have hsub := normSq3_eq_zero_iff.mp h0
      rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
      unfold sub3 at hsub; simp only [Prod.mk.injEq] at hsub ⊢
      exact ⟨by linarith, by linarith, by linarith⟩
    exact lt_of_le_of_ne (normSq3_nonneg _) (Ne.symm hne0)
  rw [distSq3_onSphere ha hb] at hpos; linarith

lemma dot3_ge_neg_one {a b : Vec3} (ha : OnSphere a) (hb : OnSphere b) : -1 ≤ dot3 a b := by
  have h := cauchy_schwarz_3 a b
  unfold OnSphere at ha hb; rw [ha, hb, mul_one] at h
  nlinarith

lemma dot3_le_one {a b : Vec3} (ha : OnSphere a) (hb : OnSphere b) : dot3 a b ≤ 1 := by
  have h := cauchy_schwarz_3 a b
  unfold OnSphere at ha hb; rw [ha, hb, mul_one] at h
  nlinarith

lemma term_eq_rpow_neg {k : ℝ} {a b : Vec3} (ha : OnSphere a) (hb : OnSphere b) (hne : a ≠ b) :
    (2 / distSq3 a b) ^ k = (1 - dot3 a b) ^ (-k) := by
  have hpos : 0 < 1 - dot3 a b := by linarith [dot3_lt_one_of_ne ha hb hne]
  rw [distSq3_onSphere ha hb]
  have hdiv : 2 / (2 * (1 - dot3 a b)) = (1 - dot3 a b)⁻¹ := by field_simp [ne_of_gt hpos]
  rw [hdiv, Real.inv_rpow (le_of_lt hpos), Real.rpow_neg (le_of_lt hpos)]

/-- Canonical 5-point Square Pyramid `FP(q)` on `S²`:
    `0` = apex `(0, 0, 1)`, `1, 2` = `(±√(1-q²), 0, -q)`, `3, 4` = `(0, ±√(1-q²), -q)`. -/
noncomputable def squarePyramid (q : ℝ) : Fin 5 → Vec3
  | ⟨0, _⟩ => (0, 0, 1)
  | ⟨1, _⟩ => (Real.sqrt (1 - q ^ 2), 0, -q)
  | ⟨2, _⟩ => (-Real.sqrt (1 - q ^ 2), 0, -q)
  | ⟨3, _⟩ => (0, Real.sqrt (1 - q ^ 2), -q)
  | ⟨4, _⟩ => (0, -Real.sqrt (1 - q ^ 2), -q)

lemma squarePyramid_onSphere {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ i : Fin 5, OnSphere (squarePyramid q i) := by
  have h1mq2 : 0 ≤ 1 - q ^ 2 := by nlinarith
  have hsq : Real.sqrt (1 - q ^ 2) ^ 2 = 1 - q ^ 2 := Real.sq_sqrt h1mq2
  intro i; fin_cases i <;> (unfold OnSphere normSq3 dot3 squarePyramid; dsimp only; nlinarith [hsq])

lemma squarePyramid_pairwise_ne {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Pairwise (fun i j : Fin 5 => squarePyramid q i ≠ squarePyramid q j) := by
  have h1mq2 : 0 < 1 - q ^ 2 := by nlinarith
  have hs : 0 < Real.sqrt (1 - q ^ 2) := Real.sqrt_pos.mpr h1mq2
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [ne_eq, Fin.mk.injEq] at hij <;>
    try contradiction
  all_goals (
    intro h; unfold squarePyramid at h; simp only [Prod.mk.injEq] at h; linarith)

lemma FkSphere_squarePyramid_eq_Mk {k q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    FkSphere k (squarePyramid q) = Mk k q := by
  have hS := squarePyramid_onSphere hq0 hq1
  have hD := squarePyramid_pairwise_ne hq0 hq1
  have h1mq2 : 0 < 1 - q ^ 2 := by nlinarith
  have hsq : Real.sqrt (1 - q ^ 2) ^ 2 = 1 - q ^ 2 := Real.sq_sqrt (le_of_lt h1mq2)
  unfold FkSphere
  rw [term_eq_rpow_neg (hS 0) (hS 1) (hD (by decide)),
      term_eq_rpow_neg (hS 0) (hS 2) (hD (by decide)),
      term_eq_rpow_neg (hS 0) (hS 3) (hD (by decide)),
      term_eq_rpow_neg (hS 0) (hS 4) (hD (by decide)),
      term_eq_rpow_neg (hS 1) (hS 2) (hD (by decide)),
      term_eq_rpow_neg (hS 1) (hS 3) (hD (by decide)),
      term_eq_rpow_neg (hS 1) (hS 4) (hD (by decide)),
      term_eq_rpow_neg (hS 2) (hS 3) (hD (by decide)),
      term_eq_rpow_neg (hS 2) (hS 4) (hD (by decide)),
      term_eq_rpow_neg (hS 3) (hS 4) (hD (by decide))]
  have hd01 : 1 - dot3 (squarePyramid q 0) (squarePyramid q 1) = 1 + q := by unfold squarePyramid dot3; ring
  have hd02 : 1 - dot3 (squarePyramid q 0) (squarePyramid q 2) = 1 + q := by unfold squarePyramid dot3; ring
  have hd03 : 1 - dot3 (squarePyramid q 0) (squarePyramid q 3) = 1 + q := by unfold squarePyramid dot3; ring
  have hd04 : 1 - dot3 (squarePyramid q 0) (squarePyramid q 4) = 1 + q := by unfold squarePyramid dot3; ring
  have hd12 : 1 - dot3 (squarePyramid q 1) (squarePyramid q 2) = 2 * (1 - q ^ 2) := by
    unfold squarePyramid dot3; nlinarith [hsq]
  have hd13 : 1 - dot3 (squarePyramid q 1) (squarePyramid q 3) = 1 - q ^ 2 := by unfold squarePyramid dot3; ring
  have hd14 : 1 - dot3 (squarePyramid q 1) (squarePyramid q 4) = 1 - q ^ 2 := by unfold squarePyramid dot3; ring
  have hd23 : 1 - dot3 (squarePyramid q 2) (squarePyramid q 3) = 1 - q ^ 2 := by unfold squarePyramid dot3; ring
  have hd24 : 1 - dot3 (squarePyramid q 2) (squarePyramid q 4) = 1 - q ^ 2 := by unfold squarePyramid dot3; ring
  have hd34 : 1 - dot3 (squarePyramid q 3) (squarePyramid q 4) = 2 * (1 - q ^ 2) := by
    unfold squarePyramid dot3; nlinarith [hsq]
  rw [hd01, hd02, hd03, hd04, hd12, hd13, hd14, hd23, hd24, hd34]
  have h2mul : (2 * (1 - q ^ 2)) ^ (-k) = (2 : ℝ) ^ (-k) * (1 - q ^ 2) ^ (-k) :=
    Real.mul_rpow (by norm_num) (le_of_lt h1mq2)
  have hpow2 : (2 : ℝ) ^ (-k - 1) = (2 : ℝ) ^ (-k) / 2 := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg_one]; ring
  rw [h2mul]; unfold Mk; rw [hpow2]; ring

/-- Any orthonormal frame `(E1, E2, E3)` in `ℝ³` expands every vector `v` and yields an explicit `IsOrtho3` map. -/
lemma ortho_expand {E1 E2 E3 : Vec3}
    (h1 : normSq3 E1 = 1) (h2 : normSq3 E2 = 1) (h3 : normSq3 E3 = 1)
    (h12 : dot3 E1 E2 = 0) (h13 : dot3 E1 E3 = 0) (h23 : dot3 E2 E3 = 0)
    (v : Vec3) :
    v = add3 (add3 (smul3 (dot3 v E1) E1) (smul3 (dot3 v E2) E2)) (smul3 (dot3 v E3) E3) := by
  -- Use cross-product completeness: `normSq3 (cross3 E1 E2) = 1`, and `E3 = ± cross3 E1 E2`!
  set C := cross3 E1 E2
  have hC1 : normSq3 C = 1 := by rw [normSq3_cross, h1, h2, h12]; ring
  have hCE1 : dot3 C E1 = 0 := dot3_cross_left E1 E2
  have hCE2 : dot3 C E2 = 0 := dot3_cross_right E1 E2
  -- Verify `E3 = (dot3 E3 C) • C` via 3x3 determinant identity: `normSq3 (E3 - (E3·C) C) = 0`!
  -- Actually, in `ℝ³`, for ANY `E1, E2, E3` orthonormal, the matrix `M = [E1; E2; E3]` has `M Mᵀ = I`,
  -- hence `Mᵀ M = I`! We prove `Mᵀ M = I` directly by `det(M)² = det(M Mᵀ) = 1` + Cramer's rule (adjugate = transpose)!
  -- Look how clean Cramer/adjugate is: `cross3 E1 E2` has `dot3 (cross3 E1 E2) E3 = det(E1, E2, E3)`!
  -- Wait: for ANY `u, v, w ∈ ℝ³`, Lagrange identity says:
  -- `(u · (v × w))² = |u|²|v|²|w|² + 2(u·v)(v·w)(w·u) - |u|²(v·w)² - |v|²(w·u)² - |w|²(u·v)²`!
  have hdet2 : (dot3 E3 C) ^ 2 = 1 := by
    have hlag : (dot3 E3 (cross3 E1 E2)) ^ 2 =
        normSq3 E3 * normSq3 E1 * normSq3 E2 + 2 * dot3 E3 E1 * dot3 E1 E2 * dot3 E2 E3 -
        normSq3 E3 * (dot3 E1 E2) ^ 2 - normSq3 E1 * (dot3 E2 E3) ^ 2 - normSq3 E2 * (dot3 E3 E1) ^ 2 := by
      unfold normSq3; unfold dot3 cross3; ring
    have h31 : dot3 E3 E1 = 0 := by rw [dot3_comm]; exact h13
    rw [hlag, h1, h2, h3, h12, h23, h31]; ring
  have hE3_eq : E3 = smul3 (dot3 E3 C) C := by
    have h0 : normSq3 (sub3 E3 (smul3 (dot3 E3 C) C)) = 0 := by
      rw [normSq3_sub, normSq3_smul, dot3_smul_right, h3, hC1]; linarith
    exact sub3_eq_zero_iff.mp (normSq3_eq_zero_iff.mp h0)
  have hpoly : v = add3 (add3 (smul3 (dot3 v E1) E1) (smul3 (dot3 v E2) E2)) (smul3 (dot3 v C) C) := by
    have h0 : normSq3 (sub3 v (add3 (add3 (smul3 (dot3 v E1) E1) (smul3 (dot3 v E2) E2)) (smul3 (dot3 v C) C))) = 0 := by
      have hid : normSq3 (sub3 v (add3 (add3 (smul3 (dot3 v E1) E1) (smul3 (dot3 v E2) E2)) (smul3 (dot3 v (cross3 E1 E2)) (cross3 E1 E2)))) =
          normSq3 v - (dot3 v E1) ^ 2 * (2 - normSq3 E1) - (dot3 v E2) ^ 2 * (2 - normSq3 E2) -
          (dot3 v (cross3 E1 E2)) ^ 2 * (2 - normSq3 (cross3 E1 E2)) +
          2 * (dot3 v E1) * (dot3 v E2) * dot3 E1 E2 := by
        unfold normSq3; unfold dot3 sub3 add3 smul3 cross3; ring
      have hparseval : (dot3 v E1) ^ 2 + (dot3 v E2) ^ 2 + (dot3 v (cross3 E1 E2)) ^ 2 = normSq3 v := by
        have hlag : (dot3 v (cross3 E1 E2)) ^ 2 =
            normSq3 v * normSq3 E1 * normSq3 E2 + 2 * dot3 v E1 * dot3 E1 E2 * dot3 E2 v -
            normSq3 v * (dot3 E1 E2) ^ 2 - normSq3 E1 * (dot3 E2 v) ^ 2 - normSq3 E2 * (dot3 v E1) ^ 2 := by
          unfold normSq3; unfold dot3 cross3; ring
        have hv2 : dot3 E2 v = dot3 v E2 := dot3_comm E2 v
        rw [hlag, h1, h2, h12, hv2]; ring
      rw [hid, h1, h2, hC1, h12]; linarith
    exact sub3_eq_zero_iff.mp (normSq3_eq_zero_iff.mp h0)
  have hE3_term : smul3 (dot3 v E3) E3 = smul3 (dot3 v C) C := by
    rw [hE3_eq, dot3_smul_right]
    apply vec3_eq_of_coords
    · unfold smul3; dsimp only; linear_combination (dot3 v C * C.1) * hdet2
    · unfold smul3; dsimp only; linear_combination (dot3 v C * C.2.1) * hdet2
    · unfold smul3; dsimp only; linear_combination (dot3 v C * C.2.2) * hdet2
  rw [hE3_term]; exact hpoly

lemma ortho_of_frame {E1 E2 E3 : Vec3}
    (h1 : normSq3 E1 = 1) (h2 : normSq3 E2 = 1) (h3 : normSq3 E3 = 1)
    (h12 : dot3 E1 E2 = 0) (h13 : dot3 E1 E3 = 0) (h23 : dot3 E2 E3 = 0) :
    IsOrtho3 (fun v => (dot3 v E1, dot3 v E2, dot3 v E3)) := by
  intro u v
  have hu := ortho_expand h1 h2 h3 h12 h13 h23 u
  have hv := ortho_expand h1 h2 h3 h12 h13 h23 v
  conv_rhs => rw [hu, hv]
  simp only [dot3_add_left, dot3_add_right, dot3_smul_left, dot3_smul_right]
  have h21 : dot3 E2 E1 = 0 := by rw [dot3_comm]; exact h12
  have h31 : dot3 E3 E1 = 0 := by rw [dot3_comm]; exact h13
  have h32 : dot3 E3 E2 = 0 := by rw [dot3_comm]; exact h23
  change dot3 u E1 * dot3 v E1 + dot3 u E2 * dot3 v E2 + dot3 u E3 * dot3 v E3 = _
  unfold normSq3 at h1 h2 h3
  rw [h1, h2, h3, h12, h13, h23, h21, h31, h32]; ring

lemma parseval_of_frame {E1 E2 E3 : Vec3}
    (h1 : normSq3 E1 = 1) (h2 : normSq3 E2 = 1) (h3 : normSq3 E3 = 1)
    (h12 : dot3 E1 E2 = 0) (h13 : dot3 E1 E3 = 0) (h23 : dot3 E2 E3 = 0) (v : Vec3) :
    (dot3 v E1) ^ 2 + (dot3 v E2) ^ 2 + (dot3 v E3) ^ 2 = normSq3 v := by
  have h := ortho_of_frame h1 h2 h3 h12 h13 h23 v v
  change dot3 v E1 * dot3 v E1 + dot3 v E2 * dot3 v E2 + dot3 v E3 * dot3 v E3 = normSq3 v at h
  linarith [show (dot3 v E1) ^ 2 + (dot3 v E2) ^ 2 + (dot3 v E3) ^ 2 =
      dot3 v E1 * dot3 v E1 + dot3 v E2 * dot3 v E2 + dot3 v E3 * dot3 v E3 by ring]

/-- Given any unit vector `U`, there exist unit vectors `E1, E2` completing `(U, E1, E2)` to an orthonormal basis. -/
lemma exists_orthonormal_basis (U : Vec3) (hU : normSq3 U = 1) :
    ∃ E1 E2 : Vec3, normSq3 E1 = 1 ∧ normSq3 E2 = 1 ∧
      dot3 U E1 = 0 ∧ dot3 U E2 = 0 ∧ dot3 E1 E2 = 0 := by
  have hpick : ∃ W : Vec3, normSq3 (sub3 W (smul3 (dot3 W U) U)) > 0 := by
    by_cases h1 : U.1 ^ 2 < 1
    · refine ⟨(1, 0, 0), ?_⟩
      rw [normSq3_sub, normSq3_smul, dot3_smul_right, hU]
      have hW : normSq3 (1, 0, 0) = 1 := by unfold normSq3 dot3; ring
      have hd : dot3 (1, 0, 0) U = U.1 := by unfold dot3; ring
      rw [hW, hd]; nlinarith
    · refine ⟨(0, 1, 0), ?_⟩
      rw [normSq3_sub, normSq3_smul, dot3_smul_right, hU]
      have hW : normSq3 (0, 1, 0) = 1 := by unfold normSq3 dot3; ring
      have hd : dot3 (0, 1, 0) U = U.2.1 := by unfold dot3; ring
      unfold normSq3 dot3 at hU
      rw [hW, hd]; nlinarith [sq_nonneg U.2.1, sq_nonneg U.2.2]
  rcases hpick with ⟨W, hWpos⟩
  set P := sub3 W (smul3 (dot3 W U) U)
  have hPn : 0 < norm3 P := Real.sqrt_pos.mpr hWpos
  set E1 := smul3 (1 / norm3 P) P
  set E2 := cross3 U E1
  have hE1 : normSq3 E1 = 1 := by
    unfold E1; rw [normSq3_smul, one_div_pow, norm3_sq]; field_simp [ne_of_gt hWpos]
  have hUE1 : dot3 U E1 = 0 := by
    unfold E1 P; rw [dot3_smul_right, dot3_sub_right, dot3_smul_right, dot3_comm U W]
    unfold normSq3 at hU; rw [hU]; ring
  have hE2 : normSq3 E2 = 1 := by
    unfold E2; rw [normSq3_cross, hU, hE1, hUE1]; ring
  refine ⟨E1, E2, hE1, hE2, hUE1, ?_, ?_⟩
  · rw [dot3_comm]; exact dot3_cross_left U E1
  · rw [dot3_comm]; exact dot3_cross_right U E1

lemma FkSphere_ortho {k : ℝ} {R : Vec3 → Vec3} (hR : IsOrtho3 R) (P : Fin 5 → Vec3) :
    FkSphere k (fun i => R (P i)) = FkSphere k P := by
  have hd : ∀ a b : Vec3, distSq3 (R a) (R b) = distSq3 a b := by
    intro a b
    rw [distSq3_eq_normSq3_sub, distSq3_eq_normSq3_sub, normSq3_sub, normSq3_sub]
    unfold normSq3; rw [hR a a, hR a b, hR b b]
  unfold FkSphere; simp only [hd]

lemma FkSphere_eq_sum_pairs {k : ℝ} {P : Fin 5 → Vec3}
    (hS : ∀ i, OnSphere (P i)) (hD : Pairwise (fun i j => P i ≠ P j)) :
    FkSphere k P =
      (1 - dot3 (P 0) (P 1)) ^ (-k) + (1 - dot3 (P 0) (P 2)) ^ (-k) +
      (1 - dot3 (P 0) (P 3)) ^ (-k) + (1 - dot3 (P 0) (P 4)) ^ (-k) +
      (1 - dot3 (P 1) (P 2)) ^ (-k) + (1 - dot3 (P 1) (P 3)) ^ (-k) +
      (1 - dot3 (P 1) (P 4)) ^ (-k) + (1 - dot3 (P 2) (P 3)) ^ (-k) +
      (1 - dot3 (P 2) (P 4)) ^ (-k) + (1 - dot3 (P 3) (P 4)) ^ (-k) := by
  unfold FkSphere
  rw [term_eq_rpow_neg (hS 0) (hS 1) (hD (by decide)),
      term_eq_rpow_neg (hS 0) (hS 2) (hD (by decide)),
      term_eq_rpow_neg (hS 0) (hS 3) (hD (by decide)),
      term_eq_rpow_neg (hS 0) (hS 4) (hD (by decide)),
      term_eq_rpow_neg (hS 1) (hS 2) (hD (by decide)),
      term_eq_rpow_neg (hS 1) (hS 3) (hD (by decide)),
      term_eq_rpow_neg (hS 1) (hS 4) (hD (by decide)),
      term_eq_rpow_neg (hS 2) (hS 3) (hD (by decide)),
      term_eq_rpow_neg (hS 2) (hS 4) (hD (by decide)),
      term_eq_rpow_neg (hS 3) (hS 4) (hD (by decide))]

/-- Any permutation `σ : Equiv.Perm (Fin 5)` preserves `FkSphere k P`. -/
lemma FkSphere_perm {k : ℝ} (P : Fin 5 → Vec3) (σ : Equiv.Perm (Fin 5)) :
    FkSphere k (P ∘ σ) = FkSphere k P := by
  -- Express `FkSphere k Q` as `(1/2) * ∑_{i ≠ j} (2 / distSq3 (Q i) (Q j))^k`, invariant under `σ`!
  have hsum : ∀ Q : Fin 5 → Vec3,
      2 * FkSphere k Q = ∑ i : Fin 5, ∑ j : Fin 5, if i = j then (0 : ℝ) else (2 / distSq3 (Q i) (Q j)) ^ k := by
    intro Q
    have hsym : ∀ a b : Vec3, distSq3 a b = distSq3 b a := fun a b => by unfold distSq3; ring
    simp only [Fin.sum_univ_five, ↓reduceIte, Fin.isValue, Fin.reduceEq, hsym]
    unfold FkSphere; ring
  have hinv : (∑ i : Fin 5, ∑ j : Fin 5, if i = j then (0 : ℝ) else (2 / distSq3 (P (σ i)) (P (σ j))) ^ k) =
      ∑ i : Fin 5, ∑ j : Fin 5, if i = j then (0 : ℝ) else (2 / distSq3 (P i) (P j)) ^ k := by
    calc (∑ i : Fin 5, ∑ j : Fin 5, if i = j then (0 : ℝ) else (2 / distSq3 (P (σ i)) (P (σ j))) ^ k)
        = ∑ i : Fin 5, ∑ j : Fin 5, if σ i = σ j then (0 : ℝ) else (2 / distSq3 (P (σ i)) (P (σ j))) ^ k := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp only [σ.injective.eq_iff]
      _ = ∑ i : Fin 5, ∑ j : Fin 5, if σ i = j then (0 : ℝ) else (2 / distSq3 (P (σ i)) (P j)) ^ k := by
            refine Finset.sum_congr rfl fun i _ =>
              Equiv.sum_comp σ (fun j => if σ i = j then (0 : ℝ) else (2 / distSq3 (P (σ i)) (P j)) ^ k)
      _ = ∑ i : Fin 5, ∑ j : Fin 5, if i = j then (0 : ℝ) else (2 / distSq3 (P i) (P j)) ^ k :=
            Equiv.sum_comp σ (fun i => ∑ j : Fin 5, if i = j then (0 : ℝ) else (2 / distSq3 (P i) (P j)) ^ k)
  have h1 := hsum (P ∘ σ)
  have h2 := hsum P
  dsimp only [Function.comp] at h1
  linarith

/-! ## Section 2: Pairwise Dot-Product & Subset-Average Bounds -/

/-- The canonical 10-element list of unordered pairs `(i, j)` with `i < j` in `Fin 5`. -/
def pairs5 : Finset (Fin 5 × Fin 5) :=
  Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 < p.2)

lemma FkSphere_eq_sum_pairs5 {k : ℝ} {P : Fin 5 → Vec3}
    (hS : ∀ i, OnSphere (P i)) (hD : Pairwise (fun i j => P i ≠ P j)) :
    FkSphere k P = ∑ p ∈ pairs5, (1 - dot3 (P p.1) (P p.2)) ^ (-k) := by
  rw [FkSphere_eq_sum_pairs hS hD]
  have hp : pairs5 = {(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)} := by
    decide
  rw [hp]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    Fin.reduceEq, and_self, and_false, false_and, or_self, not_false_eq_true, Finset.sum_singleton]
  ring

lemma sum_exp_le_FkSphere {k : ℝ} (hk : 0 ≤ k) {P : Fin 5 → Vec3}
    (hS : ∀ i, OnSphere (P i)) (hD : Pairwise (fun i j => P i ≠ P j)) :
    ∑ p ∈ pairs5, Real.exp (k * dot3 (P p.1) (P p.2)) ≤ FkSphere k P := by
  rw [FkSphere_eq_sum_pairs5 hS hD]
  refine Finset.sum_le_sum fun p hp => ?_
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  exact rpow_one_sub_neg_ge_exp hk (dot3_lt_one_of_ne (hS p.1) (hS p.2) (hD (ne_of_lt hlt)))

lemma pair_mem_pairs5 {i j : Fin 5} (hij : i < j) : (i, j) ∈ pairs5 :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩

/-- **Sec 3.1:** Every pair dot product satisfies `g_ij < 85 / 1000` whenever `k ≥ 20` and `FkSphere k P < 541 / 100`. -/
theorem dot_lt_085 {k : ℝ} (hk : 20 ≤ k) {P : Fin 5 → Vec3}
    (hS : ∀ i, OnSphere (P i)) (hD : Pairwise (fun i j => P i ≠ P j))
    (hE : FkSphere k P < 541 / 100) {i j : Fin 5} (hij : i ≠ j) :
    dot3 (P i) (P j) < 85 / 1000 := by
  have hlt_case : ∀ {a b : Fin 5}, a < b → dot3 (P a) (P b) < 85 / 1000 := by
    intro a b hlt
    have hsum := sum_exp_le_FkSphere (k := k) (by linarith) hS hD
    have hle : Real.exp (k * dot3 (P a) (P b)) ≤ ∑ p ∈ pairs5, Real.exp (k * dot3 (P p.1) (P p.2)) := by
      have h := Finset.single_le_sum (f := fun p : Fin 5 × Fin 5 => Real.exp (k * dot3 (P p.1) (P p.2)))
        (fun _ _ => le_of_lt (Real.exp_pos _)) (pair_mem_pairs5 hlt)
      exact h
    have hexp : Real.exp (k * dot3 (P a) (P b)) < 541 / 100 := lt_of_le_of_lt (le_trans hle hsum) hE
    have hlog : k * dot3 (P a) (P b) < Real.log (541 / 100) := by
      rw [← Real.log_exp (k * dot3 (P a) (P b))]
      exact Real.log_lt_log (Real.exp_pos _) hexp
    have hbd : Real.log (541 / 100) < 20 * (85 / 1000) := by linarith [log_541_div20_lt]
    have hprod : k * dot3 (P a) (P b) < 20 * (85 / 1000) := lt_trans hlog hbd
    by_cases hg : 0 ≤ dot3 (P a) (P b)
    · have h20 : 20 * dot3 (P a) (P b) ≤ k * dot3 (P a) (P b) := mul_le_mul_of_nonneg_right hk hg
      linarith
    · linarith
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hlt_case hlt
  · rw [dot3_comm]; exact hlt_case hgt

/-- **Sec 3.2:** Sum of positive dot products across all 10 pairs is `< 1 / 10`. -/
theorem sum_pos_dots_lt_010 {k : ℝ} (hk : 20 ≤ k) {P : Fin 5 → Vec3}
    (hS : ∀ i, OnSphere (P i)) (hD : Pairwise (fun i j => P i ≠ P j))
    (hE : FkSphere k P < 541 / 100) :
    ∑ p ∈ pairs5, max (dot3 (P p.1) (P p.2)) 0 < 1 / 10 := by
  have hsum := sum_exp_le_FkSphere (k := k) (by linarith) hS hD
  have hterm : ∀ p ∈ pairs5, Real.exp 1 * k * max (dot3 (P p.1) (P p.2)) 0 ≤ Real.exp (k * dot3 (P p.1) (P p.2)) := by
    intro p _
    by_cases hg : 0 ≤ dot3 (P p.1) (P p.2)
    · rw [max_eq_left hg, mul_assoc]
      exact exp_ge_e_mul (k * dot3 (P p.1) (P p.2))
    · rw [max_eq_right (le_of_lt (not_le.mp hg)), mul_zero]
      exact le_of_lt (Real.exp_pos _)
  have htot : Real.exp 1 * k * (∑ p ∈ pairs5, max (dot3 (P p.1) (P p.2)) 0) ≤
      ∑ p ∈ pairs5, Real.exp (k * dot3 (P p.1) (P p.2)) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
  have he1 := exp_one_gt
  have hnn : 0 ≤ ∑ p ∈ pairs5, max (dot3 (P p.1) (P p.2)) 0 :=
    Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hek : (271828 / 100000 : ℝ) * 20 ≤ Real.exp 1 * k := by nlinarith
  have h1 : (271828 / 100000 : ℝ) * 20 * (∑ p ∈ pairs5, max (dot3 (P p.1) (P p.2)) 0) ≤ FkSphere k P :=
    le_trans (mul_le_mul_of_nonneg_right hek hnn) (le_trans htot hsum)
  linarith

/-- **Sec 3.3:** Average of ANY 2 distinct pairs' dot products is `< 5 / 100`. -/
theorem avg2_dot_lt_005 {k : ℝ} (hk : 20 ≤ k) {P : Fin 5 → Vec3}
    (hS : ∀ i, OnSphere (P i)) (hD : Pairwise (fun i j => P i ≠ P j))
    (hE : FkSphere k P < 541 / 100) {p1 p2 : Fin 5 × Fin 5}
    (hp1 : p1 ∈ pairs5) (hp2 : p2 ∈ pairs5) (hne : p1 ≠ p2) :
    (dot3 (P p1.1) (P p1.2) + dot3 (P p2.1) (P p2.2)) / 2 < 5 / 100 := by
  have hsum := sum_exp_le_FkSphere (k := k) (by linarith) hS hD
  have hsub : {p1, p2} ⊆ pairs5 := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  have hle : Real.exp (k * dot3 (P p1.1) (P p1.2)) + Real.exp (k * dot3 (P p2.1) (P p2.2)) ≤ FkSphere k P := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p => Real.exp (k * dot3 (P p.1) (P p.2))) hsub
      (fun _ _ _ => le_of_lt (Real.exp_pos _))
    rw [Finset.sum_pair hne] at h1
    exact le_trans h1 hsum
  set avg := (dot3 (P p1.1) (P p1.2) + dot3 (P p2.1) (P p2.2)) / 2
  -- AM-GM: `2 * exp(k * avg) ≤ exp(k * g1) + exp(k * g2)`
  have hamgm : 2 * Real.exp (k * avg) ≤ Real.exp (k * dot3 (P p1.1) (P p1.2)) + Real.exp (k * dot3 (P p2.1) (P p2.2)) := by
    set a := Real.exp (k * dot3 (P p1.1) (P p1.2) / 2)
    set b := Real.exp (k * dot3 (P p2.1) (P p2.2) / 2)
    have ha2 : a ^ 2 = Real.exp (k * dot3 (P p1.1) (P p1.2)) := by
      unfold a; rw [sq, ← Real.exp_add]; congr 1; ring
    have hb2 : b ^ 2 = Real.exp (k * dot3 (P p2.1) (P p2.2)) := by
      unfold b; rw [sq, ← Real.exp_add]; congr 1; ring
    have hab : a * b = Real.exp (k * avg) := by
      unfold a b avg; rw [← Real.exp_add]; congr 1; ring
    nlinarith [sq_nonneg (a - b)]
  have hexp : Real.exp (k * avg) < 541 / 200 := by linarith
  have hlog : k * avg < Real.log (541 / 200) := by
    rw [← Real.log_exp (k * avg)]
    exact Real.log_lt_log (Real.exp_pos _) hexp
  have hbd : Real.log (541 / 200) < 20 * (5 / 100) := by linarith [log_2705_div20_lt]
  by_cases ha : 0 ≤ avg
  · nlinarith
  · linarith

/-- **Sec 3.4:** Average of ANY 4 distinct pairs' dot products is `< 152 / 10000`. -/
theorem avg4_dot_lt_00152 {k : ℝ} (hk : 20 ≤ k) {P : Fin 5 → Vec3}
    (hS : ∀ i, OnSphere (P i)) (hD : Pairwise (fun i j => P i ≠ P j))
    (hE : FkSphere k P < 541 / 100) {S : Finset (Fin 5 × Fin 5)}
    (hSsub : S ⊆ pairs5) (hScard : S.card = 4) :
    (∑ p ∈ S, dot3 (P p.1) (P p.2)) / 4 < 152 / 10000 := by
  have hsum := sum_exp_le_FkSphere (k := k) (by linarith) hS hD
  have hle : ∑ p ∈ S, Real.exp (k * dot3 (P p.1) (P p.2)) ≤ FkSphere k P :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSsub (fun _ _ _ => le_of_lt (Real.exp_pos _))) hsum
  set avg := (∑ p ∈ S, dot3 (P p.1) (P p.2)) / 4
  -- Jensen: `exp(k * g_p) ≥ exp(k * avg) * (1 + k * (g_p - avg))`!
  have hjensen : 4 * Real.exp (k * avg) ≤ ∑ p ∈ S, Real.exp (k * dot3 (P p.1) (P p.2)) := by
    have hpt : ∀ p ∈ S, Real.exp (k * avg) * (1 + k * (dot3 (P p.1) (P p.2) - avg)) ≤
        Real.exp (k * dot3 (P p.1) (P p.2)) := by
      intro p _
      have h1 := Real.add_one_le_exp (k * (dot3 (P p.1) (P p.2) - avg))
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (k * avg)))
      rw [← Real.exp_add] at h2
      convert h2 using 1
      · ring
      · congr 1; ring
    have htot := Finset.sum_le_sum hpt
    have hlhs : ∑ p ∈ S, Real.exp (k * avg) * (1 + k * (dot3 (P p.1) (P p.2) - avg)) =
        4 * Real.exp (k * avg) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, hScard, nsmul_eq_mul,
        ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, hScard, nsmul_eq_mul]
      have havg : ∑ p ∈ S, dot3 (P p.1) (P p.2) = 4 * avg := by unfold avg; ring
      rw [havg]; push_cast; ring
    linarith
  have hexp : Real.exp (k * avg) < 541 / 400 := by linarith
  have hlog : k * avg < Real.log (541 / 400) := by
    rw [← Real.log_exp (k * avg)]
    exact Real.log_lt_log (Real.exp_pos _) hexp
  have hbd : Real.log (541 / 400) < 20 * (152 / 10000) := by linarith [log_13525_div20_lt]
  by_cases ha : 0 ≤ avg
  · nlinarith
  · linarith

/-! ## Section 3: Rank-3 Gram Matrix Bounds & Crude Bound `t < 0.43` -/

/-- **Rank-3 Gram Matrix Inequality:** For ANY 5 unit vectors on `S²`, `∑_{i<j} (p_i · p_j)² ≥ 5 / 3`! -/
theorem gram_sum_sq_ge_five_thirds {P : Fin 5 → Vec3} (hS : ∀ i, OnSphere (P i)) :
    (5 / 3 : ℝ) ≤ ∑ p ∈ pairs5, (dot3 (P p.1) (P p.2)) ^ 2 := by
  set S11 := ∑ i : Fin 5, (P i).1 ^ 2
  set S22 := ∑ i : Fin 5, (P i).2.1 ^ 2
  set S33 := ∑ i : Fin 5, (P i).2.2 ^ 2
  have htr : S11 + S22 + S33 = 5 := by
    have h1 : ∀ i : Fin 5, (P i).1 ^ 2 + (P i).2.1 ^ 2 + (P i).2.2 ^ 2 = 1 := by
      intro i; have := hS i; unfold OnSphere normSq3 dot3 at this; linarith
    calc S11 + S22 + S33 = ∑ i : Fin 5, ((P i).1 ^ 2 + (P i).2.1 ^ 2 + (P i).2.2 ^ 2) := by
          unfold S11 S22 S33; simp only [Finset.sum_add_distrib]
      _ = ∑ _i : Fin 5, (1 : ℝ) := Finset.sum_congr rfl fun i _ => h1 i
      _ = 5 := by norm_num
  -- `∑_{i,j} (P i · P j)^2 = ∑_{a,b} S_{ab}^2 ≥ S11^2 + S22^2 + S33^2 ≥ (S11+S22+S33)^2 / 3 = 25/3`!
  set S12 := ∑ i : Fin 5, (P i).1 * (P i).2.1
  set S13 := ∑ i : Fin 5, (P i).1 * (P i).2.2
  set S23 := ∑ i : Fin 5, (P i).2.1 * (P i).2.2
  have hfull : ∑ i : Fin 5, ∑ j : Fin 5, (dot3 (P i) (P j)) ^ 2 =
      S11 ^ 2 + S22 ^ 2 + S33 ^ 2 + 2 * S12 ^ 2 + 2 * S13 ^ 2 + 2 * S23 ^ 2 := by
    unfold S11 S22 S33 S12 S13 S23 dot3
    simp only [Fin.sum_univ_five]; ring
  have hcs : (25 / 3 : ℝ) ≤ S11 ^ 2 + S22 ^ 2 + S33 ^ 2 := by
    nlinarith [sq_nonneg (S11 - S22), sq_nonneg (S22 - S33), sq_nonneg (S33 - S11), htr]
  have hdiag : ∑ i : Fin 5, ∑ j : Fin 5, (dot3 (P i) (P j)) ^ 2 =
      5 + 2 * ∑ p ∈ pairs5, (dot3 (P p.1) (P p.2)) ^ 2 := by
    have hp : pairs5 = {(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)} := by decide
    rw [hp]
    have hself : ∀ i : Fin 5, dot3 (P i) (P i) = 1 := fun i => hS i
    have hcomm : ∀ i j : Fin 5, dot3 (P j) (P i) = dot3 (P i) (P j) := fun i j => dot3_comm _ _
    simp only [Fin.sum_univ_five, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq, Fin.reduceEq, and_self, and_false, false_and, or_self, not_false_eq_true,
      Finset.sum_singleton, hself, dot3_comm]
    ring
  nlinarith [sq_nonneg S12, sq_nonneg S13, sq_nonneg S23]

/-- For ANY 5 unit vectors on `S²`, `∑_{i<j} (p_i · p_j) ≥ -5 / 2`. -/
theorem gram_sum_ge_neg_five_halves {P : Fin 5 → Vec3} (hS : ∀ i, OnSphere (P i)) :
    -(5 / 2 : ℝ) ≤ ∑ p ∈ pairs5, dot3 (P p.1) (P p.2) := by
  have hp : pairs5 = {(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)} := by decide
  rw [hp]
  have hnn : 0 ≤ normSq3 (add3 (add3 (add3 (add3 (P 0) (P 1)) (P 2)) (P 3)) (P 4)) := normSq3_nonneg _
  have hself : ∀ i : Fin 5, normSq3 (P i) = 1 := fun i => hS i
  have hexp : normSq3 (add3 (add3 (add3 (add3 (P 0) (P 1)) (P 2)) (P 3)) (P 4)) =
      normSq3 (P 0) + normSq3 (P 1) + normSq3 (P 2) + normSq3 (P 3) + normSq3 (P 4) +
      2 * (dot3 (P 0) (P 1) + dot3 (P 0) (P 2) + dot3 (P 0) (P 3) + dot3 (P 0) (P 4) +
           dot3 (P 1) (P 2) + dot3 (P 1) (P 3) + dot3 (P 1) (P 4) +
           dot3 (P 2) (P 3) + dot3 (P 2) (P 4) + dot3 (P 3) (P 4)) := by
    unfold normSq3 dot3 add3; ring
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    Fin.reduceEq, and_self, and_false, false_and, or_self, not_false_eq_true, Finset.sum_singleton]
  rw [hexp, hself 0, hself 1, hself 2, hself 3, hself 4] at hnn
  linarith

/-- **Crude Localization (4.2):** If `(i0, j0)` minimizes `dot3 (P i) (P j)` over `pairs5`, then
    `t := norm3 (smul3 (1/2) (add3 (P i0) (P j0)))` satisfies `0 < t < 43 / 100`! -/
theorem min_pair_crude_bound {k : ℝ} (hk : 20 ≤ k) {P : Fin 5 → Vec3}
    (hS : ∀ i, OnSphere (P i)) (hD : Pairwise (fun i j => P i ≠ P j))
    (hE : FkSphere k P < 541 / 100) {p0 : Fin 5 × Fin 5} (hp0 : p0 ∈ pairs5)
    (hmin : ∀ p ∈ pairs5, dot3 (P p0.1) (P p0.2) ≤ dot3 (P p.1) (P p.2)) :
    let t := norm3 (smul3 (1 / 2) (add3 (P p0.1) (P p0.2)))
    0 < t ∧ t < 43 / 100 := by
  intro t
  have ht_sq : t ^ 2 = (1 + dot3 (P p0.1) (P p0.2)) / 2 := by
    unfold t; rw [norm3_sq, normSq3_smul, normSq3_add, hS p0.1, hS p0.2]; ring
  set b := 1 - 2 * t ^ 2
  have hgmin : dot3 (P p0.1) (P p0.2) = -b := by unfold b; linarith
  have hb_ge : ∀ p ∈ pairs5, -b ≤ dot3 (P p.1) (P p.2) := fun p hp => by rw [← hgmin]; exact hmin p hp
  have hsum_pos := sum_pos_dots_lt_010 hk hS hD hE
  have hsum_ge := gram_sum_ge_neg_five_halves hS
  have hsum_sq := gram_sum_sq_ge_five_thirds hS
  -- Bound `∑ g^2 ≤ b * ∑ (-g)_+ + 0.085 * ∑ g_+`!
  have hneg_sum : ∑ p ∈ pairs5, max (-dot3 (P p.1) (P p.2)) 0 < 26 / 10 := by
    have hsplit : ∀ p ∈ pairs5, dot3 (P p.1) (P p.2) = max (dot3 (P p.1) (P p.2)) 0 - max (-dot3 (P p.1) (P p.2)) 0 := by
      intro p _
      by_cases h : 0 ≤ dot3 (P p.1) (P p.2)
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right (le_of_lt (not_le.mp h)), max_eq_left (by linarith)]; ring
    have heq : ∑ p ∈ pairs5, dot3 (P p.1) (P p.2) =
        (∑ p ∈ pairs5, max (dot3 (P p.1) (P p.2)) 0) - (∑ p ∈ pairs5, max (-dot3 (P p.1) (P p.2)) 0) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl hsplit
    linarith
  have hb_nonneg : 0 ≤ b := by
    -- If `b < 0`, then `gmin > 0`, so ALL 10 dot products are `> 0`, contradicting `∑ g ≥ -5/2`? No, contradicting `sum_pos_dots_lt_010` + `gram_sum_sq`!
    by_contra hlt; push Not at hlt
    have hall : ∀ p ∈ pairs5, (dot3 (P p.1) (P p.2)) ^ 2 ≤ (85 / 1000 : ℝ) ^ 2 := by
      intro p hp
      have h1 : 0 < dot3 (P p.1) (P p.2) := lt_of_lt_of_le (by linarith) (hb_ge p hp)
      have h2 := dot_lt_085 hk hS hD hE (ne_of_lt (Finset.mem_filter.mp hp).2)
      nlinarith
    have htot : ∑ p ∈ pairs5, (dot3 (P p.1) (P p.2)) ^ 2 ≤ ∑ _p ∈ pairs5, (85 / 1000 : ℝ) ^ 2 :=
      Finset.sum_le_sum hall
    have hcard : pairs5.card = 10 := by decide
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at htot
    norm_num at htot; linarith
  have hsq_le : ∑ p ∈ pairs5, (dot3 (P p.1) (P p.2)) ^ 2 ≤
      b * (∑ p ∈ pairs5, max (-dot3 (P p.1) (P p.2)) 0) + (85 / 1000 : ℝ) * (∑ p ∈ pairs5, max (dot3 (P p.1) (P p.2)) 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hlt := dot_lt_085 hk hS hD hE (ne_of_lt (Finset.mem_filter.mp hp).2)
    have hge := hb_ge p hp
    by_cases h : 0 ≤ dot3 (P p.1) (P p.2)
    · rw [max_eq_left h, max_eq_right (by linarith), mul_zero, zero_add]; nlinarith
    · rw [max_eq_right (le_of_lt (not_le.mp h)), max_eq_left (by linarith), mul_zero, add_zero]; nlinarith
  have ht_lt : t < 43 / 100 := by
    have hb_gt : (637 / 1000 : ℝ) < b := by nlinarith [hb_nonneg, hsum_pos, hneg_sum]
    have ht2_lt : t ^ 2 < (43 / 100 : ℝ) ^ 2 := by unfold b at hb_gt; nlinarith
    nlinarith [norm3_nonneg (smul3 (1 / 2) (add3 (P p0.1) (P p0.2)))]
  have ht_pos : 0 < t := by
    by_contra h0
    have ht0 : t = 0 := le_antisymm (not_lt.mp h0) (norm3_nonneg _)
    have hanti : dot3 (P p0.1) (P p0.2) = -1 := by rw [ht0] at ht_sq; linarith
    have hsum0 : add3 (P p0.1) (P p0.2) = (0, 0, 0) := by
      have : normSq3 (add3 (P p0.1) (P p0.2)) = 0 := by
        rw [normSq3_add, hS p0.1, hS p0.2, hanti]; ring
      exact normSq3_eq_zero_iff.mp this
    have hneg_p : P p0.2 = neg3 (P p0.1) := add3_eq_zero_iff.mp hsum0
    -- For each of the 3 remaining points `q`, `(q · P1) + (q · P2) = 0`, so `exp(k g1) + exp(k g2) ≥ 2`!
    -- Total across 3 remaining points is `≥ 6 > 5.41`, contradiction!
    have h6 : (6 : ℝ) ≤ ∑ p ∈ pairs5, Real.exp (k * dot3 (P p.1) (P p.2)) := by
      have hpair_ge2 : ∀ r : Fin 5, r ≠ p0.1 → r ≠ p0.2 →
          (2 : ℝ) ≤ Real.exp (k * dot3 (P p0.1) (P r)) + Real.exp (k * dot3 (P p0.2) (P r)) := by
        intro r _ _
        have hopp : dot3 (P p0.2) (P r) = -dot3 (P p0.1) (P r) := by rw [hneg_p, dot3_neg_left]
        rw [hopp, mul_neg]
        have hpos := Real.exp_pos (k * dot3 (P p0.1) (P r))
        rw [Real.exp_neg]
        have hmul : (Real.exp (k * dot3 (P p0.1) (P r)) + (Real.exp (k * dot3 (P p0.1) (P r)))⁻¹) *
            Real.exp (k * dot3 (P p0.1) (P r)) = (Real.exp (k * dot3 (P p0.1) (P r))) ^ 2 + 1 := by
          field_simp [ne_of_gt hpos]
        nlinarith [sq_nonneg (Real.exp (k * dot3 (P p0.1) (P r)) - 1)]
      -- Sum over all `r ∈ Finset.univ.erase p0.1 |>.erase p0.2` (cardinality 3) maps injectively into `pairs5`!
      set Rset : Finset (Fin 5) := (Finset.univ.erase p0.1).erase p0.2
      have hp0_ne : p0.1 ≠ p0.2 := ne_of_lt (Finset.mem_filter.mp hp0).2
      have hRcard : Rset.card = 3 := by
        unfold Rset
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp0_ne.symm, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _)]
        decide
      -- Use double sum `2 * ∑_{p ∈ pairs5} exp(...) = ∑_{i≠j} exp(...) ≥ 2 * ∑_{r ∈ Rset} (exp(p1·r) + exp(p2·r))`!
      have hdbl : 2 * ∑ p ∈ pairs5, Real.exp (k * dot3 (P p.1) (P p.2)) =
          ∑ i : Fin 5, ∑ j : Fin 5, if i = j then (0 : ℝ) else Real.exp (k * dot3 (P i) (P j)) := by
        have hp : pairs5 = {(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)} := by decide
        rw [hp]
        simp only [Fin.sum_univ_five, ↓reduceIte, Fin.isValue, Fin.reduceEq, Finset.sum_insert,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, and_self, and_false, false_and,
          or_self, not_false_eq_true, Finset.sum_singleton, dot3_comm]
        ring
      have hge_rows : (∑ j : Fin 5, if p0.1 = j then (0 : ℝ) else Real.exp (k * dot3 (P p0.1) (P j))) +
          (∑ j : Fin 5, if p0.2 = j then (0 : ℝ) else Real.exp (k * dot3 (P p0.2) (P j))) ≤
          ∑ i : Fin 5, ∑ j : Fin 5, if i = j then (0 : ℝ) else Real.exp (k * dot3 (P i) (P j)) := by
        have hsub : {p0.1, p0.2} ⊆ (Finset.univ : Finset (Fin 5)) := fun _ _ => Finset.mem_univ _
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun i : Fin 5 => ∑ j : Fin 5, if i = j then (0 : ℝ) else Real.exp (k * dot3 (P i) (P j))) hsub
          (fun i _ _ => Finset.sum_nonneg fun j _ => by by_cases h : i = j <;> simp [h, le_of_lt (Real.exp_pos _)])
        rwa [Finset.sum_pair hp0_ne] at h1
      have hge_R : ∑ r ∈ Rset, (Real.exp (k * dot3 (P p0.1) (P r)) + Real.exp (k * dot3 (P p0.2) (P r))) ≤
          (∑ j : Fin 5, if p0.1 = j then (0 : ℝ) else Real.exp (k * dot3 (P p0.1) (P j))) +
          (∑ j : Fin 5, if p0.2 = j then (0 : ℝ) else Real.exp (k * dot3 (P p0.2) (P j))) := by
        rw [Finset.sum_add_distrib]
        refine add_le_add ?_ ?_
        · refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Rset)
            (fun j _ _ => by by_cases h : p0.1 = j <;> simp [h, le_of_lt (Real.exp_pos _)]))
          refine Finset.sum_le_sum fun r hr => ?_
          have hne1 : p0.1 ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1.symm
          rw [if_neg hne1]
        · refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Rset)
            (fun j _ _ => by by_cases h : p0.2 = j <;> simp [h, le_of_lt (Real.exp_pos _)]))
          refine Finset.sum_le_sum fun r hr => ?_
          have hne2 : p0.2 ≠ r := (Finset.mem_erase.mp hr).1.symm
          rw [if_neg hne2]
      have hR_ge6 : (6 : ℝ) ≤ ∑ r ∈ Rset, (Real.exp (k * dot3 (P p0.1) (P r)) + Real.exp (k * dot3 (P p0.2) (P r))) := by
        calc (6 : ℝ) = ∑ _r ∈ Rset, (2 : ℝ) := by rw [Finset.sum_const, hRcard, nsmul_eq_mul]; norm_num
          _ ≤ _ := Finset.sum_le_sum fun r hr =>
              hpair_ge2 r (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 (Finset.mem_erase.mp hr).1
      -- Wait: `hge_rows` only used rows `p0.1, p0.2` (counting each `(p0.1, r)` ONCE), while `hdbl` counts EVERY pair TWICE!
      -- Even better: for each `r ∈ Rset`, BOTH `(p0.1, r)` AND `(r, p0.1)` appear in the double sum, giving `2 * 6 = 12`!
      have hge_cols : ∑ r ∈ Rset, (Real.exp (k * dot3 (P r) (P p0.1)) + Real.exp (k * dot3 (P r) (P p0.2))) ≤
          ∑ i ∈ Rset, ∑ j : Fin 5, if i = j then (0 : ℝ) else Real.exp (k * dot3 (P i) (P j)) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hne1 : r ≠ p0.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        have hne2 : r ≠ p0.2 := (Finset.mem_erase.mp hr).1
        have hsub : {p0.1, p0.2} ⊆ (Finset.univ : Finset (Fin 5)) := fun _ _ => Finset.mem_univ _
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun j : Fin 5 => if r = j then (0 : ℝ) else Real.exp (k * dot3 (P r) (P j))) hsub
          (fun j _ _ => by by_cases h : r = j <;> simp [h, le_of_lt (Real.exp_pos _)])
        rw [Finset.sum_pair hp0_ne, if_neg hne1, if_neg hne2] at h1
        exact h1
      have hdisj : Disjoint ({p0.1, p0.2} : Finset (Fin 5)) Rset := by
        rw [Finset.disjoint_left]; intro x hx hxR
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hxR).2).1 rfl
        · exact (Finset.mem_erase.mp hxR).1 rfl
      have hsplit_all :
          (∑ i ∈ ({p0.1, p0.2} : Finset (Fin 5)), ∑ j : Fin 5, if i = j then (0 : ℝ) else Real.exp (k * dot3 (P i) (P j))) +
          (∑ i ∈ Rset, ∑ j : Fin 5, if i = j then (0 : ℝ) else Real.exp (k * dot3 (P i) (P j))) ≤
          ∑ i : Fin 5, ∑ j : Fin 5, if i = j then (0 : ℝ) else Real.exp (k * dot3 (P i) (P j)) := by
        rw [← Finset.sum_union hdisj]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => Finset.sum_nonneg fun j _ => by by_cases h : i = j <;> simp [h, le_of_lt (Real.exp_pos _)])
      rw [Finset.sum_pair hp0_ne] at hsplit_all
      have hcols_eq : ∑ r ∈ Rset, (Real.exp (k * dot3 (P r) (P p0.1)) + Real.exp (k * dot3 (P r) (P p0.2))) =
          ∑ r ∈ Rset, (Real.exp (k * dot3 (P p0.1) (P r)) + Real.exp (k * dot3 (P p0.2) (P r))) := by
        refine Finset.sum_congr rfl fun r _ => by rw [dot3_comm (P r) (P p0.1), dot3_comm (P r) (P p0.2)]
      linarith
    linarith [sum_exp_le_FkSphere (k := k) (by linarith) hS hD]
  exact ⟨ht_pos, ht_lt⟩

/-! ## Section 4: Section 4.2–4.6 Bootstrap (`t ≤ 0.16`) & Section 5 Entropy Lemma (`sin d < 0.20`) -/

/-- Exact planar angle parameterization of ANY unit vector `(x, y)` on `S¹` with `x ≥ -s` (`s ∈ [0, 1)`):
    there exists `θ ∈ [-π/2 - arcsin s, π/2 + arcsin s]` with `cos θ = x` and `sin θ = y`! -/
lemma unit2_angle_semicircle {x y s : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hx : -s ≤ x) :
    ∃ θ : ℝ, -(Real.pi / 2 + Real.arcsin s) ≤ θ ∧ θ ≤ Real.pi / 2 + Real.arcsin s ∧
      Real.cos θ = x ∧ Real.sin θ = y := by
  have hy_abs : |y| ≤ 1 := by
    have : y ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hy_lo : -1 ≤ y := (abs_le.mp hy_abs).1
  have hy_hi : y ≤ 1 := (abs_le.mp hy_abs).2
  have has_nn : 0 ≤ Real.arcsin s := Real.arcsin_nonneg.mpr hs0
  have hcos_arcsin_y : Real.cos (Real.arcsin y) = Real.sqrt (1 - y ^ 2) := Real.cos_arcsin y
  have hsqrt_x : Real.sqrt (1 - y ^ 2) = |x| := by
    have h1 : 1 - y ^ 2 = x ^ 2 := by linarith
    rw [h1, Real.sqrt_sq_eq_abs]
  by_cases hx0 : 0 ≤ x
  · refine ⟨Real.arcsin y, ?_, ?_, ?_, Real.sin_arcsin hy_lo hy_hi⟩
    · linarith [Real.neg_pi_div_two_le_arcsin y]
    · linarith [Real.arcsin_le_pi_div_two y]
    · rw [hcos_arcsin_y, hsqrt_x, abs_of_nonneg hx0]
  · push Not at hx0
    have hxs : |x| ≤ s := by rw [abs_of_neg hx0]; linarith
    have has_x_le : Real.arcsin (-x) ≤ Real.arcsin s := Real.arcsin_le_arcsin (by linarith)
    have hpi_id : Real.arcsin (-x) + Real.arcsin |y| = Real.pi / 2 := by
      have hsin_eq : Real.sin (Real.pi / 2 - Real.arcsin (-x)) = |y| := by
        rw [Real.sin_pi_div_two_sub, Real.cos_arcsin]
        have h1 : 1 - (-x) ^ 2 = y ^ 2 := by linarith
        rw [h1, Real.sqrt_sq_eq_abs]
      have harg_lo : -(Real.pi / 2) ≤ Real.pi / 2 - Real.arcsin (-x) := by
        linarith [Real.arcsin_le_pi_div_two (-x), Real.pi_pos]
      have harg_hi : Real.pi / 2 - Real.arcsin (-x) ≤ Real.pi / 2 := by
        linarith [Real.arcsin_nonneg.mpr (show 0 ≤ -x by linarith)]
      have heq := Real.arcsin_sin harg_lo harg_hi
      rw [hsin_eq] at heq; linarith
    by_cases hy0 : 0 ≤ y
    · refine ⟨Real.pi - Real.arcsin y, ?_, ?_, ?_, ?_⟩
      · linarith [Real.arcsin_le_pi_div_two y, Real.pi_pos]
      · rw [abs_of_nonneg hy0] at hpi_id; linarith
      · rw [Real.cos_pi_sub, hcos_arcsin_y, hsqrt_x, abs_of_neg hx0]; ring
      · rw [Real.sin_pi_sub, Real.sin_arcsin hy_lo hy_hi]
    · push Not at hy0
      refine ⟨-Real.pi - Real.arcsin y, ?_, ?_, ?_, ?_⟩
      · rw [abs_of_neg hy0, Real.arcsin_neg y] at hpi_id; linarith [has_x_le]
      · linarith [Real.neg_pi_div_two_le_arcsin y, Real.pi_pos]
      · rw [show -Real.pi - Real.arcsin y = -(Real.arcsin y + Real.pi) by ring, Real.cos_neg,
          Real.cos_add_pi, hcos_arcsin_y, hsqrt_x, abs_of_neg hx0]; ring
      · rw [show -Real.pi - Real.arcsin y = -(Real.arcsin y + Real.pi) by ring, Real.sin_neg,
          Real.sin_add_pi, neg_neg, Real.sin_arcsin hy_lo hy_hi]

/-- **Core Endpoint-Pair Bound (4.5):** Given two unit vectors `P1, P2` with `P_i = r_i e_i + z_i U`,
    `e_1 · e_2 = -cos(2d)`, `w_i = z_i / r_i`, then
    `D^2 := |(P1 + P2)/2|^2 ≤ sin^2 d + ((|w1| + |w2|) / 2)^2`! -/
lemma endpoint_D_sq_bound {r1 r2 z1 z2 d : ℝ}
    (hr1 : 0 < r1) (hr2 : 0 < r2) (h1 : r1 ^ 2 + z1 ^ 2 = 1) (h2 : r2 ^ 2 + z2 ^ 2 = 1) :
    (1 + (r1 * r2 * (-Real.cos (2 * d)) + z1 * z2)) / 2 ≤
      (Real.sin d) ^ 2 + ((|z1 / r1| + |z2 / r2|) / 2) ^ 2 := by
  set w1 := z1 / r1
  set w2 := z2 / r2
  have hw1 : r1 ^ 2 * (1 + w1 ^ 2) = 1 := by unfold w1; field_simp [ne_of_gt hr1]; linarith
  have hw2 : r2 ^ 2 * (1 + w2 ^ 2) = 1 := by unfold w2; field_simp [ne_of_gt hr2]; linarith
  have h1r1r2 : 1 = r1 * r2 * Real.sqrt ((1 + w1 ^ 2) * (1 + w2 ^ 2)) := by
    have hsq : (r1 * r2 * Real.sqrt ((1 + w1 ^ 2) * (1 + w2 ^ 2))) ^ 2 = 1 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      calc r1 ^ 2 * r2 ^ 2 * ((1 + w1 ^ 2) * (1 + w2 ^ 2)) =
            (r1 ^ 2 * (1 + w1 ^ 2)) * (r2 ^ 2 * (1 + w2 ^ 2)) := by ring
        _ = 1 * 1 := by rw [hw1, hw2]
        _ = 1 := one_mul 1
    have hpos : 0 ≤ r1 * r2 * Real.sqrt ((1 + w1 ^ 2) * (1 + w2 ^ 2)) := by positivity
    nlinarith
  have hamgm : Real.sqrt ((1 + w1 ^ 2) * (1 + w2 ^ 2)) ≤ 1 + (w1 ^ 2 + w2 ^ 2) / 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [sq_nonneg (w1 ^ 2 - w2 ^ 2)]
  have hcos2 : 1 - Real.cos (2 * d) = 2 * (Real.sin d) ^ 2 := by
    rw [Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq d]
  have hz1z2 : z1 * z2 = r1 * r2 * (w1 * w2) := by unfold w1 w2; field_simp [ne_of_gt hr1, ne_of_gt hr2]
  have hr1r2_le : r1 * r2 ≤ 1 := by
    have hr1_le : r1 ≤ 1 := by nlinarith [sq_nonneg z1]
    have hr2_le : r2 ≤ 1 := by nlinarith [sq_nonneg z2]
    nlinarith
  have hstep1 : 1 + (r1 * r2 * (-Real.cos (2 * d)) + z1 * z2) ≤
      r1 * r2 * (2 * (Real.sin d) ^ 2 + (w1 ^ 2 + w2 ^ 2) / 2 + w1 * w2) := by
    have hmul := mul_le_mul_of_nonneg_left hamgm (mul_nonneg (le_of_lt hr1) (le_of_lt hr2))
    have h1le : 1 ≤ r1 * r2 * (1 + (w1 ^ 2 + w2 ^ 2) / 2) := by linarith [h1r1r2]
    rw [hz1z2]
    calc 1 + (r1 * r2 * (-Real.cos (2 * d)) + r1 * r2 * (w1 * w2))
        ≤ r1 * r2 * (1 + (w1 ^ 2 + w2 ^ 2) / 2) + (r1 * r2 * (-Real.cos (2 * d)) + r1 * r2 * (w1 * w2)) := by linarith
      _ = r1 * r2 * ((1 - Real.cos (2 * d)) + (w1 ^ 2 + w2 ^ 2) / 2 + w1 * w2) := by ring
      _ = r1 * r2 * (2 * (Real.sin d) ^ 2 + (w1 ^ 2 + w2 ^ 2) / 2 + w1 * w2) := by rw [hcos2]
  have hstep2 : (w1 ^ 2 + w2 ^ 2) / 2 + w1 * w2 ≤ ((|w1| + |w2|) ^ 2) / 2 := by
    have : w1 * w2 ≤ |w1| * |w2| := by
      rw [← abs_mul]; exact le_abs_self _
    rw [add_sq, sq_abs, sq_abs]; linarith
  have hstep3 : 0 ≤ 2 * (Real.sin d) ^ 2 + ((|w1| + |w2|) ^ 2) / 2 := by positivity
  have hstep4 : r1 * r2 * (2 * (Real.sin d) ^ 2 + ((|w1| + |w2|) ^ 2) / 2) ≤
      2 * (Real.sin d) ^ 2 + ((|w1| + |w2|) ^ 2) / 2 := by nlinarith
  have hstep1' : r1 * r2 * (2 * (Real.sin d) ^ 2 + (w1 ^ 2 + w2 ^ 2) / 2 + w1 * w2) ≤
      r1 * r2 * (2 * (Real.sin d) ^ 2 + ((|w1| + |w2|) ^ 2) / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (le_of_lt hr1) (le_of_lt hr2))
  linarith

/-- **One-Step Bootstrap Engine:**
    Given `T, α0, Z, R, cEps, t_next`, verifies that `t ≤ T` implies `t < t_next`!
    We apply this 3 times: `(0.43 -> 0.34)`, `(0.34 -> 0.26)`, `(0.26 -> 0.16)`! -/
theorem bootstrap_step {k : ℝ} (hk : 20 ≤ k) {P : Fin 5 → Vec3}
    (hS : ∀ i, OnSphere (P i)) (hD : Pairwise (fun i j => P i ≠ P j))
    (hE : FkSphere k P < 541 / 100) {p0 : Fin 5 × Fin 5} (hp0 : p0 ∈ pairs5)
    (hmin : ∀ p ∈ pairs5, dot3 (P p0.1) (P p0.2) ≤ dot3 (P p.1) (P p.2))
    {T α0 Z R cEps t_next : ℝ}
    (hT : norm3 (smul3 (1 / 2) (add3 (P p0.1) (P p0.2))) ≤ T)
    (hT1 : T < 1) (hα0_pos : 0 < α0) (hα0 : α0 ^ 2 ≤ 1 - T ^ 2)
    (hZ : (85 / 1000 + T) / α0 ≤ Z) (hZ1 : Z < 1) (hR_pos : 0 < R) (hR : R ^ 2 ≤ 1 - Z ^ 2)
    (hcEps_pos : 0 < cEps) (hcEps : cEps ^ 2 ≤ 1 - ((85 / 1000 + Z ^ 2) / R ^ 2) ^ 2)
    (hsinEps_lt1 : (85 / 1000 + Z ^ 2) / R ^ 2 < 1)
    (htn_pos : 0 < t_next) (hP_lt1 : (5 / 100) / (t_next * R) < 1)
    (hdenom_pos : 0 < cEps - Z * T / (R * α0))
    -- Neg-d condition: `sNeg := ((5/100)/R^2 * (1 + Z/α0)) / (cEps - Z*T/(R*α0))` gives `D^2 < t_next^2`
    (hNeg : let sNeg := ((5 / 100) / R ^ 2 * (1 + Z / α0)) / (cEps - Z * T / (R * α0))
            sNeg ^ 2 + ((5 / 100 / R + T * sNeg) / α0) ^ 2 < t_next ^ 2)
    -- Pos-d condition: either simple `(4.7)` or refined `(4.8)` gives `D^2 < t_next^2`
    (hPos : let tsPos := min ((5 / 100) / R) ((152 / 10000 + (25 / 1000) * (1 / R - 1)) / Real.sqrt (1 - ((5 / 100) / (t_next * R)) ^ 2))
            (tsPos / t_next) ^ 2 + ((5 / 100 / R + tsPos) / α0) ^ 2 < t_next ^ 2) :
    norm3 (smul3 (1 / 2) (add3 (P p0.1) (P p0.2))) < t_next := by
  by_contra hge
  push Not at hge
  set A1 := P p0.1
  set A2 := P p0.2
  set c := smul3 (1 / 2) (add3 A1 A2)
  set t := norm3 c
  have ht_pos : 0 < t := lt_of_lt_of_le htn_pos hge
  have ht_sq : t ^ 2 = (1 + dot3 A1 A2) / 2 := by
    unfold t c; rw [norm3_sq, normSq3_smul, normSq3_add, hS p0.1, hS p0.2]; ring
  set α := Real.sqrt (1 - t ^ 2)
  have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith
  have hα_pos : 0 < α := Real.sqrt_pos.mpr h1mt2
  have hα_sq : α ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (le_of_lt h1mt2)
  have hα_ge : α0 ≤ α := by nlinarith [hα0, hα_sq, hα0_pos, hα_pos, hT]
  -- Unit axis `U = (A1 - A2) / (2α)`, orthonormal to `c`!
  set U := smul3 (1 / (2 * α)) (sub3 A1 A2)
  have hU : normSq3 U = 1 := by
    unfold U; rw [normSq3_smul, normSq3_sub, hS p0.1, hS p0.2]
    have hdot : dot3 A1 A2 = 2 * t ^ 2 - 1 := by linarith
    rw [hdot]; field_simp [ne_of_gt hα_pos]; nlinarith [hα_sq]
  have hcU : dot3 c U = 0 := by
    unfold c U; rw [dot3_smul_left, dot3_smul_right, dot3_add_left, dot3_sub_right, dot3_sub_right]
    have hs1 : dot3 A1 A1 = 1 := hS p0.1
    have hs2 : dot3 A2 A2 = 1 := hS p0.2
    rw [hs1, hs2, dot3_comm A2 A1]; ring
  have hA1_eq : A1 = add3 c (smul3 α U) := by
    apply vec3_eq_of_coords <;> (unfold c U add3 sub3 smul3; dsimp only; field_simp [ne_of_gt hα_pos]; ring)
  have hA2_eq : A2 = sub3 c (smul3 α U) := by
    apply vec3_eq_of_coords <;> (unfold c U sub3 add3 smul3; dsimp only; field_simp [ne_of_gt hα_pos]; ring)
  -- Orthonormal basis `(U, E1, E2)` with `E1 = -c / t`!
  set E1 := smul3 (-1 / t) c
  set E2 := cross3 U E1
  have hE1 : normSq3 E1 = 1 := by
    unfold E1; rw [normSq3_smul]; change (-1 / t) ^ 2 * normSq3 c = 1
    rw [← norm3_sq c]; change (-1 / t) ^ 2 * t ^ 2 = 1; field_simp [ne_of_gt ht_pos]
  have hUE1 : dot3 U E1 = 0 := by
    unfold E1; rw [dot3_smul_right, dot3_comm U c, hcU, mul_zero]
  have hE2 : normSq3 E2 = 1 := by unfold E2; rw [normSq3_cross, hU, hE1, hUE1]; ring
  have hUE2 : dot3 U E2 = 0 := by rw [dot3_comm]; exact dot3_cross_left U E1
  have hE1E2 : dot3 E1 E2 = 0 := by rw [dot3_comm]; exact dot3_cross_right U E1
  -- Extract the 3 remaining indices `{q0, q1, q2} = Fin 5 \ {p0.1, p0.2}`!
  have hp0_lt : p0.1 < p0.2 := (Finset.mem_filter.mp hp0).2
  have hp0_ne : p0.1 ≠ p0.2 := ne_of_lt hp0_lt
  set Rset : Finset (Fin 5) := (Finset.univ.erase p0.1).erase p0.2
  have hRcard : Rset.card = 3 := by
    unfold Rset
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp0_ne.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _)]
    decide
  rcases Finset.card_eq_three.mp hRcard with ⟨q0, q1, q2, hq01, hq02, hq12, hRset_eq⟩
  have hq_mem : ∀ q ∈ ({q0, q1, q2} : Finset (Fin 5)), q ≠ p0.1 ∧ q ≠ p0.2 := by
    intro q hq; rw [← hRset_eq] at hq
    exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1, (Finset.mem_erase.mp hq).1⟩
  -- Helper: for any `q ≠ p0.1, p0.2`, `c · P q < 0.05`, `|z_q| ≤ Z`, `r_q ≥ R`, and angle `θ_q` exists!
  have hpair_sym : ∀ i j : Fin 5, i ≠ j → ∃ p ∈ pairs5, dot3 (P p.1) (P p.2) = dot3 (P i) (P j) ∧
      ((p.1 = i ∧ p.2 = j) ∨ (p.1 = j ∧ p.2 = i)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨(i, j), pair_mem_pairs5 hlt, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(j, i), pair_mem_pairs5 hgt, dot3_comm _ _, Or.inr ⟨rfl, rfl⟩⟩
  have hq_props : ∀ q : Fin 5, q ≠ p0.1 → q ≠ p0.2 →
      let z := dot3 (P q) U
      let x := dot3 (P q) E1
      let y := dot3 (P q) E2
      let r := Real.sqrt (1 - z ^ 2)
      dot3 c (P q) < 5 / 100 ∧ |z| ≤ Z ∧ R ≤ r ∧ 0 < r ∧ x ^ 2 + y ^ 2 = r ^ 2 ∧
      dot3 (P q) A1 = dot3 c (P q) + α * z ∧ dot3 (P q) A2 = dot3 c (P q) - α * z ∧
      dot3 c (P q) = -t * x := by
    intro q hq1 hq2 z x y r
    have hA1q : dot3 (P q) A1 = dot3 c (P q) + α * z := by
      rw [hA1_eq, dot3_add_right, dot3_comm (P q) c, dot3_smul_right]
    have hA2q : dot3 (P q) A2 = dot3 c (P q) - α * z := by
      rw [hA2_eq, dot3_sub_right, dot3_comm (P q) c, dot3_smul_right]
    have hc_dot : dot3 c (P q) = -t * x := by
      unfold x E1; rw [dot3_smul_right, dot3_comm (P q) c]; field_simp [ne_of_gt ht_pos]
    rcases hpair_sym q p0.1 hq1 with ⟨pa, hpa, hpa_eq, hpa_idx⟩
    rcases hpair_sym q p0.2 hq2 with ⟨pb, hpb, hpb_eq, hpb_idx⟩
    have hpa_ne_pb : pa ≠ pb := by
      intro heq; rw [heq] at hpa_idx
      rcases hpa_idx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hpb_idx with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact hp0_ne (h2.symm.trans h4)
      · exact hq2 (h1.symm.trans h3)
      · exact hq1 (h1.symm.trans h3).symm
      · exact hp0_ne (h1.symm.trans h3)
    have havg := avg2_dot_lt_005 hk hS hD hE hpa hpb hpa_ne_pb
    rw [hpa_eq, hpb_eq] at havg
    have hc_lt : dot3 c (P q) < 5 / 100 := by linarith [hA1q, hA2q]
    have hd1 := dot_lt_085 hk hS hD hE hq1
    have hd2 := dot_lt_085 hk hS hD hE hq2
    have hc_ge : -t ≤ dot3 c (P q) := by
      have hcs := abs_dot3_le c (P q)
      have hPq1 : norm3 (P q) = 1 := by unfold norm3; rw [hS q, Real.sqrt_one]
      rw [hPq1, mul_one] at hcs; exact (abs_le.mp hcs).1
    have hz_le : |z| ≤ Z := by
      have h1 : α * z ≤ 85 / 1000 + t := by linarith
      have h2 : -(α * z) ≤ 85 / 1000 + t := by linarith
      have h3 : α * |z| ≤ 85 / 1000 + T := by
        rcases le_total 0 z with hz | hz
        · rw [abs_of_nonneg hz]; linarith
        · rw [abs_of_nonpos hz]; linarith
      have h4 : α0 * |z| ≤ 85 / 1000 + T :=
        le_trans (mul_le_mul_of_nonneg_right hα_ge (abs_nonneg z)) h3
      have h5 : |z| ≤ (85 / 1000 + T) / α0 := (le_div_iff₀ hα0_pos).mpr (by linarith)
      linarith
    have hparseval : x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
      have hp := parseval_of_frame hU hE1 hE2 hUE1 hUE2 hE1E2 (P q)
      rw [hS q] at hp; linarith
    have hr_sq : r ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (by linarith [sq_nonneg x, sq_nonneg y])
    have hr_ge : R ≤ r := by
      have hz2 : z ^ 2 ≤ Z ^ 2 := by
        rw [← sq_abs z]; exact sq_le_sq' (by linarith only [abs_nonneg z, hz_le]) hz_le
      exact (Real.le_sqrt (le_of_lt hR_pos) (by linarith only [hparseval, sq_nonneg x, sq_nonneg y])).mpr
        (by linarith only [hR, hz2])
    exact ⟨hc_lt, hz_le, hr_ge, lt_of_lt_of_le hR_pos hr_ge, by linarith, hA1q, hA2q, hc_dot⟩
  -- Obtain angles `θ` in `[-π/2 - P_ang, π/2 + P_ang]` for `q0, q1, q2`!
  set sP := (5 / 100) / (t_next * R)
  have hsP0 : 0 ≤ sP := by positivity
  have hangle : ∀ q : Fin 5, q ≠ p0.1 → q ≠ p0.2 →
      ∃ θ : ℝ, -(Real.pi / 2 + Real.arcsin sP) ≤ θ ∧ θ ≤ Real.pi / 2 + Real.arcsin sP ∧
        Real.sqrt (1 - (dot3 (P q) U) ^ 2) * Real.cos θ = dot3 (P q) E1 ∧
        Real.sqrt (1 - (dot3 (P q) U) ^ 2) * Real.sin θ = dot3 (P q) E2 := by
    intro q hq1 hq2
    obtain ⟨hc_lt, _, hr_ge, hr_pos, hxy, _, _, hc_dot⟩ := hq_props q hq1 hq2
    set r := Real.sqrt (1 - (dot3 (P q) U) ^ 2)
    have hx_ge : -sP ≤ dot3 (P q) E1 / r := by
      have h1 : -((5 / 100) / (t * r)) ≤ dot3 (P q) E1 / r := by
        rw [le_div_iff₀ hr_pos]
        have h2 : -(5 / 100 : ℝ) < t * dot3 (P q) E1 := by linarith
        have h3 : (5 / 100) / (t * r) * r = (5 / 100) / t := by field_simp [ne_of_gt ht_pos, ne_of_gt hr_pos]
        have h4 : -((5 / 100) / t) < dot3 (P q) E1 := by rw [← neg_div, div_lt_iff₀ ht_pos]; linarith
        linarith [show -((5 / 100) / (t * r)) * r = -((5 / 100) / t) by linarith]
      have h2 : (5 / 100) / (t * r) ≤ sP := by
        unfold sP; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul hge hr_ge (le_of_lt hR_pos) (le_of_lt ht_pos))
      linarith
    have hunit : (dot3 (P q) E1 / r) ^ 2 + (dot3 (P q) E2 / r) ^ 2 = 1 := by
      field_simp [ne_of_gt hr_pos]; linarith
    rcases unit2_angle_semicircle hunit hsP0 hP_lt1 hx_ge with ⟨θ, hθ1, hθ2, hcos, hsin⟩
    refine ⟨θ, hθ1, hθ2, ?_, ?_⟩
    · rw [hcos]; field_simp [ne_of_gt hr_pos]
    · rw [hsin]; field_simp [ne_of_gt hr_pos]
  rcases hangle q0 (hq_mem q0 (by simp)).1 (hq_mem q0 (by simp)).2 with ⟨th0, hth0_lo, hth0_hi, hth0_c, hth0_s⟩
  rcases hangle q1 (hq_mem q1 (by simp)).1 (hq_mem q1 (by simp)).2 with ⟨th1, hth1_lo, hth1_hi, hth1_c, hth1_s⟩
  rcases hangle q2 (hq_mem q2 (by simp)).1 (hq_mem q2 (by simp)).2 with ⟨th2, hth2_lo, hth2_hi, hth2_c, hth2_s⟩
  -- Sort `(q0, q1, q2)` into `(i1, i0, i2)` with `θ1 ≤ θ0 ≤ θ2`!
  have hsort : ∃ (i1 i0 i2 : Fin 5) (θ1 θ0 θ2 : ℝ),
      i1 ≠ i0 ∧ i1 ≠ i2 ∧ i0 ≠ i2 ∧
      i1 ≠ p0.1 ∧ i1 ≠ p0.2 ∧ i0 ≠ p0.1 ∧ i0 ≠ p0.2 ∧ i2 ≠ p0.1 ∧ i2 ≠ p0.2 ∧
      -(Real.pi / 2 + Real.arcsin sP) ≤ θ1 ∧ θ1 ≤ θ0 ∧ θ0 ≤ θ2 ∧ θ2 ≤ Real.pi / 2 + Real.arcsin sP ∧
      Real.sqrt (1 - (dot3 (P i1) U) ^ 2) * Real.cos θ1 = dot3 (P i1) E1 ∧
      Real.sqrt (1 - (dot3 (P i1) U) ^ 2) * Real.sin θ1 = dot3 (P i1) E2 ∧
      Real.sqrt (1 - (dot3 (P i0) U) ^ 2) * Real.cos θ0 = dot3 (P i0) E1 ∧
      Real.sqrt (1 - (dot3 (P i0) U) ^ 2) * Real.sin θ0 = dot3 (P i0) E2 ∧
      Real.sqrt (1 - (dot3 (P i2) U) ^ 2) * Real.cos θ2 = dot3 (P i2) E1 ∧
      Real.sqrt (1 - (dot3 (P i2) U) ^ 2) * Real.sin θ2 = dot3 (P i2) E2 := by
    have hm0 := hq_mem q0 (by simp); have hm1 := hq_mem q1 (by simp); have hm2 := hq_mem q2 (by simp)
    rcases le_total th0 th1 with h01 | h10
    · rcases le_total th1 th2 with h12 | h21
      · exact ⟨q0, q1, q2, th0, th1, th2, hq01, hq02, hq12, hm0.1, hm0.2, hm1.1, hm1.2, hm2.1, hm2.2,
          hth0_lo, h01, h12, hth2_hi, hth0_c, hth0_s, hth1_c, hth1_s, hth2_c, hth2_s⟩
      · rcases le_total th0 th2 with h02 | h20
        · exact ⟨q0, q2, q1, th0, th2, th1, hq02, hq01, hq12.symm, hm0.1, hm0.2, hm2.1, hm2.2, hm1.1, hm1.2,
            hth0_lo, h02, h21, hth1_hi, hth0_c, hth0_s, hth2_c, hth2_s, hth1_c, hth1_s⟩
        · exact ⟨q2, q0, q1, th2, th0, th1, hq02.symm, hq12.symm, hq01, hm2.1, hm2.2, hm0.1, hm0.2, hm1.1, hm1.2,
            hth2_lo, h20, h01, hth1_hi, hth2_c, hth2_s, hth0_c, hth0_s, hth1_c, hth1_s⟩
    · rcases le_total th0 th2 with h02 | h20
      · exact ⟨q1, q0, q2, th1, th0, th2, hq01.symm, hq12, hq02, hm1.1, hm1.2, hm0.1, hm0.2, hm2.1, hm2.2,
          hth1_lo, h10, h02, hth2_hi, hth1_c, hth1_s, hth0_c, hth0_s, hth2_c, hth2_s⟩
      · rcases le_total th1 th2 with h12 | h21
        · exact ⟨q1, q2, q0, th1, th2, th0, hq12, hq01.symm, hq02.symm, hm1.1, hm1.2, hm2.1, hm2.2, hm0.1, hm0.2,
            hth1_lo, h12, h20, hth0_hi, hth1_c, hth1_s, hth2_c, hth2_s, hth0_c, hth0_s⟩
        · exact ⟨q2, q1, q0, th2, th1, th0, hq12.symm, hq02.symm, hq01.symm, hm2.1, hm2.2, hm1.1, hm1.2, hm0.1, hm0.2,
            hth2_lo, h21, h10, hth0_hi, hth2_c, hth2_s, hth1_c, hth1_s, hth0_c, hth0_s⟩
  rcases hsort with ⟨i1, i0, i2, θ1, θ0, θ2, hi10, hi12, hi02, hi1a, hi1b, hi0a, hi0b, hi2a, hi2b,
    hθ1_lo, hθ10, hθ02, hθ2_hi, h1c, h1s, h0c, h0s, h2c, h2s⟩
  obtain ⟨hc1_lt, hz1_le, hr1_ge, hr1_pos, _, hA1_1, hA2_1, hc1_eq⟩ := hq_props i1 hi1a hi1b
  obtain ⟨hc0_lt, hz0_le, hr0_ge, hr0_pos, _, _, _, _⟩ := hq_props i0 hi0a hi0b
  obtain ⟨hc2_lt, hz2_le, hr2_ge, hr2_pos, _, hA1_2, hA2_2, hc2_eq⟩ := hq_props i2 hi2a hi2b
  set z1 := dot3 (P i1) U; set z0 := dot3 (P i0) U; set z2 := dot3 (P i2) U
  set r1 := Real.sqrt (1 - z1 ^ 2); set r0 := Real.sqrt (1 - z0 ^ 2); set r2 := Real.sqrt (1 - z2 ^ 2)
  have hZ_nn : 0 ≤ Z := le_trans (abs_nonneg z1) hz1_le
  have hZ2_le1 : Z ^ 2 ≤ 1 := by
    rw [← one_pow 2]; exact sq_le_sq' (by linarith) (le_of_lt hZ1)
  have hr1_sq : r1 ^ 2 + z1 ^ 2 = 1 := by
    have hz2 : z1 ^ 2 ≤ Z ^ 2 := by rw [← sq_abs z1]; exact sq_le_sq' (by linarith [abs_nonneg z1]) hz1_le
    have : 0 ≤ 1 - z1 ^ 2 := by linarith
    rw [Real.sq_sqrt this]; ring
  have hr2_sq : r2 ^ 2 + z2 ^ 2 = 1 := by
    have hz2 : z2 ^ 2 ≤ Z ^ 2 := by rw [← sq_abs z2]; exact sq_le_sq' (by linarith [abs_nonneg z2]) hz2_le
    have : 0 ≤ 1 - z2 ^ 2 := by linarith
    rw [Real.sq_sqrt this]; ring
  -- Dot product in orthonormal basis `(U, E1, E2)`
  have hdot_basis : ∀ (ia ib : Fin 5) (θa θb : ℝ),
      Real.sqrt (1 - (dot3 (P ia) U) ^ 2) * Real.cos θa = dot3 (P ia) E1 →
      Real.sqrt (1 - (dot3 (P ia) U) ^ 2) * Real.sin θa = dot3 (P ia) E2 →
      Real.sqrt (1 - (dot3 (P ib) U) ^ 2) * Real.cos θb = dot3 (P ib) E1 →
      Real.sqrt (1 - (dot3 (P ib) U) ^ 2) * Real.sin θb = dot3 (P ib) E2 →
      dot3 (P ia) (P ib) = Real.sqrt (1 - (dot3 (P ia) U) ^ 2) * Real.sqrt (1 - (dot3 (P ib) U) ^ 2) *
        Real.cos (θb - θa) + dot3 (P ia) U * dot3 (P ib) U := by
    intro ia ib θa θb ha_c ha_s hb_c hb_s
    have hR := (ortho_of_frame hU hE1 hE2 hUE1 hUE2 hE1E2 (P ia) (P ib)).symm
    change dot3 (P ia) (P ib) = dot3 (P ia) U * dot3 (P ib) U + dot3 (P ia) E1 * dot3 (P ib) E1 +
        dot3 (P ia) E2 * dot3 (P ib) E2 at hR
    rw [hR, ← ha_c, ← ha_s, ← hb_c, ← hb_s, Real.cos_sub]
    ring
  have hd12 : dot3 (P i1) (P i2) = r1 * r2 * Real.cos (θ2 - θ1) + z1 * z2 := hdot_basis i1 i2 θ1 θ2 h1c h1s h2c h2s
  have hd10 : dot3 (P i1) (P i0) = r1 * r0 * Real.cos (θ0 - θ1) + z1 * z0 := hdot_basis i1 i0 θ1 θ0 h1c h1s h0c h0s
  have hd02 : dot3 (P i0) (P i2) = r0 * r2 * Real.cos (θ2 - θ0) + z0 * z2 := hdot_basis i0 i2 θ0 θ2 h0c h0s h2c h2s
  -- Set `d = (θ2 - θ1 - π)/2`, `μ = (θ1 + θ2)/2`!
  set d := (θ2 - θ1 - Real.pi) / 2
  set μ := (θ1 + θ2) / 2
  have hcos_12 : Real.cos (θ2 - θ1) = -Real.cos (2 * d) := by
    rw [show θ2 - θ1 = 2 * d + Real.pi by unfold d; ring, Real.cos_add_pi]
  -- `D^2 ≥ t^2 ≥ t_next^2` by minimality of `p0`!
  rcases hpair_sym i1 i2 hi12 with ⟨p12, hp12, hp12_eq, _⟩
  have hD_ge_t : t ^ 2 ≤ (1 + dot3 (P i1) (P i2)) / 2 := by
    have hm := hmin p12 hp12; rw [hp12_eq] at hm; linarith [ht_sq]
  have hD_ub := endpoint_D_sq_bound hr1_pos hr2_pos hr1_sq hr2_sq (d := d)
  rw [← hcos_12, ← hd12] at hD_ub
  -- Key aggregate bound (4.30): `α * (|w1| + |w2|) ≤ 0.10 / R + 2 * t * |sin d|`!
  have hsum_pos := sum_pos_dots_lt_010 hk hS hD hE
  -- Show `c·P1 / r1 + c·P2 / r2 = 2 * t * sin d * cos μ`!
  have hc_sum_trig : dot3 c (P i1) / r1 + dot3 c (P i2) / r2 = 2 * t * Real.sin d * Real.cos μ := by
    rw [hc1_eq, hc2_eq, ← h1c, ← h2c]
    have h1 : -t * (r1 * Real.cos θ1) / r1 = -t * Real.cos θ1 := by field_simp [ne_of_gt hr1_pos]
    have h2 : -t * (r2 * Real.cos θ2) / r2 = -t * Real.cos θ2 := by field_simp [ne_of_gt hr2_pos]
    rw [h1, h2]
    have hθ1_eq : θ1 = μ - (Real.pi / 2 + d) := by unfold μ d; ring
    have hθ2_eq : θ2 = μ + (Real.pi / 2 + d) := by unfold μ d; ring
    have hc : Real.cos (Real.pi / 2 + d) = -Real.sin d := by
      rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
    rw [hθ1_eq, hθ2_eq, Real.cos_sub μ, Real.cos_add μ, hc]; ring
  -- Bound `α * (|z1/r1| + |z2/r2|) ≤ 0.10 / R + 2 * t * |sin d|`!
  have hw_sum : α * (|z1 / r1| + |z2 / r2|) ≤ (1 / 10) / R + 2 * t * |Real.sin d| := by
    -- Pick the sign `s1 ∈ {A1, A2}` giving `c·P1 + α*|z1|`, and `s2 ∈ {A1, A2}` giving `c·P2 + α*|z2|`!
    have hex1 : ∃ pa1 ∈ pairs5, dot3 (P pa1.1) (P pa1.2) = dot3 c (P i1) + α * |z1| ∧
        (pa1.1 = i1 ∨ pa1.2 = i1) := by
      by_cases hz : 0 ≤ z1
      · rcases hpair_sym i1 p0.1 hi1a with ⟨p, hp, heq, hidx⟩
        refine ⟨p, hp, ?_, by rcases hidx with ⟨h, _⟩ | ⟨_, h⟩ <;> simp [h]⟩
        rw [heq, hA1_1, abs_of_nonneg hz]
      · rcases hpair_sym i1 p0.2 hi1b with ⟨p, hp, heq, hidx⟩
        refine ⟨p, hp, ?_, by rcases hidx with ⟨h, _⟩ | ⟨_, h⟩ <;> simp [h]⟩
        rw [heq, hA2_1, abs_of_neg (not_le.mp hz)]; ring
    have hex2 : ∃ pa2 ∈ pairs5, dot3 (P pa2.1) (P pa2.2) = dot3 c (P i2) + α * |z2| ∧
        (pa2.1 = i2 ∨ pa2.2 = i2) ∧ (pa2.1 = p0.1 ∨ pa2.2 = p0.1 ∨ pa2.1 = p0.2 ∨ pa2.2 = p0.2) := by
      by_cases hz : 0 ≤ z2
      · rcases hpair_sym i2 p0.1 hi2a with ⟨p, hp, heq, hidx⟩
        refine ⟨p, hp, ?_, by rcases hidx with ⟨h, _⟩ | ⟨_, h⟩ <;> simp [h], by rcases hidx with ⟨_, h⟩ | ⟨h, _⟩ <;> simp [h]⟩
        rw [heq, hA1_2, abs_of_nonneg hz]
      · rcases hpair_sym i2 p0.2 hi2b with ⟨p, hp, heq, hidx⟩
        refine ⟨p, hp, ?_, by rcases hidx with ⟨h, _⟩ | ⟨_, h⟩ <;> simp [h], by rcases hidx with ⟨_, h⟩ | ⟨h, _⟩ <;> simp [h]⟩
        rw [heq, hA2_2, abs_of_neg (not_le.mp hz)]; ring
    rcases hex1 with ⟨pa1, hpa1, hpa1_eq, hpa1_i1⟩
    rcases hex2 with ⟨pa2, hpa2, hpa2_eq, hpa2_i2, hpa2_p0⟩
    have hne12 : pa1 ≠ pa2 := by
      intro heq; rw [heq] at hpa1_i1
      rcases hpa1_i1 with h1 | h1 <;> rcases hpa2_i2 with h2 | h2
      · exact hi12 (by rw [← h1, h2])
      · rcases hpa2_p0 with h3 | h3 | h3 | h3 <;> [exact hi1a (by rw [← h1, h3]); exact hi2a (by rw [← h2, h3]); exact hi1b (by rw [← h1, h3]); exact hi2b (by rw [← h2, h3])]
      · rcases hpa2_p0 with h3 | h3 | h3 | h3 <;> [exact hi2a (by rw [← h2, h3]); exact hi1a (by rw [← h1, h3]); exact hi2b (by rw [← h2, h3]); exact hi1b (by rw [← h1, h3])]
      · exact hi12 (by rw [← h1, h2])
    have hsub : {pa1, pa2} ⊆ pairs5 := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    have hle10 : max (dot3 (P pa1.1) (P pa1.2)) 0 + max (dot3 (P pa2.1) (P pa2.2)) 0 < 1 / 10 := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p => max (dot3 (P p.1) (P p.2)) 0) hsub
        (fun _ _ _ => le_max_right _ _)
      rw [Finset.sum_pair hne12] at h1; linarith
    have h1 : (dot3 c (P i1) + α * |z1|) / r1 + (dot3 c (P i2) + α * |z2|) / r2 ≤ (1 / 10) / R := by
      have hm1 : (dot3 c (P i1) + α * |z1|) / r1 ≤ max (dot3 (P pa1.1) (P pa1.2)) 0 / R := by
        rw [← hpa1_eq]
        exact le_trans (div_le_div_of_nonneg_right (le_max_left _ _) (le_of_lt hr1_pos))
          (div_le_div_of_nonneg_left (le_max_right _ _) hR_pos hr1_ge)
      have hm2 : (dot3 c (P i2) + α * |z2|) / r2 ≤ max (dot3 (P pa2.1) (P pa2.2)) 0 / R := by
        rw [← hpa2_eq]
        exact le_trans (div_le_div_of_nonneg_right (le_max_left _ _) (le_of_lt hr2_pos))
          (div_le_div_of_nonneg_left (le_max_right _ _) hR_pos hr2_ge)
      have h3 : max (dot3 (P pa1.1) (P pa1.2)) 0 / R + max (dot3 (P pa2.1) (P pa2.2)) 0 / R ≤ (1 / 10) / R := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (le_of_lt hle10) (le_of_lt hR_pos)
      linarith
    have hsplit1 : (dot3 c (P i1) + α * |z1|) / r1 = dot3 c (P i1) / r1 + α * |z1 / r1| := by
      rw [abs_div, abs_of_pos hr1_pos]; ring
    have hsplit2 : (dot3 c (P i2) + α * |z2|) / r2 = dot3 c (P i2) / r2 + α * |z2 / r2| := by
      rw [abs_div, abs_of_pos hr2_pos]; ring
    have htrig_lb : -(2 * t * |Real.sin d|) ≤ dot3 c (P i1) / r1 + dot3 c (P i2) / r2 := by
      rw [hc_sum_trig]
      have hcos_abs : |Real.cos μ| ≤ 1 := Real.abs_cos_le_one μ
      have habs : |2 * t * Real.sin d * Real.cos μ| ≤ 2 * t * |Real.sin d| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos ht_pos]
        exact mul_le_of_le_one_right (by positivity) hcos_abs
      exact (abs_le.mp habs).1
    linarith
  -- From `hw_sum` and `hD_ub`: `t^2 ≤ sin^2 d + ((0.05/R + t * |sin d|) / α)^2`!
  have hD_master : t ^ 2 ≤ (Real.sin d) ^ 2 + ((5 / 100 / R + t * |Real.sin d|) / α) ^ 2 := by
    have hhalf : (|z1 / r1| + |z2 / r2|) / 2 ≤ (5 / 100 / R + t * |Real.sin d|) / α := by
      rw [le_div_iff₀ hα_pos]
      have hdiv2 : (1 / 10 : ℝ) / R = 2 * (5 / 100 / R) := by ring
      linarith [show (|z1 / r1| + |z2 / r2|) / 2 * α = α * (|z1 / r1| + |z2 / r2|) / 2 by ring]
    have hsq : ((|z1 / r1| + |z2 / r2|) / 2) ^ 2 ≤ ((5 / 100 / R + t * |Real.sin d|) / α) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hhalf 2
    linarith
  -- Now split into `d < 0` (Sec 4.4) vs `0 ≤ d` (Sec 4.5)!
  by_cases hd0 : d < 0
  · -- **Negative-spread case `d < 0`:**
    -- Adjacent gaps `θ0 - θ1` and `θ2 - θ0` satisfy `cos(θ0 - θ1) ≤ sin ε`, `cos(θ2 - θ0) ≤ sin ε`!
    set sEps := (85 / 1000 + Z ^ 2) / R ^ 2
    have hsEps_nn : 0 ≤ sEps := by positivity
    have hR2_le10 : R ^ 2 ≤ r1 * r0 := by rw [sq]; exact mul_le_mul hr1_ge hr0_ge (le_of_lt hR_pos) (le_of_lt hr1_pos)
    have hR2_le02 : R ^ 2 ≤ r0 * r2 := by rw [sq]; exact mul_le_mul hr0_ge hr2_ge (le_of_lt hR_pos) (le_of_lt hr0_pos)
    have hcos_gap1 : Real.cos (θ0 - θ1) ≤ sEps := by
      have hd10_lt := dot_lt_085 hk hS hD hE hi10
      have hz_prod : |z1 * z0| ≤ Z ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul hz1_le hz0_le (abs_nonneg _) hZ_nn
      have h1 : r1 * r0 * Real.cos (θ0 - θ1) ≤ 85 / 1000 + Z ^ 2 := by linarith [(abs_le.mp hz_prod).1]
      by_cases hc : 0 ≤ Real.cos (θ0 - θ1)
      · have h3 : R ^ 2 * Real.cos (θ0 - θ1) ≤ 85 / 1000 + Z ^ 2 :=
          le_trans (mul_le_mul_of_nonneg_right hR2_le10 hc) h1
        exact (le_div_iff₀ (by positivity)).mpr (by linarith)
      · exact le_trans (le_of_lt (not_le.mp hc)) hsEps_nn
    have hcos_gap2 : Real.cos (θ2 - θ0) ≤ sEps := by
      have hd02_lt := dot_lt_085 hk hS hD hE hi02
      have hz_prod : |z0 * z2| ≤ Z ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul hz0_le hz2_le (abs_nonneg _) hZ_nn
      have h1 : r0 * r2 * Real.cos (θ2 - θ0) ≤ 85 / 1000 + Z ^ 2 := by linarith [(abs_le.mp hz_prod).1]
      by_cases hc : 0 ≤ Real.cos (θ2 - θ0)
      · have h3 : R ^ 2 * Real.cos (θ2 - θ0) ≤ 85 / 1000 + Z ^ 2 :=
          le_trans (mul_le_mul_of_nonneg_right hR2_le02 hc) h1
        exact (le_div_iff₀ (by positivity)).mpr (by linarith)
      · exact le_trans (le_of_lt (not_le.mp hc)) hsEps_nn
    -- Since `θ0 - θ1 ∈ [0, π]` (as `d < 0` implies `θ2 - θ1 < π`) and `cos(θ0 - θ1) ≤ sEps`, `θ0 - θ1 ≥ π/2 - arcsin sEps`!
    have hgap1_le_pi : θ0 - θ1 ≤ Real.pi := by unfold d at hd0; linarith
    have hgap2_le_pi : θ2 - θ0 ≤ Real.pi := by unfold d at hd0; linarith
    have hgap_lb : ∀ g : ℝ, 0 ≤ g → g ≤ Real.pi → Real.cos g ≤ sEps → Real.pi / 2 - Real.arcsin sEps ≤ g := by
      intro g hg0 hgpi hcg
      have h1 : Real.sin (Real.pi / 2 - g) ≤ Real.sin (Real.arcsin sEps) := by
        rw [Real.sin_pi_div_two_sub, Real.sin_arcsin (by linarith [hsEps_nn]) (le_of_lt hsinEps_lt1)]; exact hcg
      have h2 : Real.pi / 2 - g ≤ Real.arcsin sEps := by
        by_contra hlt; push Not at hlt
        have hsin_lt := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.arcsin_nonneg.mpr hsEps_nn])
          (by linarith) hlt
        linarith
      linarith
    have hgap1_ge := hgap_lb (θ0 - θ1) (by linarith) hgap1_le_pi hcos_gap1
    have hgap2_ge := hgap_lb (θ2 - θ0) (by linarith) hgap2_le_pi hcos_gap2
    -- Relative angle `φ = θ0 - μ`: `|φ| ≤ arcsin sEps` (since `θ0 - θ1 = π/2 + d + φ ≥ π/2 - ε` and `d < 0`!)
    set φ := θ0 - μ
    have hφ_abs : |φ| ≤ Real.arcsin sEps := by
      rw [abs_le]; constructor <;> (unfold φ μ d at *; linarith)
    have hcosφ_ge : cEps ≤ Real.cos φ := by
      have h1 : Real.cos (Real.arcsin sEps) ≤ Real.cos φ := by
        rw [← Real.cos_abs φ]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg φ)
          (le_trans (Real.arcsin_le_pi_div_two sEps) (by linarith [Real.pi_pos])) hφ_abs
      rw [Real.cos_arcsin] at h1
      have hsEps_sq : sEps ^ 2 ≤ 1 := by
        rw [← one_pow 2]; exact sq_le_sq' (by linarith [hsEps_nn]) (le_of_lt hsinEps_lt1)
      have h2 : cEps ≤ Real.sqrt (1 - sEps ^ 2) := (Real.le_sqrt (le_of_lt hcEps_pos) (by linarith)).mpr hcEps
      linarith
    -- Compute `cos(θ0 - θ1) + cos(θ2 - θ0) = 2 * (-sin d) * cos φ`!
    have hcos_sum : Real.cos (θ0 - θ1) + Real.cos (θ2 - θ0) = 2 * (-Real.sin d) * Real.cos φ := by
      have h1 : θ0 - θ1 = (Real.pi / 2 + d) + φ := by unfold φ μ d; ring
      have h2 : θ2 - θ0 = (Real.pi / 2 + d) - φ := by unfold φ μ d; ring
      have hc : Real.cos (Real.pi / 2 + d) = -Real.sin d := by
        rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
      calc Real.cos (θ0 - θ1) + Real.cos (θ2 - θ0)
          = Real.cos ((Real.pi / 2 + d) + φ) + Real.cos ((Real.pi / 2 + d) - φ) := by rw [h1, h2]
        _ = 2 * Real.cos (Real.pi / 2 + d) * Real.cos φ := by rw [Real.cos_add (Real.pi / 2 + d), Real.cos_sub (Real.pi / 2 + d)]; ring
        _ = 2 * (-Real.sin d) * Real.cos φ := by rw [hc]
    have hsin_d_neg : Real.sin d < 0 := by
      have hd_gt' : -(Real.pi / 2) < d := by
        have hε_lt : Real.arcsin sEps < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hsinEps_lt1
        unfold d; linarith
      exact Real.sin_neg_of_neg_of_neg_pi_lt hd0 (by linarith [Real.pi_pos])
    -- Upper bound `cos(θ0 - θ1) + cos(θ2 - θ0)` using `sum_pos_dots_lt_010` on `{p(i1, i0), p(i0, i2)}`!
    rcases hpair_sym i1 i0 hi10 with ⟨p10, hp10, hp10_eq, hp10_idx⟩
    rcases hpair_sym i0 i2 hi02 with ⟨p02, hp02, hp02_eq, hp02_idx⟩
    have hp10_ne : p10 ≠ p02 := by
      intro heq; rw [heq] at hp10_idx
      rcases hp10_idx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hp02_idx with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact hi10 (h1.symm.trans h3)
      · exact hi12 (h1.symm.trans h3)
      · exact hi12 (h2.symm.trans h4)
      · exact hi02 (h1.symm.trans h3)
    have hpos_pair : max (dot3 (P i1) (P i0)) 0 + max (dot3 (P i0) (P i2)) 0 < 1 / 10 := by
      have hsub : {p10, p02} ⊆ pairs5 := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p => max (dot3 (P p.1) (P p.2)) 0) hsub
        (fun _ _ _ => le_max_right _ _)
      rw [Finset.sum_pair hp10_ne, hp10_eq, hp02_eq] at h1; linarith
    have hcos_ub : Real.cos (θ0 - θ1) + Real.cos (θ2 - θ0) ≤
        (1 / 10) / R ^ 2 + (Z / R) * ((1 / 10 / R + 2 * t * (-Real.sin d)) / α) := by
      have hc1 : Real.cos (θ0 - θ1) ≤ max (dot3 (P i1) (P i0)) 0 / R ^ 2 + (Z / R) * |z1 / r1| := by
        have h1 : Real.cos (θ0 - θ1) = dot3 (P i1) (P i0) / (r1 * r0) - (z1 / r1) * (z0 / r0) := by
          rw [hd10]; field_simp [ne_of_gt hr1_pos, ne_of_gt hr0_pos]; ring
        have h2 : dot3 (P i1) (P i0) / (r1 * r0) ≤ max (dot3 (P i1) (P i0)) 0 / R ^ 2 :=
          le_trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
            (div_le_div_of_nonneg_left (le_max_right _ _) (by positivity) hR2_le10)
        have h3 : -((z1 / r1) * (z0 / r0)) ≤ |z1 / r1| * (Z / R) := by
          have hab : |z0 / r0| ≤ Z / R := by
            rw [abs_div, abs_of_pos hr0_pos]
            exact le_trans (div_le_div_of_nonneg_right hz0_le (le_of_lt hr0_pos))
              (div_le_div_of_nonneg_left hZ_nn hR_pos hr0_ge)
          have hneg : -((z1 / r1) * (z0 / r0)) ≤ |(z1 / r1) * (z0 / r0)| := neg_le_abs _
          rw [abs_mul] at hneg
          exact le_trans hneg (mul_le_mul_of_nonneg_left hab (abs_nonneg _))
        linarith
      have hc2 : Real.cos (θ2 - θ0) ≤ max (dot3 (P i0) (P i2)) 0 / R ^ 2 + (Z / R) * |z2 / r2| := by
        have h1 : Real.cos (θ2 - θ0) = dot3 (P i0) (P i2) / (r0 * r2) - (z0 / r0) * (z2 / r2) := by
          rw [hd02]; field_simp [ne_of_gt hr0_pos, ne_of_gt hr2_pos]; ring
        have h2 : dot3 (P i0) (P i2) / (r0 * r2) ≤ max (dot3 (P i0) (P i2)) 0 / R ^ 2 :=
          le_trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
            (div_le_div_of_nonneg_left (le_max_right _ _) (by positivity) hR2_le02)
        have h3 : -((z0 / r0) * (z2 / r2)) ≤ (Z / R) * |z2 / r2| := by
          have hab : |z0 / r0| ≤ Z / R := by
            rw [abs_div, abs_of_pos hr0_pos]
            exact le_trans (div_le_div_of_nonneg_right hz0_le (le_of_lt hr0_pos))
              (div_le_div_of_nonneg_left hZ_nn hR_pos hr0_ge)
          have hneg : -((z0 / r0) * (z2 / r2)) ≤ |(z0 / r0) * (z2 / r2)| := neg_le_abs _
          rw [abs_mul] at hneg
          exact le_trans hneg (mul_le_mul_of_nonneg_right hab (abs_nonneg _))
        linarith
      have hw_le : |z1 / r1| + |z2 / r2| ≤ (1 / 10 / R + 2 * t * (-Real.sin d)) / α := by
        rw [abs_of_neg hsin_d_neg] at hw_sum
        exact (le_div_iff₀ hα_pos).mpr (by linarith)
      have hpos_div : max (dot3 (P i1) (P i0)) 0 / R ^ 2 + max (dot3 (P i0) (P i2)) 0 / R ^ 2 ≤ (1 / 10) / R ^ 2 := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (le_of_lt hpos_pair) (by positivity)
      have hZ_nn_div : 0 ≤ Z / R := div_nonneg hZ_nn (le_of_lt hR_pos)
      have hmul_w := mul_le_mul_of_nonneg_left hw_le hZ_nn_div
      linarith
    -- Solve for `|sin d| = -sin d ≤ sNeg`!
    set sNeg := ((5 / 100) / R ^ 2 * (1 + Z / α0)) / (cEps - Z * T / (R * α0))
    have hT_nn : 0 ≤ T := by linarith
    have hsin_le_sNeg : -Real.sin d ≤ sNeg := by
      have h1 : 2 * (-Real.sin d) * cEps ≤ (1 / 10) / R ^ 2 + (Z / R) * ((1 / 10 / R + 2 * t * (-Real.sin d)) / α) := by
        have h2 : 2 * (-Real.sin d) * cEps ≤ 2 * (-Real.sin d) * Real.cos φ :=
          mul_le_mul_of_nonneg_left hcosφ_ge (by linarith)
        linarith [hcos_sum, hcos_ub]
      have h2 : (1 / 10 / R + 2 * t * (-Real.sin d)) / α ≤ (1 / 10 / R + 2 * T * (-Real.sin d)) / α0 := by
        have hnum : 1 / 10 / R + 2 * t * (-Real.sin d) ≤ 1 / 10 / R + 2 * T * (-Real.sin d) := by
          have : 2 * t * (-Real.sin d) ≤ 2 * T * (-Real.sin d) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          linarith
        have hnum_nn : 0 ≤ 1 / 10 / R + 2 * T * (-Real.sin d) :=
          add_nonneg (by positivity) (mul_nonneg (mul_nonneg (by norm_num) hT_nn) (by linarith))
        exact le_trans (div_le_div_of_nonneg_right hnum (le_of_lt hα_pos))
          (div_le_div_of_nonneg_left hnum_nn hα0_pos hα_ge)
      have h3 : 2 * (-Real.sin d) * cEps ≤ (1 / 10) / R ^ 2 + (Z / R) * ((1 / 10 / R + 2 * T * (-Real.sin d)) / α0) :=
        le_trans h1 (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 (div_nonneg hZ_nn (le_of_lt hR_pos))))
      have hrearr : (-Real.sin d) * (cEps - Z * T / (R * α0)) ≤ (5 / 100) / R ^ 2 * (1 + Z / α0) := by
        have heq1 : (1 / 10) / R ^ 2 + (Z / R) * ((1 / 10 / R + 2 * T * (-Real.sin d)) / α0) =
            2 * ((5 / 100) / R ^ 2 * (1 + Z / α0)) + 2 * (-Real.sin d) * (Z * T / (R * α0)) := by
          field_simp [ne_of_gt hR_pos, ne_of_gt hα0_pos]; ring
        linarith
      exact (le_div_iff₀ hdenom_pos).mpr hrearr
    have hD_lt : t ^ 2 < t_next ^ 2 := by
      have h1 : (Real.sin d) ^ 2 ≤ sNeg ^ 2 := by
        rw [← neg_sq (Real.sin d)]; exact pow_le_pow_left₀ (by linarith) hsin_le_sNeg 2
      have h2 : (5 / 100 / R + t * |Real.sin d|) / α ≤ (5 / 100 / R + T * sNeg) / α0 := by
        rw [abs_of_neg hsin_d_neg]
        have hnum : 5 / 100 / R + t * (-Real.sin d) ≤ 5 / 100 / R + T * sNeg := by
          have : t * (-Real.sin d) ≤ T * sNeg := mul_le_mul hT hsin_le_sNeg (by linarith) hT_nn
          linarith
        have hnum_nn : 0 ≤ 5 / 100 / R + T * sNeg :=
          add_nonneg (by positivity) (mul_nonneg hT_nn (by linarith))
        exact le_trans (div_le_div_of_nonneg_right hnum (le_of_lt hα_pos))
          (div_le_div_of_nonneg_left hnum_nn hα0_pos hα_ge)
      have h3 : ((5 / 100 / R + t * |Real.sin d|) / α) ^ 2 ≤ ((5 / 100 / R + T * sNeg) / α0) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2 2
      linarith [hD_master, hNeg]
    have hge2 : t_next ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (le_of_lt htn_pos) hge 2
    linarith
  · -- **Positive-spread case `0 ≤ d`:**
    push Not at hd0
    have hd_le_P : d ≤ Real.arcsin sP := by unfold d; linarith
    have hμ_abs : |μ| ≤ Real.arcsin sP := by
      rw [abs_le]; constructor <;> (unfold μ; unfold d at hd0; linarith)
    have hsin_d_nn : 0 ≤ Real.sin d :=
      Real.sin_nonneg_of_nonneg_of_le_pi hd0 (le_trans hd_le_P (le_trans (Real.arcsin_le_pi_div_two sP) (by linarith [Real.pi_pos])))
    have hts1 : t * Real.sin d ≤ (5 / 100) / R := by
      have htr_nn : 0 ≤ (5 / 100) / (t * R) := by positivity
      have htr_lt : (5 / 100) / (t * R) < 1 :=
        lt_of_le_of_lt (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_right hge (le_of_lt hR_pos))) hP_lt1
      have hcos1_ge : -((5 / 100) / (t * R)) ≤ Real.cos θ1 := by
        have h1 : Real.cos θ1 = -(dot3 c (P i1) / (t * r1)) := by
          rw [hc1_eq, ← h1c]; field_simp [ne_of_gt ht_pos, ne_of_gt hr1_pos]
        rw [h1]
        have h2 : dot3 c (P i1) / (t * r1) ≤ (5 / 100) / (t * R) :=
          le_trans (div_le_div_of_nonneg_right (le_of_lt hc1_lt) (by positivity))
            (div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (mul_le_mul_of_nonneg_left hr1_ge (le_of_lt ht_pos)))
        linarith
      have hcos2_ge : -((5 / 100) / (t * R)) ≤ Real.cos θ2 := by
        have h1 : Real.cos θ2 = -(dot3 c (P i2) / (t * r2)) := by
          rw [hc2_eq, ← h2c]; field_simp [ne_of_gt ht_pos, ne_of_gt hr2_pos]
        rw [h1]
        have h2 : dot3 c (P i2) / (t * r2) ≤ (5 / 100) / (t * R) :=
          le_trans (div_le_div_of_nonneg_right (le_of_lt hc2_lt) (by positivity))
            (div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (mul_le_mul_of_nonneg_left hr2_ge (le_of_lt ht_pos)))
        linarith
      have hbd_ang : ∀ θ : ℝ, -(Real.pi / 2 + Real.arcsin sP) ≤ θ → θ ≤ Real.pi / 2 + Real.arcsin sP →
          -((5 / 100) / (t * R)) ≤ Real.cos θ → |θ| ≤ Real.pi / 2 + Real.arcsin ((5 / 100) / (t * R)) := by
        intro θ hlo hhi hco
        have hpi : |θ| ≤ Real.pi := by
          rw [abs_le]; constructor <;> linarith [Real.arcsin_le_pi_div_two sP]
        have hcos_abs : Real.cos (Real.pi / 2 + Real.arcsin ((5 / 100) / (t * R))) ≤ Real.cos |θ| := by
          have hc : Real.cos (Real.pi / 2 + Real.arcsin ((5 / 100) / (t * R))) = -Real.sin (Real.arcsin ((5 / 100) / (t * R))) := by
            rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
          rw [hc, Real.sin_arcsin (by linarith [htr_nn]) (le_of_lt htr_lt), Real.cos_abs]; exact hco
        by_contra hgt; push Not at hgt
        have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi
          (by linarith [Real.pi_pos, Real.arcsin_nonneg.mpr htr_nn]) hpi hgt
        linarith
      have h1_abs := hbd_ang θ1 hθ1_lo (le_trans hθ10 (le_trans hθ02 hθ2_hi)) hcos1_ge
      have h2_abs := hbd_ang θ2 (le_trans hθ1_lo (le_trans hθ10 hθ02)) hθ2_hi hcos2_ge
      have hd_le' : d ≤ Real.arcsin ((5 / 100) / (t * R)) := by
        unfold d; linarith [(abs_le.mp h1_abs).1, (abs_le.mp h2_abs).2]
      have hsin_le' : Real.sin d ≤ (5 / 100) / (t * R) := by
        have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (Real.arcsin_le_pi_div_two _) hd_le'
        rwa [Real.sin_arcsin (by linarith [htr_nn]) (le_of_lt htr_lt)] at h1
      have hmul := mul_le_mul_of_nonneg_left hsin_le' (le_of_lt ht_pos)
      have heq : t * ((5 / 100) / (t * R)) = (5 / 100) / R := by field_simp [ne_of_gt ht_pos]
      linarith
    -- Refined bound (4.8): `t * sin d ≤ (0.0152 + 0.025 * (1/R - 1)) / √(1 - sP^2)`!
    have hts2 : t * Real.sin d ≤
        (152 / 10000 + (25 / 1000) * (1 / R - 1)) / Real.sqrt (1 - sP ^ 2) := by
      have hcosμ_ge : Real.sqrt (1 - sP ^ 2) ≤ Real.cos μ := by
        rw [← Real.cos_arcsin sP, ← Real.cos_abs μ]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg μ)
          (le_trans (Real.arcsin_le_pi_div_two sP) (by linarith [Real.pi_pos])) hμ_abs
      -- 4-edge average on `{ (p0.1, i1), (p0.2, i1), (p0.1, i2), (p0.2, i2) }` gives `(c·P1 + c·P2)/2 < 0.0152`!
      rcases hpair_sym p0.1 i1 hi1a.symm with ⟨e1, he1, he1_eq, he1_i⟩
      rcases hpair_sym p0.2 i1 hi1b.symm with ⟨e2, he2, he2_eq, he2_i⟩
      rcases hpair_sym p0.1 i2 hi2a.symm with ⟨e3, he3, he3_eq, he3_i⟩
      rcases hpair_sym p0.2 i2 hi2b.symm with ⟨e4, he4, he4_eq, he4_i⟩
      have h4ne : e1 ≠ e2 ∧ e1 ≠ e3 ∧ e1 ≠ e4 ∧ e2 ≠ e3 ∧ e2 ≠ e4 ∧ e3 ≠ e4 := by
        -- Distinct pairs because their unordered vertex sets are distinct!
        have hpair_eq_iff : ∀ (a b c d : Fin 5) (p q : Fin 5 × Fin 5),
            ((p.1 = a ∧ p.2 = b) ∨ (p.1 = b ∧ p.2 = a)) →
            ((q.1 = c ∧ q.2 = d) ∨ (q.1 = d ∧ q.2 = c)) →
            p = q → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
          intro a b c d p q hp hq hpq; subst hpq
          rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
        · rcases hpair_eq_iff _ _ _ _ _ _ he1_i he2_i h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hp0_ne h1
          · exact hi1a h1.symm
        · rcases hpair_eq_iff _ _ _ _ _ _ he1_i he3_i h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hi12 h2
          · exact hi2a h1.symm
        · rcases hpair_eq_iff _ _ _ _ _ _ he1_i he4_i h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hp0_ne h1
          · exact hi2a h1.symm
        · rcases hpair_eq_iff _ _ _ _ _ _ he2_i he3_i h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hp0_ne h1.symm
          · exact hi2b h1.symm
        · rcases hpair_eq_iff _ _ _ _ _ _ he2_i he4_i h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hi12 h2
          · exact hi2b h1.symm
        · rcases hpair_eq_iff _ _ _ _ _ _ he3_i he4_i h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hp0_ne h1
          · exact hi2a h1.symm
      set S4 : Finset (Fin 5 × Fin 5) := {e1, e2, e3, e4}
      have hS4_sub : S4 ⊆ pairs5 := by
        intro x hx; simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hS4_card : S4.card = 4 := by
        unfold S4
        rw [Finset.card_insert_of_notMem (by simp [h4ne.1, h4ne.2.1, h4ne.2.2.1]),
            Finset.card_insert_of_notMem (by simp [h4ne.2.2.2.1, h4ne.2.2.2.2.1]),
            Finset.card_insert_of_notMem (by simp [h4ne.2.2.2.2.2]), Finset.card_singleton]
      have havg4 := avg4_dot_lt_00152 hk hS hD hE hS4_sub hS4_card
      have hsum4 : ∑ p ∈ S4, dot3 (P p.1) (P p.2) = 2 * (dot3 c (P i1) + dot3 c (P i2)) := by
        unfold S4
        rw [Finset.sum_insert (by simp [h4ne.1, h4ne.2.1, h4ne.2.2.1]),
            Finset.sum_insert (by simp [h4ne.2.2.2.1, h4ne.2.2.2.2.1]),
            Finset.sum_insert (by simp [h4ne.2.2.2.2.2]), Finset.sum_singleton,
            he1_eq, he2_eq, he3_eq, he4_eq, dot3_comm (P p0.1) (P i1), dot3_comm (P p0.2) (P i1),
            dot3_comm (P p0.1) (P i2), dot3_comm (P p0.2) (P i2)]
        linarith [hA1_1, hA2_1, hA1_2, hA2_2]
      have hc_avg : (dot3 c (P i1) + dot3 c (P i2)) / 2 < 152 / 10000 := by linarith
      have hr1_le1 : r1 ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg z1])
      have hr2_le1 : r2 ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg z2])
      have h1R_ge1 : 1 ≤ 1 / R := (one_le_div hR_pos).mpr (le_trans hr1_ge hr1_le1)
      -- Bound `(c·P1/r1 + c·P2/r2) / 2 ≤ 0.0152 + 0.025 * (1/R - 1)` by case-splitting on signs of `c·P1, c·P2`!
      have hweighted : (dot3 c (P i1) / r1 + dot3 c (P i2) / r2) / 2 ≤ 152 / 10000 + (25 / 1000) * (1 / R - 1) := by
        have hstep : ∀ u r : ℝ, u < 5 / 100 → R ≤ r → r ≤ 1 → u / r - u ≤ (5 / 100) * (1 / R - 1) := by
          intro u r hu hrR hr1
          have hr_pos' : 0 < r := lt_of_lt_of_le hR_pos hrR
          have h1r_ge : 0 ≤ 1 / r - 1 := by rw [sub_nonneg, one_le_div hr_pos']; exact hr1
          have h1r_le : 1 / r - 1 ≤ 1 / R - 1 := by
            have := one_div_le_one_div_of_le hR_pos hrR; linarith
          have heq : u / r - u = u * (1 / r - 1) := by ring
          rw [heq]
          by_cases hu0 : 0 ≤ u
          · exact le_trans (mul_le_mul_of_nonneg_right (le_of_lt hu) h1r_ge) (mul_le_mul_of_nonneg_left h1r_le (by norm_num))
          · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp hu0)) h1r_ge)
              (mul_nonneg (by norm_num) (by linarith))
        have h1 := hstep (dot3 c (P i1)) r1 hc1_lt hr1_ge hr1_le1
        have h2 := hstep (dot3 c (P i2)) r2 hc2_lt hr2_ge hr2_le1
        by_cases h1p : 0 ≤ dot3 c (P i1)
        · by_cases h2p : 0 ≤ dot3 c (P i2)
          · have hd1 : dot3 c (P i1) / r1 ≤ dot3 c (P i1) / R := div_le_div_of_nonneg_left h1p hR_pos hr1_ge
            have hd2 : dot3 c (P i2) / r2 ≤ dot3 c (P i2) / R := div_le_div_of_nonneg_left h2p hR_pos hr2_ge
            have h3 : (dot3 c (P i1) / R + dot3 c (P i2) / R) / 2 = ((dot3 c (P i1) + dot3 c (P i2)) / 2) * (1 / R) := by ring
            have h4 : ((dot3 c (P i1) + dot3 c (P i2)) / 2) * (1 / R) ≤ (152 / 10000) * (1 / R) :=
              mul_le_mul_of_nonneg_right (le_of_lt hc_avg) (by positivity)
            linarith
          · have hd2 : dot3 c (P i2) / r2 ≤ dot3 c (P i2) := by
              have hle : dot3 c (P i2) ≤ dot3 c (P i2) * r2 := by
                have hneg : dot3 c (P i2) < 0 := not_le.mp h2p
                have : 0 ≤ (-dot3 c (P i2)) * (1 - r2) := mul_nonneg (by linarith) (by linarith)
                linarith
              exact (div_le_iff₀ hr2_pos).mpr hle
            linarith
        · have hd1 : dot3 c (P i1) / r1 ≤ dot3 c (P i1) := by
            have hle : dot3 c (P i1) ≤ dot3 c (P i1) * r1 := by
              have hneg : dot3 c (P i1) < 0 := not_le.mp h1p
              have : 0 ≤ (-dot3 c (P i1)) * (1 - r1) := mul_nonneg (by linarith) (by linarith)
              linarith
            exact (div_le_iff₀ hr1_pos).mpr hle
          linarith
      have hsP2_lt1 : sP ^ 2 < 1 := by
        rw [← one_pow 2]; exact sq_lt_sq' (by linarith [hsP0]) hP_lt1
      have hsqrt_pos : 0 < Real.sqrt (1 - sP ^ 2) := Real.sqrt_pos.mpr (by linarith)
      rw [le_div_iff₀ hsqrt_pos]
      have hmul : t * Real.sin d * Real.sqrt (1 - sP ^ 2) ≤ t * Real.sin d * Real.cos μ :=
        mul_le_mul_of_nonneg_left hcosμ_ge (by positivity)
      linarith [hc_sum_trig]
    set tsPos := min ((5 / 100) / R) ((152 / 10000 + (25 / 1000) * (1 / R - 1)) / Real.sqrt (1 - sP ^ 2))
    have hts_le : t * Real.sin d ≤ tsPos := le_min hts1 hts2
    have hsin_le : Real.sin d ≤ tsPos / t_next := by
      have h1 : Real.sin d ≤ tsPos / t := (le_div_iff₀ ht_pos).mpr (by linarith)
      exact le_trans h1 (div_le_div_of_nonneg_left (by linarith [mul_nonneg (le_of_lt ht_pos) hsin_d_nn]) htn_pos hge)
    have hD_lt : t ^ 2 < t_next ^ 2 := by
      have h1 : (Real.sin d) ^ 2 ≤ (tsPos / t_next) ^ 2 := pow_le_pow_left₀ hsin_d_nn hsin_le 2
      have h2 : (5 / 100 / R + t * |Real.sin d|) / α ≤ (5 / 100 / R + tsPos) / α0 := by
        rw [abs_of_nonneg hsin_d_nn]
        exact le_trans (div_le_div_of_nonneg_right (by linarith) (le_of_lt hα_pos))
          (div_le_div_of_nonneg_left (by linarith [mul_nonneg (le_of_lt ht_pos) hsin_d_nn, show (0 : ℝ) < 5 / 100 / R by positivity]) hα0_pos hα_ge)
      have h3 : ((5 / 100 / R + t * |Real.sin d|) / α) ^ 2 ≤ ((5 / 100 / R + tsPos) / α0) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2 2
      linarith [hD_master, hPos]
    have hge2 : t_next ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (le_of_lt htn_pos) hge 2
    linarith

/-- **Section 4 Headline Theorem (`t ≤ 0.16`):**
    For ALL `k ≥ 20` and any competitor `P` with `FkSphere k P < 541 / 100`, the minimum-midpoint
    pair satisfies `0 < t < 16 / 100` (via the exact 3-row finite bootstrap `0.43 -> 0.34 -> 0.26 -> 0.16`)! -/
theorem min_pair_t_lt_016 {k : ℝ} (hk : 20 ≤ k) {P : Fin 5 → Vec3}
    (hS : ∀ i, OnSphere (P i)) (hD : Pairwise (fun i j => P i ≠ P j))
    (hE : FkSphere k P < 541 / 100) {p0 : Fin 5 × Fin 5} (hp0 : p0 ∈ pairs5)
    (hmin : ∀ p ∈ pairs5, dot3 (P p0.1) (P p0.2) ≤ dot3 (P p.1) (P p.2)) :
    let t := norm3 (smul3 (1 / 2) (add3 (P p0.1) (P p0.2)))
    0 < t ∧ t < 16 / 100 := by
  have ⟨ht_pos, ht_43⟩ := min_pair_crude_bound hk hS hD hE hp0 hmin
  -- Row 1: `0.43 -> 0.34` (uses simple bound `(4.7)` in `min`)
  have ht_34 : norm3 (smul3 (1 / 2) (add3 (P p0.1) (P p0.2))) < 34 / 100 := by
    refine bootstrap_step hk hS hD hE hp0 hmin (le_of_lt ht_43) (T := 43 / 100) (α0 := 902 / 1000)
      (Z := 572 / 1000) (R := 820 / 1000) (cEps := 780 / 1000) (t_next := 34 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    have hmin_le : min ((5 / 100 : ℝ) / (820 / 1000))
        ((152 / 10000 + 25 / 1000 * (1 / (820 / 1000) - 1)) / Real.sqrt (1 - (5 / 100 / (34 / 100 * (820 / 1000))) ^ 2))
        ≤ (5 / 100 : ℝ) / (820 / 1000) := min_le_left _ _
    have hmin_nn : 0 ≤ min ((5 / 100 : ℝ) / (820 / 1000))
        ((152 / 10000 + 25 / 1000 * (1 / (820 / 1000) - 1)) / Real.sqrt (1 - (5 / 100 / (34 / 100 * (820 / 1000))) ^ 2)) :=
      le_min (by norm_num) (div_nonneg (by norm_num) (Real.sqrt_nonneg _))
    nlinarith
  -- Row 2: `0.34 -> 0.26` (uses simple bound `(4.7)` in `min`)
  have ht_26 : norm3 (smul3 (1 / 2) (add3 (P p0.1) (P p0.2))) < 26 / 100 := by
    refine bootstrap_step hk hS hD hE hp0 hmin (le_of_lt ht_34) (T := 34 / 100) (α0 := 940 / 1000)
      (Z := 453 / 1000) (R := 891 / 1000) (cEps := 930 / 1000) (t_next := 26 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    have hmin_le : min ((5 / 100 : ℝ) / (891 / 1000))
        ((152 / 10000 + 25 / 1000 * (1 / (891 / 1000) - 1)) / Real.sqrt (1 - (5 / 100 / (26 / 100 * (891 / 1000))) ^ 2))
        ≤ (5 / 100 : ℝ) / (891 / 1000) := min_le_left _ _
    have hmin_nn : 0 ≤ min ((5 / 100 : ℝ) / (891 / 1000))
        ((152 / 10000 + 25 / 1000 * (1 / (891 / 1000) - 1)) / Real.sqrt (1 - (5 / 100 / (26 / 100 * (891 / 1000))) ^ 2)) :=
      le_min (by norm_num) (div_nonneg (by norm_num) (Real.sqrt_nonneg _))
    nlinarith
  -- Row 3: `0.26 -> 0.16` (uses refined bound `(4.8)` in `min`!)
  have ht_16 : norm3 (smul3 (1 / 2) (add3 (P p0.1) (P p0.2))) < 16 / 100 := by
    refine bootstrap_step hk hS hD hE hp0 hmin (le_of_lt ht_26) (T := 26 / 100) (α0 := 965 / 1000)
      (Z := 358 / 1000) (R := 933 / 1000) (cEps := 960 / 1000) (t_next := 16 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    have hsqrt_ge : (942 / 1000 : ℝ) ≤ Real.sqrt (1 - (5 / 100 / (16 / 100 * (933 / 1000))) ^ 2) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have hdiv_le : (152 / 10000 + 25 / 1000 * (1 / (933 / 1000 : ℝ) - 1)) /
        Real.sqrt (1 - (5 / 100 / (16 / 100 * (933 / 1000))) ^ 2) ≤ 182 / 10000 := by
      rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hsqrt_ge)]
      nlinarith
    have hmin_le : min ((5 / 100 : ℝ) / (933 / 1000))
        ((152 / 10000 + 25 / 1000 * (1 / (933 / 1000) - 1)) / Real.sqrt (1 - (5 / 100 / (16 / 100 * (933 / 1000))) ^ 2)) ≤ 182 / 10000 :=
      le_trans (min_le_right _ _) hdiv_le
    have hmin_nn : 0 ≤ min ((5 / 100 : ℝ) / (933 / 1000))
        ((152 / 10000 + 25 / 1000 * (1 / (933 / 1000) - 1)) / Real.sqrt (1 - (5 / 100 / (16 / 100 * (933 / 1000))) ^ 2)) :=
      le_min (by norm_num) (div_nonneg (by norm_num) (Real.sqrt_nonneg _))
    nlinarith
  exact ⟨ht_pos, ht_16⟩

/-! ## Section 5: Weighted-Entropy Valley Exclusion (`sin d < 0.20`) -/

-- Kernel-verified log certificates for the entropy vertex `(0.158, 0.333, 0.509)`!
#kernel_rfl k_exp1844_hi : chkExpLe 2076159428217800 7119000000000000 = true
#kernel_rfl k_exp1098_hi : chkExpLe 1236238097713202 3377000000000000 = true
#kernel_rfl k_exp0674_hi : chkExpLe 758856537211929 2210000000000000 = true

lemma entropy_vertex_gt :
    Real.log (541 / 200) < -((158 / 1000 : ℝ) * Real.log (158 / 1000) +
      (333 / 1000 : ℝ) * Real.log (333 / 1000) + (509 / 1000 : ℝ) * Real.log (509 / 1000)) := by
  have hl1 : Real.log (158 / 1000) < -(1844 / 1000 : ℝ) := by
    have h := chkExpLe_sound k_exp1844_hi
    have hx : (1844 / 1000 : ℝ) < fToReal 2076159428217800 := by unfold fToReal; norm_num
    have hy : fToReal 7119000000000000 < 1000 / 158 := by unfold fToReal; norm_num
    have hexp : Real.exp (1844 / 1000) < 1000 / 158 := lt_trans (lt_of_lt_of_le (Real.exp_lt_exp.mpr hx) h) hy
    rw [Real.log_lt_iff_lt_exp (by norm_num), Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    linarith [show ((158 / 1000 : ℝ)⁻¹) = 1000 / 158 by norm_num]
  have hl2 : Real.log (333 / 1000) < -(1098 / 1000 : ℝ) := by
    have h := chkExpLe_sound k_exp1098_hi
    have hx : (1098 / 1000 : ℝ) < fToReal 1236238097713202 := by unfold fToReal; norm_num
    have hy : fToReal 3377000000000000 < 1000 / 333 := by unfold fToReal; norm_num
    have hexp : Real.exp (1098 / 1000) < 1000 / 333 := lt_trans (lt_of_lt_of_le (Real.exp_lt_exp.mpr hx) h) hy
    rw [Real.log_lt_iff_lt_exp (by norm_num), Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    linarith [show ((333 / 1000 : ℝ)⁻¹) = 1000 / 333 by norm_num]
  have hl3 : Real.log (509 / 1000) < -(674 / 1000 : ℝ) := by
    have h := chkExpLe_sound k_exp0674_hi
    have hx : (674 / 1000 : ℝ) < fToReal 758856537211929 := by unfold fToReal; norm_num
    have hy : fToReal 2210000000000000 < 1000 / 509 := by unfold fToReal; norm_num
    have hexp : Real.exp (674 / 1000) < 1000 / 509 := lt_trans (lt_of_lt_of_le (Real.exp_lt_exp.mpr hx) h) hy
    rw [Real.log_lt_iff_lt_exp (by norm_num), Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    linarith [show ((509 / 1000 : ℝ)⁻¹) = 1000 / 509 by norm_num]
  have h541 : Real.log (541 / 200) < 1 := by linarith [log_2705_div20_lt]
  linarith

/-- **2-Move Entropy Vertex Minimum:** For ALL `x, y, z ∈ [158/1000, 509/1000]` with `x + y + z = 1`,
    `-(x log x + y log y + z log z) > log(541 / 200)`! -/
theorem entropy_box_gt {x y z : ℝ}
    (hx1 : 158 / 1000 ≤ x) (hx2 : x ≤ 509 / 1000)
    (hy1 : 158 / 1000 ≤ y) (hy2 : y ≤ 509 / 1000)
    (hz1 : 158 / 1000 ≤ z) (hz2 : z ≤ 509 / 1000)
    (hsum : x + y + z = 1) :
    Real.log (541 / 200) < -(x * Real.log x + y * Real.log y + z * Real.log z) := by
  -- Helper: `t ↦ -((u - t) log(u - t) + (v + t) log(v + t))` is decreasing on `[0, δ]` when `0 < u - δ` and `u ≤ v`!
  have hpush : ∀ u v δ : ℝ, 0 ≤ δ → 0 < u - δ → u ≤ v →
      -((u - δ) * Real.log (u - δ) + (v + δ) * Real.log (v + δ)) ≤
      -(u * Real.log u + v * Real.log v) := by
    intro u v δ hδ huδ huv
    have hanti : AntitoneOn (fun t : ℝ => -((u - t) * Real.log (u - t) + (v + t) * Real.log (v + t))) (Set.Icc 0 δ) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 δ)
      · intro t ht
        have h1 : u - t ≠ 0 := by linarith [ht.2]
        have h2 : v + t ≠ 0 := by linarith [ht.1]
        exact ((((continuousAt_const.sub continuousAt_id).mul ((continuousAt_const.sub continuousAt_id).log h1)).add
          ((continuousAt_const.add continuousAt_id).mul ((continuousAt_const.add continuousAt_id).log h2))).neg).continuousWithinAt
      · intro t ht
        have hti : t ∈ Set.Ioo 0 δ := by simpa [interior_Icc] using ht
        have h01 : HasDerivAt (fun s : ℝ => u - s) (-1) t := by simpa using (hasDerivAt_id t).const_sub u
        have h02 : HasDerivAt (fun s : ℝ => v + s) 1 t := by simpa using (hasDerivAt_id t).const_add v
        exact (((h01.differentiableAt.mul (h01.log (ne_of_gt (by linarith [hti.2]))).differentiableAt).add
          (h02.differentiableAt.mul (h02.log (ne_of_gt (by linarith [hti.1]))).differentiableAt)).neg).differentiableWithinAt
      · intro t ht
        have hti : t ∈ Set.Ioo 0 δ := by simpa [interior_Icc] using ht
        have h1pos : 0 < u - t := by linarith [hti.2]
        have h2pos : 0 < v + t := by linarith [hti.1]
        have h01 : HasDerivAt (fun s : ℝ => u - s) (-1) t := by simpa using (hasDerivAt_id t).const_sub u
        have h02 : HasDerivAt (fun s : ℝ => v + s) 1 t := by simpa using (hasDerivAt_id t).const_add v
        have hd1 : HasDerivAt (fun s : ℝ => (u - s) * Real.log (u - s)) (-Real.log (u - t) - 1) t :=
          (h01.mul (h01.log (ne_of_gt h1pos))).congr_deriv (by field_simp [ne_of_gt h1pos]; ring)
        have hd2 : HasDerivAt (fun s : ℝ => (v + s) * Real.log (v + s)) (Real.log (v + t) + 1) t :=
          (h02.mul (h02.log (ne_of_gt h2pos))).congr_deriv (by field_simp [ne_of_gt h2pos])
        have hd : HasDerivAt (fun s : ℝ => -((u - s) * Real.log (u - s) + (v + s) * Real.log (v + s)))
            (Real.log (u - t) - Real.log (v + t)) t :=
          ((hd1.add hd2).neg).congr_deriv (by ring)
        rw [hd.deriv]
        have : Real.log (u - t) ≤ Real.log (v + t) := Real.log_le_log h1pos (by linarith [hti.1])
        linarith
    have h := hanti ⟨le_rfl, hδ⟩ ⟨hδ, le_rfl⟩ hδ
    simpa only [sub_zero, add_zero] using h
  -- WLOG sort `x ≤ y ≤ z`!
  wlog hxy : x ≤ y generalizing x y z
  · have h := this hy1 hy2 hx1 hx2 hz1 hz2 (by linarith) (le_of_lt (not_le.mp hxy))
    linarith
  wlog hyz : y ≤ z generalizing x y z
  · rcases le_total x z with hxz | hzx
    · have h := this hx1 hx2 hz1 hz2 hy1 hy2 (by linarith) hxz (le_of_lt (not_le.mp hyz))
      linarith
    · have h := this hz1 hz2 hx1 hx2 hy1 hy2 (by linarith) hzx hxy
      linarith
  -- Now `158/1000 ≤ x ≤ y ≤ z ≤ 509/1000` and `x + y + z = 1`!
  -- Push `(x, z)` outward by `δ1 = min (x - 158/1000) (509/1000 - z)`:
  by_cases hcase : x - 158 / 1000 ≤ 509 / 1000 - z
  · -- Hits `x' = 158/1000`, `z' = z + (x - 158/1000) ≤ 509/1000`, `y + z' = 842/1000`!
    have h1 := hpush x z (x - 158 / 1000) (by linarith) (by norm_num) (le_trans hxy hyz)
    have h2 := hpush y (z + (x - 158 / 1000)) (509 / 1000 - (z + (x - 158 / 1000)))
      (by linarith) (by linarith) (by linarith)
    have heq_x : x - (x - 158 / 1000) = 158 / 1000 := by ring
    have heq_y : y - (509 / 1000 - (z + (x - 158 / 1000))) = 333 / 1000 := by linarith
    have heq_z : z + (x - 158 / 1000) + (509 / 1000 - (z + (x - 158 / 1000))) = 509 / 1000 := by ring
    rw [heq_x] at h1; rw [heq_y, heq_z] at h2
    linarith [entropy_vertex_gt]
  · -- Hits `z' = 509/1000`, `x' = x - (509/1000 - z) ≥ 158/1000`, `x' + y = 491/1000`!
    push Not at hcase
    have h1 := hpush x z (509 / 1000 - z) (by linarith) (by linarith) (le_trans hxy hyz)
    have h2 := hpush (x - (509 / 1000 - z)) y (x - (509 / 1000 - z) - 158 / 1000)
      (by linarith) (by linarith) (by linarith)
    have heq_z : z + (509 / 1000 - z) = 509 / 1000 := by ring
    have heq_x : x - (509 / 1000 - z) - (x - (509 / 1000 - z) - 158 / 1000) = 158 / 1000 := by ring
    have heq_y : y + (x - (509 / 1000 - z) - 158 / 1000) = 333 / 1000 := by linarith
    rw [heq_z] at h1; rw [heq_x, heq_y] at h2
    linarith [entropy_vertex_gt]

/-- **Section 5 Headline Theorem (Largest-Gap Weighted-Entropy Valley Exclusion):**
    After `t < 16/100`, given the 3 remaining points `q0, q1, q2` projected onto `U^⊥`,
    there exists a permutation `(i0, i1, i2)` (apex `N = P i0`, second base pair `B1 = P i1, B2 = P i2`)
    and an orthonormal basis `(U, E1, E2)` of `ℝ³` with `E1, E2 ⊥ U` and angles `d, φ` such that:
    - `|z_r| ≤ 249/1000`, `r_r ≥ 968/1000` for all `r ∈ {i0, i1, i2}`,
    - `P i1 = r1 * (sin d • E1 + cos d • E2) + z1 • U`,
    - `P i2 = r2 * (sin d • E1 - cos d • E2) + z2 • U`,
    - `P i0 = r0 * (-cos φ • E1 + sin φ • E2) + z0 • U`,
    - `|sin d| < 20 / 100` (`sin d ∈ [-0.16, 0.20)`), `cos d > 0`, and `|φ| ≤ max d 0 + 16 / 100` (actually `|φ| ≤ |d| + 16 / 100`, with `|d| + 16/100 ≤ arcsin(0.20) + 0.16`)! -/
theorem largest_gap_sin_d_lt_020 {k : ℝ} (hk : 20 ≤ k) {P : Fin 5 → Vec3}
    (hS : ∀ i, OnSphere (P i)) (hD : Pairwise (fun i j => P i ≠ P j))
    (hE : FkSphere k P < 541 / 100) {p0 : Fin 5 × Fin 5} (hp0 : p0 ∈ pairs5)
    (hmin : ∀ p ∈ pairs5, dot3 (P p0.1) (P p0.2) ≤ dot3 (P p.1) (P p.2)) :
    let c := smul3 (1 / 2) (add3 (P p0.1) (P p0.2))
    let t := norm3 c
    let α := Real.sqrt (1 - t ^ 2)
    let U := smul3 (1 / (2 * α)) (sub3 (P p0.1) (P p0.2))
    ∃ (i0 i1 i2 : Fin 5) (E1 E2 : Vec3) (d φ : ℝ),
      i0 ≠ i1 ∧ i0 ≠ i2 ∧ i1 ≠ i2 ∧
      i0 ≠ p0.1 ∧ i0 ≠ p0.2 ∧ i1 ≠ p0.1 ∧ i1 ≠ p0.2 ∧ i2 ≠ p0.1 ∧ i2 ≠ p0.2 ∧
      normSq3 E1 = 1 ∧ normSq3 E2 = 1 ∧ dot3 U E1 = 0 ∧ dot3 U E2 = 0 ∧ dot3 E1 E2 = 0 ∧
      0 < t ∧ t < 16 / 100 ∧ 987 / 1000 ≤ α ∧
      |dot3 (P i0) U| ≤ 249 / 1000 ∧ |dot3 (P i1) U| ≤ 249 / 1000 ∧ |dot3 (P i2) U| ≤ 249 / 1000 ∧
      968 / 1000 ≤ Real.sqrt (1 - (dot3 (P i0) U) ^ 2) ∧
      968 / 1000 ≤ Real.sqrt (1 - (dot3 (P i1) U) ^ 2) ∧
      968 / 1000 ≤ Real.sqrt (1 - (dot3 (P i2) U) ^ 2) ∧
      dot3 (P i1) E1 = Real.sqrt (1 - (dot3 (P i1) U) ^ 2) * Real.sin d ∧
      dot3 (P i1) E2 = Real.sqrt (1 - (dot3 (P i1) U) ^ 2) * Real.cos d ∧
      dot3 (P i2) E1 = Real.sqrt (1 - (dot3 (P i2) U) ^ 2) * Real.sin d ∧
      dot3 (P i2) E2 = -Real.sqrt (1 - (dot3 (P i2) U) ^ 2) * Real.cos d ∧
      dot3 (P i0) E1 = -Real.sqrt (1 - (dot3 (P i0) U) ^ 2) * Real.cos φ ∧
      dot3 (P i0) E2 = Real.sqrt (1 - (dot3 (P i0) U) ^ 2) * Real.sin φ ∧
      -(16 / 100 : ℝ) ≤ d ∧ d ≤ Real.pi / 6 ∧ Real.sin d < 20 / 100 ∧
      |Real.sin d| < 20 / 100 ∧ 0 < Real.cos d ∧ |φ| ≤ d + 16 / 100 := by
  intro c t α U
  have ⟨ht_pos, ht_16⟩ := min_pair_t_lt_016 hk hS hD hE hp0 hmin
  have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith
  have hα_pos : 0 < α := Real.sqrt_pos.mpr h1mt2
  have hα_sq : α ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (le_of_lt h1mt2)
  have hα_ge : (987 / 1000 : ℝ) ≤ α := (Real.le_sqrt (by norm_num) (le_of_lt h1mt2)).mpr (by nlinarith)
  have hU : normSq3 U = 1 := by
    unfold U; rw [normSq3_smul, normSq3_sub, hS p0.1, hS p0.2]
    have ht_sq : t ^ 2 = (1 + dot3 (P p0.1) (P p0.2)) / 2 := by
      unfold t c; rw [norm3_sq, normSq3_smul, normSq3_add, hS p0.1, hS p0.2]; ring
    have hdot : dot3 (P p0.1) (P p0.2) = 2 * t ^ 2 - 1 := by linarith
    rw [hdot]; field_simp [ne_of_gt hα_pos]; nlinarith [hα_sq]
  have hA1_eq : P p0.1 = add3 c (smul3 α U) := by
    apply vec3_eq_of_coords <;> (unfold c U add3 sub3 smul3; dsimp only; field_simp [ne_of_gt hα_pos]; ring)
  have hA2_eq : P p0.2 = sub3 c (smul3 α U) := by
    apply vec3_eq_of_coords <;> (unfold c U sub3 add3 smul3; dsimp only; field_simp [ne_of_gt hα_pos]; ring)
  -- Initial orthonormal basis `(U, F1, F2)`
  rcases exists_orthonormal_basis U hU with ⟨F1, F2, hF1, hF2, hUF1, hUF2, hF1F2⟩
  have hp0_ne : p0.1 ≠ p0.2 := ne_of_lt (Finset.mem_filter.mp hp0).2
  set Rset : Finset (Fin 5) := (Finset.univ.erase p0.1).erase p0.2
  have hRcard : Rset.card = 3 := by
    unfold Rset
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp0_ne.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _)]
    decide
  rcases Finset.card_eq_three.mp hRcard with ⟨q0, q1, q2, hq01, hq02, hq12, hRset_eq⟩
  have hq_mem : ∀ q ∈ ({q0, q1, q2} : Finset (Fin 5)), q ≠ p0.1 ∧ q ≠ p0.2 := by
    intro q hq; rw [← hRset_eq] at hq
    exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1, (Finset.mem_erase.mp hq).1⟩
  -- For each `q ∈ {q0, q1, q2}`, `|z_q| ≤ 0.249` and `r_q ≥ 0.968`!
  have hzr : ∀ q : Fin 5, q ≠ p0.1 → q ≠ p0.2 →
      |dot3 (P q) U| ≤ 249 / 1000 ∧ 968 / 1000 ≤ Real.sqrt (1 - (dot3 (P q) U) ^ 2) := by
    intro q hq1 hq2
    have hA1q : dot3 (P q) (P p0.1) = dot3 c (P q) + α * dot3 (P q) U := by
      rw [hA1_eq, dot3_add_right, dot3_comm (P q) c, dot3_smul_right]
    have hA2q : dot3 (P q) (P p0.2) = dot3 c (P q) - α * dot3 (P q) U := by
      rw [hA2_eq, dot3_sub_right, dot3_comm (P q) c, dot3_smul_right]
    have hd1 := dot_lt_085 hk hS hD hE hq1
    have hd2 := dot_lt_085 hk hS hD hE hq2
    have hc_ge : -t ≤ dot3 c (P q) := by
      have hcs := abs_dot3_le c (P q)
      have hPq1 : norm3 (P q) = 1 := by unfold norm3; rw [hS q, Real.sqrt_one]
      rw [hPq1, mul_one] at hcs; exact (abs_le.mp hcs).1
    have hz : |dot3 (P q) U| ≤ 249 / 1000 := by
      have h1 : α * |dot3 (P q) U| ≤ 85 / 1000 + t := by
        rcases le_total 0 (dot3 (P q) U) with h | h
        · rw [abs_of_nonneg h]; linarith
        · rw [abs_of_nonpos h]; linarith
      nlinarith [abs_nonneg (dot3 (P q) U)]
    have hr : 968 / 1000 ≤ Real.sqrt (1 - (dot3 (P q) U) ^ 2) := by
      have hz2 : (dot3 (P q) U) ^ 2 ≤ (249 / 1000 : ℝ) ^ 2 := by nlinarith [abs_le.mp hz]
      exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by nlinarith)
    exact ⟨hz, hr⟩
  -- Assign polar angles `ψ_q ∈ (-π, π]` in `(F1, F2)` to `q0, q1, q2`!
  have hpolar : ∀ q : Fin 5, q ≠ p0.1 → q ≠ p0.2 →
      ∃ ψ : ℝ, -Real.pi < ψ ∧ ψ ≤ Real.pi ∧
        Real.sqrt (1 - (dot3 (P q) U) ^ 2) * Real.cos ψ = dot3 (P q) F1 ∧
        Real.sqrt (1 - (dot3 (P q) U) ^ 2) * Real.sin ψ = dot3 (P q) F2 := by
    intro q hq1 hq2
    have ⟨_, hr_ge⟩ := hzr q hq1 hq2
    set r := Real.sqrt (1 - (dot3 (P q) U) ^ 2)
    have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr_ge
    have hparseval : (dot3 (P q) F1) ^ 2 + (dot3 (P q) F2) ^ 2 = r ^ 2 := by
      have hp := parseval_of_frame hU hF1 hF2 hUF1 hUF2 hF1F2 (P q)
      rw [hS q] at hp
      have hsq : r ^ 2 = 1 - (dot3 (P q) U) ^ 2 := Real.sq_sqrt (by linarith [sq_nonneg (dot3 (P q) F1), sq_nonneg (dot3 (P q) F2)])
      linarith
    set x := dot3 (P q) F1 / r; set y := dot3 (P q) F2 / r
    have hxy : x ^ 2 + y ^ 2 = 1 := by unfold x y; field_simp [ne_of_gt hr_pos]; linarith
    have hy_lo : -1 ≤ y := by nlinarith [sq_nonneg x]
    have hy_hi : y ≤ 1 := by nlinarith [sq_nonneg x]
    have hsqrt_x : Real.sqrt (1 - y ^ 2) = |x| := by
      rw [show 1 - y ^ 2 = x ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    by_cases hx0 : 0 ≤ x
    · refine ⟨Real.arcsin y, by linarith [Real.neg_pi_div_two_le_arcsin y, Real.pi_pos],
        by linarith [Real.arcsin_le_pi_div_two y, Real.pi_pos], ?_, ?_⟩
      · rw [Real.cos_arcsin, hsqrt_x, abs_of_nonneg hx0]; unfold x; field_simp [ne_of_gt hr_pos]
      · rw [Real.sin_arcsin hy_lo hy_hi]; unfold y; field_simp [ne_of_gt hr_pos]
    · push Not at hx0
      by_cases hy0 : 0 ≤ y
      · refine ⟨Real.pi - Real.arcsin y, by linarith [Real.arcsin_le_pi_div_two y, Real.pi_pos],
          by linarith [Real.arcsin_nonneg.mpr hy0], ?_, ?_⟩
        · rw [Real.cos_pi_sub, Real.cos_arcsin, hsqrt_x, abs_of_neg hx0]; unfold x; field_simp [ne_of_gt hr_pos]
        · rw [Real.sin_pi_sub, Real.sin_arcsin hy_lo hy_hi]; unfold y; field_simp [ne_of_gt hr_pos]
      · push Not at hy0
        have has_neg : Real.arcsin y < 0 := Real.arcsin_lt_zero.mpr hy0
        refine ⟨-Real.pi - Real.arcsin y, by linarith,
          by linarith [Real.neg_pi_div_two_le_arcsin y, Real.pi_pos], ?_, ?_⟩
        · rw [show -Real.pi - Real.arcsin y = -(Real.arcsin y + Real.pi) by ring, Real.cos_neg,
            Real.cos_add_pi, Real.cos_arcsin, hsqrt_x, abs_of_neg hx0]; unfold x; field_simp [ne_of_gt hr_pos]
        · rw [show -Real.pi - Real.arcsin y = -(Real.arcsin y + Real.pi) by ring, Real.sin_neg,
            Real.sin_add_pi, neg_neg, Real.sin_arcsin hy_lo hy_hi]; unfold y; field_simp [ne_of_gt hr_pos]
  rcases hpolar q0 (hq_mem q0 (by simp)).1 (hq_mem q0 (by simp)).2 with ⟨p0a, hp0a_lo, hp0a_hi, hp0a_c, hp0a_s⟩
  rcases hpolar q1 (hq_mem q1 (by simp)).1 (hq_mem q1 (by simp)).2 with ⟨p1a, hp1a_lo, hp1a_hi, hp1a_c, hp1a_s⟩
  rcases hpolar q2 (hq_mem q2 (by simp)).1 (hq_mem q2 (by simp)).2 with ⟨p2a, hp2a_lo, hp2a_hi, hp2a_c, hp2a_s⟩
  -- Sort cyclically `α0 ≤ α1 ≤ α2` in `(-π, π]` and rotate so the LARGEST cyclic gap is `2π - (α2 - α0)`!
  -- Specifically, among the 3 cyclic triples `(j0, j1, j2)` with cyclic angles `β0 ≤ β1 ≤ β2 < β0 + 2π`,
  -- pick the one maximizing `Δ_big = 2π - (β2 - β0)` (so `Δ_big ≥ 2π/3` and both other gaps `Δ1 = β1 - β0`, `Δ2 = β2 - β1` satisfy `Δ1, Δ2 ≤ Δ_big`)!
  have hcyc : ∃ (a0 a1 a2 : Fin 5) (β0 β1 β2 : ℝ),
      a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2 ∧
      a0 ≠ p0.1 ∧ a0 ≠ p0.2 ∧ a1 ≠ p0.1 ∧ a1 ≠ p0.2 ∧ a2 ≠ p0.1 ∧ a2 ≠ p0.2 ∧
      β0 ≤ β1 ∧ β1 ≤ β2 ∧ β2 ≤ β0 + 2 * Real.pi ∧
      Real.sqrt (1 - (dot3 (P a0) U) ^ 2) * Real.cos β0 = dot3 (P a0) F1 ∧
      Real.sqrt (1 - (dot3 (P a0) U) ^ 2) * Real.sin β0 = dot3 (P a0) F2 ∧
      Real.sqrt (1 - (dot3 (P a1) U) ^ 2) * Real.cos β1 = dot3 (P a1) F1 ∧
      Real.sqrt (1 - (dot3 (P a1) U) ^ 2) * Real.sin β1 = dot3 (P a1) F2 ∧
      Real.sqrt (1 - (dot3 (P a2) U) ^ 2) * Real.cos β2 = dot3 (P a2) F1 ∧
      Real.sqrt (1 - (dot3 (P a2) U) ^ 2) * Real.sin β2 = dot3 (P a2) F2 ∧
      β1 - β0 ≤ 2 * Real.pi - (β2 - β0) ∧ β2 - β1 ≤ 2 * Real.pi - (β2 - β0) := by
    -- First sort `(q0, q1, q2)` into `(s0, s1, s2)` with `γ0 ≤ γ1 ≤ γ2 ≤ γ0 + 2π`:
    have hord : ∃ (s0 s1 s2 : Fin 5) (γ0 γ1 γ2 : ℝ),
        s0 ≠ s1 ∧ s0 ≠ s2 ∧ s1 ≠ s2 ∧
        s0 ≠ p0.1 ∧ s0 ≠ p0.2 ∧ s1 ≠ p0.1 ∧ s1 ≠ p0.2 ∧ s2 ≠ p0.1 ∧ s2 ≠ p0.2 ∧
        γ0 ≤ γ1 ∧ γ1 ≤ γ2 ∧ γ2 ≤ γ0 + 2 * Real.pi ∧
        Real.sqrt (1 - (dot3 (P s0) U) ^ 2) * Real.cos γ0 = dot3 (P s0) F1 ∧
        Real.sqrt (1 - (dot3 (P s0) U) ^ 2) * Real.sin γ0 = dot3 (P s0) F2 ∧
        Real.sqrt (1 - (dot3 (P s1) U) ^ 2) * Real.cos γ1 = dot3 (P s1) F1 ∧
        Real.sqrt (1 - (dot3 (P s1) U) ^ 2) * Real.sin γ1 = dot3 (P s1) F2 ∧
        Real.sqrt (1 - (dot3 (P s2) U) ^ 2) * Real.cos γ2 = dot3 (P s2) F1 ∧
        Real.sqrt (1 - (dot3 (P s2) U) ^ 2) * Real.sin γ2 = dot3 (P s2) F2 := by
      have hm0 := hq_mem q0 (by simp); have hm1 := hq_mem q1 (by simp); have hm2 := hq_mem q2 (by simp)
      rcases le_total p0a p1a with h01 | h10
      · rcases le_total p1a p2a with h12 | h21
        · exact ⟨q0, q1, q2, p0a, p1a, p2a, hq01, hq02, hq12, hm0.1, hm0.2, hm1.1, hm1.2, hm2.1, hm2.2,
            h01, h12, by linarith, hp0a_c, hp0a_s, hp1a_c, hp1a_s, hp2a_c, hp2a_s⟩
        · rcases le_total p0a p2a with h02 | h20
          · exact ⟨q0, q2, q1, p0a, p2a, p1a, hq02, hq01, hq12.symm, hm0.1, hm0.2, hm2.1, hm2.2, hm1.1, hm1.2,
              h02, h21, by linarith, hp0a_c, hp0a_s, hp2a_c, hp2a_s, hp1a_c, hp1a_s⟩
          · exact ⟨q2, q0, q1, p2a, p0a, p1a, hq02.symm, hq12.symm, hq01, hm2.1, hm2.2, hm0.1, hm0.2, hm1.1, hm1.2,
              h20, h01, by linarith, hp2a_c, hp2a_s, hp0a_c, hp0a_s, hp1a_c, hp1a_s⟩
      · rcases le_total p0a p2a with h02 | h20
        · exact ⟨q1, q0, q2, p1a, p0a, p2a, hq01.symm, hq12, hq02, hm1.1, hm1.2, hm0.1, hm0.2, hm2.1, hm2.2,
            h10, h02, by linarith, hp1a_c, hp1a_s, hp0a_c, hp0a_s, hp2a_c, hp2a_s⟩
        · rcases le_total p1a p2a with h12 | h21
          · exact ⟨q1, q2, q0, p1a, p2a, p0a, hq12, hq01.symm, hq02.symm, hm1.1, hm1.2, hm2.1, hm2.2, hm0.1, hm0.2,
              h12, h20, by linarith, hp1a_c, hp1a_s, hp2a_c, hp2a_s, hp0a_c, hp0a_s⟩
          · exact ⟨q2, q1, q0, p2a, p1a, p0a, hq12.symm, hq02.symm, hq01.symm, hm2.1, hm2.2, hm1.1, hm1.2, hm0.1, hm0.2,
              h21, h10, by linarith, hp2a_c, hp2a_s, hp1a_c, hp1a_s, hp0a_c, hp0a_s⟩
    rcases hord with ⟨s0, s1, s2, γ0, γ1, γ2, hs01, hs02, hs12, h0a, h0b, h1a, h1b, h2a, h2b,
      h01, h12, h20, hc0, hs0, hc1, hs1, hc2, hs2⟩
    set gA := γ1 - γ0; set gB := γ2 - γ1; set gC := 2 * Real.pi - (γ2 - γ0)
    by_cases hCmax : gA ≤ gC ∧ gB ≤ gC
    · exact ⟨s0, s1, s2, γ0, γ1, γ2, hs01, hs02, hs12, h0a, h0b, h1a, h1b, h2a, h2b,
        h01, h12, h20, hc0, hs0, hc1, hs1, hc2, hs2, hCmax.1, hCmax.2⟩
    · by_cases hAmax : gB ≤ gA ∧ gC ≤ gA
      · exact ⟨s1, s2, s0, γ1, γ2, γ0 + 2 * Real.pi, hs12, hs01.symm, hs02.symm, h1a, h1b, h2a, h2b, h0a, h0b,
          h12, by linarith, by linarith, hc1, hs1, hc2, hs2,
          by rw [Real.cos_add_two_pi]; exact hc0, by rw [Real.sin_add_two_pi]; exact hs0,
          by unfold gA gB at *; linarith, by unfold gA gC at *; linarith⟩
      · have hB1 : gA ≤ gB := by
          by_cases h1 : gA ≤ gC
          · have h2 : gC < gB := not_le.mp (fun h => hCmax ⟨h1, h⟩)
            linarith
          · have h2 : gC < gA := not_le.mp h1
            have h3 : gA < gB := not_le.mp (fun h => hAmax ⟨h, le_of_lt h2⟩)
            linarith
        have hB2 : gC ≤ gB := by
          by_cases h1 : gA ≤ gC
          · have h2 : gC < gB := not_le.mp (fun h => hCmax ⟨h1, h⟩)
            linarith
          · have h2 : gC < gA := not_le.mp h1
            linarith
        exact ⟨s2, s0, s1, γ2, γ0 + 2 * Real.pi, γ1 + 2 * Real.pi, hs02.symm, hs12.symm, hs01, h2a, h2b, h0a, h0b, h1a, h1b,
          by linarith, by linarith, by linarith, hc2, hs2,
          by rw [Real.cos_add_two_pi]; exact hc0, by rw [Real.sin_add_two_pi]; exact hs0,
          by rw [Real.cos_add_two_pi]; exact hc1, by rw [Real.sin_add_two_pi]; exact hs1,
          by dsimp only [gA, gB, gC] at hB1 hB2; linarith,
          by dsimp only [gA, gB, gC] at hB1 hB2; linarith⟩
  -- Wait: in `hcyc`, `a1` is the middle point (opposite the largest gap `2π - (β2 - β0)`),
  -- while `a0, a2` are the two endpoints of the largest gap!
  -- So set `i0 := a1` (apex candidate), `i1 := a2`, `i2 := a0`!
  rcases hcyc with ⟨a0, a1, a2, β0, β1, β2, ha01, ha02, ha12, ha0a, ha0b, ha1a, ha1b, ha2a, ha2b,
    hβ01, hβ12, hβ20, hc0, hs0, hc1, hs1, hc2, hs2, hgapA, hgapB⟩
  set i0 := a1; set i1 := a2; set i2 := a0
  -- Check each cyclic gap `≥ π/2 - 0.16`!
  have hgap_ge : ∀ (ia ib : Fin 5) (γa γb : ℝ), ia ≠ ib → ia ≠ p0.1 → ia ≠ p0.2 → ib ≠ p0.1 → ib ≠ p0.2 →
      0 ≤ γb - γa → γb - γa ≤ Real.pi →
      Real.sqrt (1 - (dot3 (P ia) U) ^ 2) * Real.cos γa = dot3 (P ia) F1 →
      Real.sqrt (1 - (dot3 (P ia) U) ^ 2) * Real.sin γa = dot3 (P ia) F2 →
      Real.sqrt (1 - (dot3 (P ib) U) ^ 2) * Real.cos γb = dot3 (P ib) F1 →
      Real.sqrt (1 - (dot3 (P ib) U) ^ 2) * Real.sin γb = dot3 (P ib) F2 →
      Real.pi / 2 - 16 / 100 ≤ γb - γa := by
    intro ia ib γa γb hne ha1 ha2 hb1 hb2 hg0 hgpi hac has hbc hbs
    have ⟨hza, hra⟩ := hzr ia ha1 ha2
    have ⟨hzb, hrb⟩ := hzr ib hb1 hb2
    have hdot_eq : dot3 (P ia) (P ib) = Real.sqrt (1 - (dot3 (P ia) U) ^ 2) * Real.sqrt (1 - (dot3 (P ib) U) ^ 2) *
        Real.cos (γb - γa) + dot3 (P ia) U * dot3 (P ib) U := by
      have hR := (ortho_of_frame hU hF1 hF2 hUF1 hUF2 hF1F2 (P ia) (P ib)).symm
      change dot3 (P ia) (P ib) = dot3 (P ia) U * dot3 (P ib) U + dot3 (P ia) F1 * dot3 (P ib) F1 +
          dot3 (P ia) F2 * dot3 (P ib) F2 at hR
      rw [hR, ← hac, ← has, ← hbc, ← hbs, Real.cos_sub]; ring
    have hd_lt := dot_lt_085 hk hS hD hE hne
    have hzz : |dot3 (P ia) U * dot3 (P ib) U| ≤ (249 / 1000 : ℝ) ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul hza hzb (abs_nonneg _) (by norm_num)
    have hcos_le : Real.cos (γb - γa) ≤ 158 / 1000 := by
      have h1 : Real.sqrt (1 - (dot3 (P ia) U) ^ 2) * Real.sqrt (1 - (dot3 (P ib) U) ^ 2) * Real.cos (γb - γa) ≤
          85 / 1000 + (249 / 1000 : ℝ) ^ 2 := by linarith [(abs_le.mp hzz).1]
      have h2 : (968 / 1000 : ℝ) ^ 2 ≤ Real.sqrt (1 - (dot3 (P ia) U) ^ 2) * Real.sqrt (1 - (dot3 (P ib) U) ^ 2) := by
        rw [sq]; exact mul_le_mul hra hrb (by norm_num) (Real.sqrt_nonneg _)
      by_cases hcp : 0 ≤ Real.cos (γb - γa)
      · have h3 : (968 / 1000 : ℝ) ^ 2 * Real.cos (γb - γa) ≤ 85 / 1000 + (249 / 1000 : ℝ) ^ 2 :=
          le_trans (mul_le_mul_of_nonneg_right h2 hcp) h1
        linarith
      · linarith
    -- `sin(0.16) ≥ 0.16 - 0.16^3 / 6 > 0.159 > 0.158`, so `cos(γb - γa) = sin(π/2 - (γb - γa)) ≤ 0.158 < sin(0.16)`!
    have hsin16 : (158 / 1000 : ℝ) < Real.sin (16 / 100) := by
      have h := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 16 / 100)
      linarith
    by_contra hlt; push Not at hlt
    have h1 : Real.sin (16 / 100) < Real.sin (Real.pi / 2 - (γb - γa)) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
    rw [Real.sin_pi_div_two_sub] at h1
    linarith
  have hΔ0_ge : 2 * Real.pi / 3 ≤ 2 * Real.pi - (β2 - β0) := by linarith [hgapA, hgapB]
  -- Rotate frame `(F1, F2)` by `μ = (β0 + β2)/2 + π` so that `i1 = a2` is at `(sin d, cos d)`, `i2 = a0` is at `(sin d, -cos d)`,
  -- and `i0 = a1` is at `(-cos φ, sin φ)`!
  -- Check: `a2` has angle `β2 = (β0+β2)/2 + (β2-β0)/2`. Relative to `μ_bis = (β0+β2)/2 + π` (the bisector of the LARGEST gap!):
  -- Wait: the largest gap goes from `β2` to `β0 + 2π` of length `2π - (β2 - β0) = π + 2d`!
  -- Its bisector is `μ_bis = (β2 + β0 + 2π)/2 = (β0 + β2)/2 + π`!
  -- Relative to `μ_bis`:
  --   `β2 - μ_bis = (β2 - β0)/2 - π = -(π/2 + d)` -> wait: `cos(-(π/2 + d)) = -sin d`, `sin(-(π/2 + d)) = -cos d`!
  --   So if we set `E1 = cos(μ_bis - π) F1 + sin(μ_bis - π) F2 = -cos(μ_bis) F1 - sin(μ_bis) F2` (pointing AWAY from the largest gap, wait toward `i0` = negative!)
  --   Let's check directly with `μ0 := (β0 + β2) / 2`!
  --   Define:
  --     `E1 := -cos μ0 • F1 - sin μ0 • F2` (so `E1` points into the largest gap: angle `μ0 + π`!)
  --     `E2 := sin μ0 • F1 - cos μ0 • F2` (90° CW from `E1`, so `E1 ⊥ E2`!)
  --   Wait: let's check dot products with `(cos β, sin β)`!
  --     `(cos β, sin β) · (-cos μ0, -sin μ0) = -cos(β - μ0)`!
  --     `(cos β, sin β) · (sin μ0, -cos μ0) = -sin(β - μ0)`!
  --   Now plug in `d := (Real.pi - (β2 - β0)) / 2` (so `β2 - β0 = π - 2d`, largest gap = `π + 2d`!):
  --   Wait: `β2 - μ0 = (β2 - β0)/2 = π/2 - d`, `β0 - μ0 = -(π/2 - d)`!
  --   Then:
  -- Align the horizontal basis `(E1, E2)` with the largest cyclic gap `Δ_0 = π - 2 d`:
  -- setting `d = (β2 - β0 - π) / 2 ∈ [-0.16, π/6]` and `φ = β1 - (β0 + β2)/2` places
  -- `e_1 = (sin d, cos d)`, `e_2 = (sin d, -cos d)`, and `e_0 = (-cos φ, sin φ)` with `|φ| ≤ d + 0.16`.
  set μ0 := (β0 + β2) / 2
  set d := (β2 - β0 - Real.pi) / 2
  set φ := β1 - μ0
  set E1 := add3 (smul3 (-Real.cos μ0) F1) (smul3 (-Real.sin μ0) F2)
  set E2 := add3 (smul3 (-Real.sin μ0) F1) (smul3 (Real.cos μ0) F2)
  have hE1 : normSq3 E1 = 1 := by
    unfold E1; rw [normSq3_add, normSq3_smul, normSq3_smul, dot3_smul_left, dot3_smul_right, hF1, hF2, hF1F2]
    have := Real.sin_sq_add_cos_sq μ0; linarith
  have hE2 : normSq3 E2 = 1 := by
    unfold E2; rw [normSq3_add, normSq3_smul, normSq3_smul, dot3_smul_left, dot3_smul_right, hF1, hF2, hF1F2]
    have := Real.sin_sq_add_cos_sq μ0; linarith
  have hUE1 : dot3 U E1 = 0 := by unfold E1; rw [dot3_add_right, dot3_smul_right, dot3_smul_right, hUF1, hUF2]; ring
  have hUE2 : dot3 U E2 = 0 := by unfold E2; rw [dot3_add_right, dot3_smul_right, dot3_smul_right, hUF1, hUF2]; ring
  have hE1E2 : dot3 E1 E2 = 0 := by
    have hF21 : dot3 F2 F1 = 0 := by rw [dot3_comm]; exact hF1F2
    unfold E1 E2
    rw [dot3_add_left, dot3_add_right, dot3_add_right, dot3_smul_left, dot3_smul_left,
        dot3_smul_left, dot3_smul_left, dot3_smul_right, dot3_smul_right, dot3_smul_right,
        dot3_smul_right, hF1F2, hF21]
    unfold normSq3 at hF1 hF2; rw [hF1, hF2]; ring
  have hd_hi : d ≤ Real.pi / 6 := by unfold d; linarith [hΔ0_ge]
  -- Both other gaps are `≤ π` (since `β1 - β0 + (β2 - β1) = β2 - β0 ≤ 4π/3`, wait could one gap exceed `π`?
  -- Since `β1 - β0 ≤ 2π - (β2 - β0)` and `β2 - β1 ≥ 0`, `2*(β1 - β0) ≤ 2π`, so `β1 - β0 ≤ π`! Same for `β2 - β1 ≤ π`!!)
  have hβ01_le_pi : β1 - β0 ≤ Real.pi := by linarith only [hgapA, hβ12]
  have hβ12_le_pi : β2 - β1 ≤ Real.pi := by linarith only [hgapB, hβ01]
  have hβ01_ge : Real.pi / 2 - 16 / 100 ≤ β1 - β0 :=
    hgap_ge a0 a1 β0 β1 ha01 ha0a ha0b ha1a ha1b (by linarith only [hβ01]) hβ01_le_pi hc0 hs0 hc1 hs1
  have hβ12_ge : Real.pi / 2 - 16 / 100 ≤ β2 - β1 :=
    hgap_ge a1 a2 β1 β2 ha12 ha1a ha1b ha2a ha2b (by linarith only [hβ12]) hβ12_le_pi hc1 hs1 hc2 hs2
  have hd_lo : -(16 / 100 : ℝ) ≤ d := by unfold d; linarith only [hβ01_ge, hβ12_ge]
  have hφ_abs : |φ| ≤ d + 16 / 100 := by
    rw [abs_le]; constructor <;> (unfold φ μ0 d; linarith only [hβ01_ge, hβ12_ge])
  have hcos_d_pos : 0 < Real.cos d :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [hd_lo, Real.pi_gt_three], by linarith only [hd_hi, Real.pi_gt_three]⟩
  -- Dot products in the new basis `(E1, E2)`:
  have hdotE1 : ∀ (q : Fin 5) (β : ℝ),
      Real.sqrt (1 - (dot3 (P q) U) ^ 2) * Real.cos β = dot3 (P q) F1 →
      Real.sqrt (1 - (dot3 (P q) U) ^ 2) * Real.sin β = dot3 (P q) F2 →
      dot3 (P q) E1 = -Real.sqrt (1 - (dot3 (P q) U) ^ 2) * Real.cos (β - μ0) := by
    intro q β hc hs
    unfold E1; rw [dot3_add_right, dot3_smul_right, dot3_smul_right, ← hc, ← hs, Real.cos_sub]; ring
  have hdotE2 : ∀ (q : Fin 5) (β : ℝ),
      Real.sqrt (1 - (dot3 (P q) U) ^ 2) * Real.cos β = dot3 (P q) F1 →
      Real.sqrt (1 - (dot3 (P q) U) ^ 2) * Real.sin β = dot3 (P q) F2 →
      dot3 (P q) E2 = Real.sqrt (1 - (dot3 (P q) U) ^ 2) * Real.sin (β - μ0) := by
    intro q β hc hs
    unfold E2; rw [dot3_add_right, dot3_smul_right, dot3_smul_right, ← hc, ← hs, Real.sin_sub]; ring
  have hcos_half : Real.cos (Real.pi / 2 + d) = -Real.sin d := by
    rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  have hsin_half : Real.sin (Real.pi / 2 + d) = Real.cos d := by
    rw [Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  have hi1_E1 : dot3 (P i1) E1 = Real.sqrt (1 - (dot3 (P i1) U) ^ 2) * Real.sin d := by
    rw [hdotE1 a2 β2 hc2 hs2, show β2 - μ0 = Real.pi / 2 + d by unfold μ0 d; ring, hcos_half]; ring
  have hi1_E2 : dot3 (P i1) E2 = Real.sqrt (1 - (dot3 (P i1) U) ^ 2) * Real.cos d := by
    rw [hdotE2 a2 β2 hc2 hs2, show β2 - μ0 = Real.pi / 2 + d by unfold μ0 d; ring, hsin_half]
  have hi2_E1 : dot3 (P i2) E1 = Real.sqrt (1 - (dot3 (P i2) U) ^ 2) * Real.sin d := by
    rw [hdotE1 a0 β0 hc0 hs0, show β0 - μ0 = -(Real.pi / 2 + d) by unfold μ0 d; ring, Real.cos_neg, hcos_half]; ring
  have hi2_E2 : dot3 (P i2) E2 = -Real.sqrt (1 - (dot3 (P i2) U) ^ 2) * Real.cos d := by
    rw [hdotE2 a0 β0 hc0 hs0, show β0 - μ0 = -(Real.pi / 2 + d) by unfold μ0 d; ring, Real.sin_neg, hsin_half]; ring
  have hi0_E1 : dot3 (P i0) E1 = -Real.sqrt (1 - (dot3 (P i0) U) ^ 2) * Real.cos φ := hdotE1 a1 β1 hc1 hs1
  have hi0_E2 : dot3 (P i0) E2 = Real.sqrt (1 - (dot3 (P i0) U) ^ 2) * Real.sin φ := hdotE2 a1 β1 hc1 hs1
  -- **THE ENTROPY LEMMA: prove `sin d < 20 / 100`!**
  have hsin_lt : Real.sin d < 20 / 100 := by
    by_contra hge; push Not at hge
    have hd_pos : 0 < d := by
      by_contra hle; push Not at hle
      have : Real.sin d ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (by linarith [Real.pi_gt_three])
      linarith
    set r0 := Real.sqrt (1 - (dot3 (P i0) U) ^ 2)
    set r1 := Real.sqrt (1 - (dot3 (P i1) U) ^ 2)
    set r2 := Real.sqrt (1 - (dot3 (P i2) U) ^ 2)
    have ⟨hz0, hr0_ge⟩ := hzr i0 ha1a ha1b
    have ⟨hz1, hr1_ge⟩ := hzr i1 ha2a ha2b
    have ⟨hz2, hr2_ge⟩ := hzr i2 ha0a ha0b
    have hr0_pos : 0 < r0 := lt_of_lt_of_le (by norm_num) hr0_ge
    have hr1_pos : 0 < r1 := lt_of_lt_of_le (by norm_num) hr1_ge
    have hr2_pos : 0 < r2 := lt_of_lt_of_le (by norm_num) hr2_ge
    have hr0_le1 : r0 ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg (dot3 (P i0) U)])
    have hr1_le1 : r1 ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg (dot3 (P i1) U)])
    have hr2_le1 : r2 ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg (dot3 (P i2) U)])
    set s0 := Real.sin (2 * d)
    set s1 := Real.cos (d + φ)
    set s2 := Real.cos (d - φ)
    -- Bounds on `s0, s1, s2` (using Fix 1: `|d ± φ| ≤ 2d + 0.16 ≤ π/3 + 0.16`, wait: `β2 - β1 = π/2 + d - φ` and `β1 - β0 = π/2 + d + φ`!
    -- Better: `cos(d + φ) = sin(π/2 + d + φ) = sin(β1 - β0)` and `cos(d - φ) = sin(π/2 + d - φ) = sin(β2 - β1)`!
    -- Since `β1 - β0 ∈ [π/2 - 0.16, 3π/4 + 0.08]` (actually `≤ 4π/3 - (π/2 - 0.16) = 5π/6 + 0.16`, wait:
    -- `β1 - β0 ≤ 2π - (β2 - β0)` AND `β1 - β0 + (β2 - β1) = β2 - β0`, so `2*(β1 - β0) + (β2 - β1) ≤ 2π`!
    -- Since `β2 - β1 ≥ π/2 - 0.16`, `2*(β1 - β0) ≤ 3π/2 + 0.16`, hence `β1 - β0 ≤ 3π/4 + 0.08`!!
    -- Same for `β2 - β1 ≤ 3π/4 + 0.08`!
    -- Therefore `d + φ ∈ [-0.16, π/4 + 0.08]` and `d - φ ∈ [-0.16, π/4 + 0.08]`!
    -- Check `cos(π/4 + 0.08) = (cos 0.08 - sin 0.08) / √2 ≥ (1 - 0.08^2/2 - 0.08) / 1.415 > 0.647 > 0.3919`!!
    -- AND `s0 = sin(2d) = 2 sin d cos d ≥ 2 * (1/5) * (√3/2)`? Wait `d ∈ [arcsin(0.2), π/6]`, so `sin(2d)` is concave on `[0, π/2]`,
    -- min at endpoints `d = arcsin(0.2)` (`2*0.2*√0.96 > 0.3919`) and `d = π/6` (`√3/2 > 0.866`)!
    -- Even simpler: `cos d ≥ cos(π/6) = √3/2 > 0.866`? Wait `sin d ≥ 0.2`, `cos d ≥ √3/2`, so `2 * sin d * cos d ≥ 2 * 0.2 * (√3/2) = 0.2 * √3 > 0.346`!
    -- Wait: check if `s0 ≥ 0.3919` is needed! At `s0 = 0.3919`, `w0 / (w0 + w1 + w2) ≥ 0.3919 / (0.3919 + 1/0.968 + 1/0.968) = 0.3919 / 2.458 = 0.1594 > 0.158`!
    -- So we DO want `s0 ≥ 3919 / 10000` (not `0.346`)! And that's 2 lines: since `2*d ∈ [2*arcsin(0.2), π/3] ⊆ [0, π/2]`,
    -- `sin(2*d)` is INCREASING on `[0, π/2]`, so `sin(2*d) ≥ sin(2 * arcsin(0.2)) = 2 * 0.2 * √(1 - 0.2^2) > 0.3919`!!)
    have hs0_ge : (3919 / 10000 : ℝ) ≤ s0 := by
      have hd_ge_as : Real.arcsin (20 / 100) ≤ d := by
        have hd_as : Real.arcsin (Real.sin d) = d :=
          Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
        rw [← hd_as]
        exact Real.arcsin_le_arcsin hge
      have h2d_le : 2 * d ≤ Real.pi / 2 := by linarith [Real.pi_pos]
      have hsin_mono : Real.sin (2 * Real.arcsin (20 / 100)) ≤ Real.sin (2 * d) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.arcsin_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 20 / 100), Real.pi_pos]) h2d_le (by linarith)
      rw [Real.sin_two_mul, Real.sin_arcsin (by norm_num) (by norm_num), Real.cos_arcsin] at hsin_mono
      have hsq : (97975 / 100000 : ℝ) ≤ Real.sqrt (1 - (20 / 100 : ℝ) ^ 2) :=
        (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
      linarith
    have hs0_le : s0 ≤ 1 := Real.sin_le_one _
    have hs_other_ge : ∀ ψ : ℝ, -(16 / 100 : ℝ) ≤ ψ → ψ ≤ Real.pi / 4 + 8 / 100 → (64 / 100 : ℝ) ≤ Real.cos ψ := by
      intro ψ hlo hhi
      have habs : |ψ| ≤ Real.pi / 4 + 8 / 100 := abs_le.mpr ⟨by linarith [Real.pi_gt_three], hhi⟩
      have h1 : Real.cos (Real.pi / 4 + 8 / 100) ≤ Real.cos ψ := by
        rw [← Real.cos_abs ψ]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg ψ) (by linarith [Real.pi_gt_three]) habs
      rw [Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four] at h1
      have hcos08 : 1 - (8 / 100 : ℝ) ^ 2 / 2 ≤ Real.cos (8 / 100) := Real.one_sub_sq_div_two_le_cos
      have hsin08 : Real.sin (8 / 100) ≤ 8 / 100 := Real.sin_le (by norm_num)
      have hsqrt2 : Real.sqrt 2 ≤ 1415 / 1000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hnum : (916 / 1000 : ℝ) ≤ Real.cos (8 / 100) - Real.sin (8 / 100) := by linarith
      have hdiv : (916 / 1000 : ℝ) / (1415 / 1000) ≤ (Real.cos (8 / 100) - Real.sin (8 / 100)) / Real.sqrt 2 :=
        le_trans (div_le_div_of_nonneg_left (by norm_num) hsqrt2_pos hsqrt2)
          (div_le_div_of_nonneg_right hnum (le_of_lt hsqrt2_pos))
      have hsimp : Real.sqrt 2 / 2 * Real.cos (8 / 100) - Real.sqrt 2 / 2 * Real.sin (8 / 100) =
          (Real.cos (8 / 100) - Real.sin (8 / 100)) / Real.sqrt 2 := by
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        rw [eq_div_iff (ne_of_gt hsqrt2_pos)]
        linear_combination ((Real.cos (8 / 100) - Real.sin (8 / 100)) / 2) * hsq2
      rw [hsimp] at h1
      linarith [show (64 / 100 : ℝ) ≤ (916 / 1000) / (1415 / 1000) by norm_num]
    have hd_plus_φ_lo : -(16 / 100 : ℝ) ≤ d + φ := by unfold d φ μ0; linarith [hβ01_ge]
    have hd_plus_φ_hi : d + φ ≤ Real.pi / 4 + 8 / 100 := by unfold d φ μ0; linarith [hgapA, hβ12_ge]
    have hd_minus_φ_lo : -(16 / 100 : ℝ) ≤ d - φ := by unfold d φ μ0; linarith [hβ12_ge]
    have hd_minus_φ_hi : d - φ ≤ Real.pi / 4 + 8 / 100 := by unfold d φ μ0; linarith [hgapB, hβ01_ge]
    have hs1_ge : (64 / 100 : ℝ) ≤ s1 := hs_other_ge (d + φ) hd_plus_φ_lo hd_plus_φ_hi
    have hs2_ge : (64 / 100 : ℝ) ≤ s2 := hs_other_ge (d - φ) hd_minus_φ_lo hd_minus_φ_hi
    have hs1_le : s1 ≤ 1 := Real.cos_le_one _
    have hs2_le : s2 ≤ 1 := Real.cos_le_one _
    set w0 := s0 / r0; set w1 := s1 / r1; set w2 := s2 / r2
    set W := w0 + w1 + w2
    have hw0_pos : 0 < w0 := div_pos (by linarith) hr0_pos
    have hw1_pos : 0 < w1 := div_pos (by linarith) hr1_pos
    have hw2_pos : 0 < w2 := div_pos (by linarith) hr2_pos
    have hW_pos : 0 < W := by unfold W; linarith
    set l0 := w0 / W; set l1 := w1 / W; set l2 := w2 / W
    have hl_sum : l0 + l1 + l2 = 1 := by unfold l0 l1 l2 W; field_simp [ne_of_gt hW_pos]
    -- Verify vector balance `l0 * (P i0 · E1) + l1 * (P i1 · E1) + l2 * (P i2 · E1) = 0` (and same for `E2`)!
    have hbal_E1 : l0 * dot3 (P i0) E1 + l1 * dot3 (P i1) E1 + l2 * dot3 (P i2) E1 = 0 := by
      have h1 : l0 * dot3 (P i0) E1 = -(Real.sin (2 * d) * Real.cos φ) / W := by
        rw [hi0_E1]; change Real.sin (2 * d) / r0 / W * (-r0 * Real.cos φ) = _
        field_simp [ne_of_gt hr0_pos, ne_of_gt hW_pos]
      have h2 : l1 * dot3 (P i1) E1 = (Real.cos (d + φ) * Real.sin d) / W := by
        rw [hi1_E1]; change Real.cos (d + φ) / r1 / W * (r1 * Real.sin d) = _
        field_simp [ne_of_gt hr1_pos, ne_of_gt hW_pos]
      have h3 : l2 * dot3 (P i2) E1 = (Real.cos (d - φ) * Real.sin d) / W := by
        rw [hi2_E1]; change Real.cos (d - φ) / r2 / W * (r2 * Real.sin d) = _
        field_simp [ne_of_gt hr2_pos, ne_of_gt hW_pos]
      rw [h1, h2, h3, Real.sin_two_mul, Real.cos_add d φ, Real.cos_sub d φ]
      field_simp [ne_of_gt hW_pos]; ring
    have hbal_E2 : l0 * dot3 (P i0) E2 + l1 * dot3 (P i1) E2 + l2 * dot3 (P i2) E2 = 0 := by
      have h1 : l0 * dot3 (P i0) E2 = (Real.sin (2 * d) * Real.sin φ) / W := by
        rw [hi0_E2]; change Real.sin (2 * d) / r0 / W * (r0 * Real.sin φ) = _
        field_simp [ne_of_gt hr0_pos, ne_of_gt hW_pos]
      have h2 : l1 * dot3 (P i1) E2 = (Real.cos (d + φ) * Real.cos d) / W := by
        rw [hi1_E2]; change Real.cos (d + φ) / r1 / W * (r1 * Real.cos d) = _
        field_simp [ne_of_gt hr1_pos, ne_of_gt hW_pos]
      have h3 : l2 * dot3 (P i2) E2 = -(Real.cos (d - φ) * Real.cos d) / W := by
        rw [hi2_E2]; change Real.cos (d - φ) / r2 / W * (-r2 * Real.cos d) = _
        field_simp [ne_of_gt hr2_pos, ne_of_gt hW_pos]
      rw [h1, h2, h3, Real.sin_two_mul, Real.cos_add d φ, Real.cos_sub d φ]
      field_simp [ne_of_gt hW_pos]; ring
    -- Since `c ⊥ U`, `c = (c·E1) E1 + (c·E2) E2`, hence `l0*(c·P i0) + l1*(c·P i1) + l2*(c·P i2) = 0`!
    have hbal_c : l0 * dot3 c (P i0) + l1 * dot3 c (P i1) + l2 * dot3 c (P i2) = 0 := by
      have hcU : dot3 c U = 0 := by
        unfold c U; rw [dot3_smul_left, dot3_smul_right, dot3_add_left, dot3_sub_right, dot3_sub_right]
        have hs1 : dot3 (P p0.1) (P p0.1) = 1 := hS p0.1
        have hs2 : dot3 (P p0.2) (P p0.2) = 1 := hS p0.2
        rw [hs1, hs2, dot3_comm (P p0.2) (P p0.1)]; ring
      have hc_dot : ∀ q : Fin 5, dot3 c (P q) = dot3 c E1 * dot3 (P q) E1 + dot3 c E2 * dot3 (P q) E2 := by
        intro q
        have hR := (ortho_of_frame hU hE1 hE2 hUE1 hUE2 hE1E2 c (P q)).symm
        change dot3 c (P q) = dot3 c U * dot3 (P q) U + dot3 c E1 * dot3 (P q) E1 + dot3 c E2 * dot3 (P q) E2 at hR
        rw [hR, hcU]; ring
      rw [hc_dot i0, hc_dot i1, hc_dot i2]
      calc l0 * (dot3 c E1 * dot3 (P i0) E1 + dot3 c E2 * dot3 (P i0) E2) +
           l1 * (dot3 c E1 * dot3 (P i1) E1 + dot3 c E2 * dot3 (P i1) E2) +
           l2 * (dot3 c E1 * dot3 (P i2) E1 + dot3 c E2 * dot3 (P i2) E2)
          = dot3 c E1 * (l0 * dot3 (P i0) E1 + l1 * dot3 (P i1) E1 + l2 * dot3 (P i2) E1) +
            dot3 c E2 * (l0 * dot3 (P i0) E2 + l1 * dot3 (P i1) E2 + l2 * dot3 (P i2) E2) := by ring
        _ = 0 := by rw [hbal_E1, hbal_E2]; ring
    -- Verify `l0, l1, l2 ∈ [158/1000, 509/1000]`!
    -- Lower bounds:
    have hw0_ge : (3919 / 10000 : ℝ) ≤ w0 := by
      unfold w0; rw [le_div_iff₀ hr0_pos]
      have h1 : (3919 / 10000 : ℝ) * r0 ≤ (3919 / 10000 : ℝ) * 1 := mul_le_mul_of_nonneg_left hr0_le1 (by norm_num)
      linarith
    have hw1_ge : (64 / 100 : ℝ) ≤ w1 := by
      unfold w1; rw [le_div_iff₀ hr1_pos]
      have h1 : (64 / 100 : ℝ) * r1 ≤ (64 / 100 : ℝ) * 1 := mul_le_mul_of_nonneg_left hr1_le1 (by norm_num)
      linarith
    have hw2_ge : (64 / 100 : ℝ) ≤ w2 := by
      unfold w2; rw [le_div_iff₀ hr2_pos]
      have h1 : (64 / 100 : ℝ) * r2 ≤ (64 / 100 : ℝ) * 1 := mul_le_mul_of_nonneg_left hr2_le1 (by norm_num)
      linarith
    have hw0_le : w0 ≤ 1 / (968 / 1000) := le_trans (div_le_div_of_nonneg_right hs0_le (le_of_lt hr0_pos)) (one_div_le_one_div_of_le (by norm_num) hr0_ge)
    have hw1_le : w1 ≤ 1 / (968 / 1000) := le_trans (div_le_div_of_nonneg_right hs1_le (le_of_lt hr1_pos)) (one_div_le_one_div_of_le (by norm_num) hr1_ge)
    have hw2_le : w2 ≤ 1 / (968 / 1000) := le_trans (div_le_div_of_nonneg_right hs2_le (le_of_lt hr2_pos)) (one_div_le_one_div_of_le (by norm_num) hr2_ge)
    have hl0_lo : 158 / 1000 ≤ l0 := by
      unfold l0 W; rw [le_div_iff₀ (by linarith)]
      linarith [hw0_ge, hw1_le, hw2_le]
    have hl1_lo : 158 / 1000 ≤ l1 := by
      unfold l1 W; rw [le_div_iff₀ (by linarith)]
      linarith [hw1_ge, hw0_le, hw2_le]
    have hl2_lo : 158 / 1000 ≤ l2 := by
      unfold l2 W; rw [le_div_iff₀ (by linarith)]
      linarith [hw2_ge, hw0_le, hw1_le]
    -- Upper bounds from vector balance: `l_i * r_i ≤ ∑_{j ≠ i} l_j * r_j ≤ 1 - l_i` -> `l_i * (1 + 0.968) ≤ 1` -> `l_i ≤ 0.509`!
    have hl_ub_of_bal : ∀ (la lb lc ra rb rc x1 y1 x2 y2 x3 y3 : ℝ),
        0 < la → 0 < lb → 0 < lc → la + lb + lc = 1 → 968 / 1000 ≤ ra → 0 ≤ rb → rb ≤ 1 → 0 ≤ rc → rc ≤ 1 →
        x1 ^ 2 + y1 ^ 2 = ra ^ 2 → x2 ^ 2 + y2 ^ 2 = rb ^ 2 → x3 ^ 2 + y3 ^ 2 = rc ^ 2 →
        la * x1 + lb * x2 + lc * x3 = 0 → la * y1 + lb * y2 + lc * y3 = 0 →
        la ≤ 509 / 1000 := by
      intro la lb lc ra rb rc x1 y1 x2 y2 x3 y3 hla hlb hlc hsum hra hrb_nn hrb hrc_nn hrc h1 h2 h3 hx hy
      have hsq : (la * ra) ^ 2 = (lb * x2 + lc * x3) ^ 2 + (lb * y2 + lc * y3) ^ 2 := by
        have h1' : la * x1 = -(lb * x2 + lc * x3) := by linarith
        have h2' : la * y1 = -(lb * y2 + lc * y3) := by linarith
        calc (la * ra) ^ 2 = la ^ 2 * (x1 ^ 2 + y1 ^ 2) := by rw [h1]; ring
          _ = (la * x1) ^ 2 + (la * y1) ^ 2 := by ring
          _ = (lb * x2 + lc * x3) ^ 2 + (lb * y2 + lc * y3) ^ 2 := by rw [h1', h2']; ring
      have hcs : x2 * x3 + y2 * y3 ≤ rb * rc := by
        have h1' : (x2 * x3 + y2 * y3) ^ 2 ≤ (rb * rc) ^ 2 := by
          have hid : (x2 ^ 2 + y2 ^ 2) * (x3 ^ 2 + y3 ^ 2) - (x2 * x3 + y2 * y3) ^ 2 = (x2 * y3 - y2 * x3) ^ 2 := by ring
          have hnn : 0 ≤ (x2 * y3 - y2 * x3) ^ 2 := sq_nonneg _
          rw [h2, h3] at hid
          linarith [show (rb * rc) ^ 2 = rb ^ 2 * rc ^ 2 by ring]
        have hrc_p : 0 ≤ rb * rc := mul_nonneg hrb_nn hrc_nn
        by_contra hlt; push Not at hlt
        have : (rb * rc) ^ 2 < (x2 * x3 + y2 * y3) ^ 2 := by
          rw [← sq_abs (rb * rc), ← sq_abs (x2 * x3 + y2 * y3), abs_of_nonneg hrc_p, abs_of_pos (lt_of_le_of_lt hrc_p hlt)]
          exact sq_lt_sq' (by linarith) hlt
        linarith
      have htri : (la * ra) ^ 2 ≤ (lb * rb + lc * rc) ^ 2 := by
        rw [hsq]
        have heq : (lb * x2 + lc * x3) ^ 2 + (lb * y2 + lc * y3) ^ 2 =
            lb ^ 2 * (x2 ^ 2 + y2 ^ 2) + lc ^ 2 * (x3 ^ 2 + y3 ^ 2) + 2 * lb * lc * (x2 * x3 + y2 * y3) := by ring
        rw [heq, h2, h3]
        have hmul : 2 * lb * lc * (x2 * x3 + y2 * y3) ≤ 2 * lb * lc * (rb * rc) :=
          mul_le_mul_of_nonneg_left hcs (by linarith [mul_pos hlb hlc])
        linarith [show (lb * rb + lc * rc) ^ 2 = lb ^ 2 * rb ^ 2 + lc ^ 2 * rc ^ 2 + 2 * lb * lc * (rb * rc) by ring]
      have hlin : la * ra ≤ lb * rb + lc * rc := by
        have hpos1 : 0 ≤ la * ra := mul_nonneg (le_of_lt hla) (by linarith)
        have hpos2 : 0 ≤ lb * rb + lc * rc := add_nonneg (mul_nonneg (le_of_lt hlb) hrb_nn) (mul_nonneg (le_of_lt hlc) hrc_nn)
        by_contra hlt; push Not at hlt
        have : (lb * rb + lc * rc) ^ 2 < (la * ra) ^ 2 := by
          rw [← sq_abs (lb * rb + lc * rc), ← sq_abs (la * ra), abs_of_nonneg hpos2, abs_of_nonneg hpos1]
          exact sq_lt_sq' (by linarith) hlt
        linarith
      have hsub1 : lb * rb ≤ lb := mul_le_of_le_one_right (le_of_lt hlb) hrb
      have hsub2 : lc * rc ≤ lc := mul_le_of_le_one_right (le_of_lt hlc) hrc
      have hsub3 : (968 / 1000 : ℝ) * la ≤ la * ra := by
        have := mul_le_mul_of_nonneg_left hra (le_of_lt hla); linarith
      linarith
    have hsq0 : (dot3 (P i0) E1) ^ 2 + (dot3 (P i0) E2) ^ 2 = r0 ^ 2 := by
      rw [hi0_E1, hi0_E2]
      calc (-r0 * Real.cos φ) ^ 2 + (r0 * Real.sin φ) ^ 2 = r0 ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
        _ = r0 ^ 2 := by rw [Real.sin_sq_add_cos_sq]; ring
    have hsq1 : (dot3 (P i1) E1) ^ 2 + (dot3 (P i1) E2) ^ 2 = r1 ^ 2 := by
      rw [hi1_E1, hi1_E2]
      calc (r1 * Real.sin d) ^ 2 + (r1 * Real.cos d) ^ 2 = r1 ^ 2 * (Real.sin d ^ 2 + Real.cos d ^ 2) := by ring
        _ = r1 ^ 2 := by rw [Real.sin_sq_add_cos_sq]; ring
    have hsq2 : (dot3 (P i2) E1) ^ 2 + (dot3 (P i2) E2) ^ 2 = r2 ^ 2 := by
      rw [hi2_E1, hi2_E2]
      calc (r2 * Real.sin d) ^ 2 + (-r2 * Real.cos d) ^ 2 = r2 ^ 2 * (Real.sin d ^ 2 + Real.cos d ^ 2) := by ring
        _ = r2 ^ 2 := by rw [Real.sin_sq_add_cos_sq]; ring
    have hl0_hi : l0 ≤ 509 / 1000 := hl_ub_of_bal l0 l1 l2 r0 r1 r2 _ _ _ _ _ _
      (div_pos hw0_pos hW_pos) (div_pos hw1_pos hW_pos) (div_pos hw2_pos hW_pos) hl_sum
      hr0_ge (le_of_lt hr1_pos) hr1_le1 (le_of_lt hr2_pos) hr2_le1 hsq0 hsq1 hsq2 hbal_E1 hbal_E2
    have hl1_hi : l1 ≤ 509 / 1000 := hl_ub_of_bal l1 l0 l2 r1 r0 r2 _ _ _ _ _ _
      (div_pos hw1_pos hW_pos) (div_pos hw0_pos hW_pos) (div_pos hw2_pos hW_pos) (by linarith)
      hr1_ge (le_of_lt hr0_pos) hr0_le1 (le_of_lt hr2_pos) hr2_le1 hsq1 hsq0 hsq2 (by linarith) (by linarith)
    have hl2_hi : l2 ≤ 509 / 1000 := hl_ub_of_bal l2 l0 l1 r2 r0 r1 _ _ _ _ _ _
      (div_pos hw2_pos hW_pos) (div_pos hw0_pos hW_pos) (div_pos hw1_pos hW_pos) (by linarith)
      hr2_ge (le_of_lt hr0_pos) hr0_le1 (le_of_lt hr1_pos) hr1_le1 hsq2 hsq0 hsq1 (by linarith) (by linarith)
    -- Entropy lower bound `H(l0, l1, l2) > log(541 / 200)`!
    have hH := entropy_box_gt hl0_lo hl0_hi hl1_lo hl1_hi hl2_lo hl2_hi hl_sum
    -- Weighted AM-GM (`log(x/M) ≤ x/M - 1`): `exp(k c·P0) + exp(k c·P1) + exp(k c·P2) ≥ exp(H(l0, l1, l2)) > 541 / 200`!
    set Sexp := Real.exp (k * dot3 c (P i0)) + Real.exp (k * dot3 c (P i1)) + Real.exp (k * dot3 c (P i2))
    have hSexp_pos : 0 < Sexp := by unfold Sexp; positivity
    have hgibbs : Real.exp (-(l0 * Real.log l0 + l1 * Real.log l1 + l2 * Real.log l2)) ≤ Sexp := by
      have hl0p : 0 < l0 := by linarith
      have hl1p : 0 < l1 := by linarith
      have hl2p : 0 < l2 := by linarith
      have hg0 := Real.log_le_sub_one_of_pos (div_pos (div_pos (Real.exp_pos (k * dot3 c (P i0))) hl0p) hSexp_pos)
      have hg1 := Real.log_le_sub_one_of_pos (div_pos (div_pos (Real.exp_pos (k * dot3 c (P i1))) hl1p) hSexp_pos)
      have hg2 := Real.log_le_sub_one_of_pos (div_pos (div_pos (Real.exp_pos (k * dot3 c (P i2))) hl2p) hSexp_pos)
      rw [Real.log_div (ne_of_gt (div_pos (Real.exp_pos _) hl0p)) (ne_of_gt hSexp_pos),
          Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hl0p), Real.log_exp] at hg0
      rw [Real.log_div (ne_of_gt (div_pos (Real.exp_pos _) hl1p)) (ne_of_gt hSexp_pos),
          Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hl1p), Real.log_exp] at hg1
      rw [Real.log_div (ne_of_gt (div_pos (Real.exp_pos _) hl2p)) (ne_of_gt hSexp_pos),
          Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hl2p), Real.log_exp] at hg2
      have hcomb := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hg0 (le_of_lt hl0p))
        (mul_le_mul_of_nonneg_left hg1 (le_of_lt hl1p))) (mul_le_mul_of_nonneg_left hg2 (le_of_lt hl2p))
      have hrhs0 : l0 * (Real.exp (k * dot3 c (P i0)) / l0 / Sexp - 1) +
          l1 * (Real.exp (k * dot3 c (P i1)) / l1 / Sexp - 1) +
          l2 * (Real.exp (k * dot3 c (P i2)) / l2 / Sexp - 1) = 0 := by
        have h1 : l0 * (Real.exp (k * dot3 c (P i0)) / l0 / Sexp) = Real.exp (k * dot3 c (P i0)) / Sexp := by
          field_simp [ne_of_gt hl0p, ne_of_gt hSexp_pos]
        have h2 : l1 * (Real.exp (k * dot3 c (P i1)) / l1 / Sexp) = Real.exp (k * dot3 c (P i1)) / Sexp := by
          field_simp [ne_of_gt hl1p, ne_of_gt hSexp_pos]
        have h3 : l2 * (Real.exp (k * dot3 c (P i2)) / l2 / Sexp) = Real.exp (k * dot3 c (P i2)) / Sexp := by
          field_simp [ne_of_gt hl2p, ne_of_gt hSexp_pos]
        have h4 : (Real.exp (k * dot3 c (P i0)) + Real.exp (k * dot3 c (P i1)) + Real.exp (k * dot3 c (P i2))) / Sexp = 1 :=
          div_self (ne_of_gt hSexp_pos)
        rw [add_div, add_div] at h4
        calc l0 * (Real.exp (k * dot3 c (P i0)) / l0 / Sexp - 1) +
             l1 * (Real.exp (k * dot3 c (P i1)) / l1 / Sexp - 1) +
             l2 * (Real.exp (k * dot3 c (P i2)) / l2 / Sexp - 1)
            = l0 * (Real.exp (k * dot3 c (P i0)) / l0 / Sexp) +
              l1 * (Real.exp (k * dot3 c (P i1)) / l1 / Sexp) +
              l2 * (Real.exp (k * dot3 c (P i2)) / l2 / Sexp) - (l0 + l1 + l2) := by ring
          _ = 0 := by rw [h1, h2, h3, hl_sum]; linarith
      have hlhs_eq : l0 * (k * dot3 c (P i0) - Real.log l0 - Real.log Sexp) +
          l1 * (k * dot3 c (P i1) - Real.log l1 - Real.log Sexp) +
          l2 * (k * dot3 c (P i2) - Real.log l2 - Real.log Sexp) =
          k * (l0 * dot3 c (P i0) + l1 * dot3 c (P i1) + l2 * dot3 c (P i2)) -
          (l0 * Real.log l0 + l1 * Real.log l1 + l2 * Real.log l2) - (l0 + l1 + l2) * Real.log Sexp := by ring
      rw [hlhs_eq, hbal_c, mul_zero, zero_sub, hl_sum, one_mul, hrhs0] at hcomb
      have hlog_le : -(l0 * Real.log l0 + l1 * Real.log l1 + l2 * Real.log l2) ≤ Real.log Sexp := by linarith
      rw [← Real.exp_log hSexp_pos]; exact Real.exp_le_exp.mpr hlog_le
    -- Meanwhile the 6 interactions `{p0.1, p0.2} × {i0, i1, i2}` sum to `≥ 2 * Sexp`!
    have h6_ge : 2 * Sexp ≤ FkSphere k P := by
      have hpair2 : ∀ q : Fin 5, 2 * Real.exp (k * dot3 c (P q)) ≤
          Real.exp (k * dot3 (P p0.1) (P q)) + Real.exp (k * dot3 (P p0.2) (P q)) := by
        intro q
        have h1 : dot3 (P p0.1) (P q) = dot3 c (P q) + α * dot3 (P q) U := by
          rw [hA1_eq, dot3_add_left, dot3_smul_left α, dot3_comm U (P q)]
        have h2 : dot3 (P p0.2) (P q) = dot3 c (P q) - α * dot3 (P q) U := by
          rw [hA2_eq, dot3_sub_left, dot3_smul_left α, dot3_comm U (P q)]
        rw [h1, h2, mul_add, mul_sub, Real.exp_add, Real.exp_sub]
        set E := Real.exp (k * dot3 c (P q)); set T := Real.exp (k * (α * dot3 (P q) U))
        have hT : 0 < T := Real.exp_pos _
        have hE_nn : 0 ≤ E := le_of_lt (Real.exp_pos _)
        have hsum_ge : 2 ≤ T + T⁻¹ := by
          have hmul : (T + T⁻¹ - 2) * T = (T - 1) ^ 2 := by field_simp [ne_of_gt hT]; ring
          have hnn : 0 ≤ (T + T⁻¹ - 2) * T := by rw [hmul]; exact sq_nonneg (T - 1)
          have : 0 ≤ T + T⁻¹ - 2 := nonneg_of_mul_nonneg_left hnn hT
          linarith
        have hrhs : E * T + E / T = E * (T + T⁻¹) := by rw [div_eq_mul_inv]; ring
        rw [hrhs]
        calc 2 * E = E * 2 := by ring
          _ ≤ E * (T + T⁻¹) := mul_le_mul_of_nonneg_left hsum_ge hE_nn
      -- Sum `hpair2` over `{i0, i1, i2} = Rset` using the double-sum trick (same as Sec 4.1)!
      have hdbl : 2 * ∑ p ∈ pairs5, Real.exp (k * dot3 (P p.1) (P p.2)) =
          ∑ i : Fin 5, ∑ j : Fin 5, if i = j then (0 : ℝ) else Real.exp (k * dot3 (P i) (P j)) := by
        have hp : pairs5 = {(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)} := by decide
        rw [hp]
        simp only [Fin.sum_univ_five, ↓reduceIte, Fin.isValue, Fin.reduceEq, Finset.sum_insert,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, and_self, and_false, false_and,
          or_self, not_false_eq_true, Finset.sum_singleton, dot3_comm]
        ring
      set T3 : Finset (Fin 5) := {i0, i1, i2}
      have hT3_sub : ∀ q ∈ T3, q ≠ p0.1 ∧ q ≠ p0.2 := by
        intro q hq; simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · exact ⟨ha1a, ha1b⟩
        · exact ⟨ha2a, ha2b⟩
        · exact ⟨ha0a, ha0b⟩
      have hdisj : Disjoint ({p0.1, p0.2} : Finset (Fin 5)) T3 := by
        rw [Finset.disjoint_left]; intro x hx hxT
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (hT3_sub _ hxT).1 rfl
        · exact (hT3_sub _ hxT).2 rfl
      have hsum_rows : ∑ q ∈ T3, (Real.exp (k * dot3 (P p0.1) (P q)) + Real.exp (k * dot3 (P p0.2) (P q))) ≤
          ∑ i ∈ ({p0.1, p0.2} : Finset (Fin 5)), ∑ j : Fin 5, if i = j then (0 : ℝ) else Real.exp (k * dot3 (P i) (P j)) := by
        rw [Finset.sum_pair hp0_ne, Finset.sum_add_distrib]
        refine add_le_add ?_ ?_
        · refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T3)
            (fun j _ _ => by by_cases h : p0.1 = j <;> simp [h, le_of_lt (Real.exp_pos _)]))
          exact Finset.sum_le_sum fun q hq => by rw [if_neg (hT3_sub q hq).1.symm]
        · refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T3)
            (fun j _ _ => by by_cases h : p0.2 = j <;> simp [h, le_of_lt (Real.exp_pos _)]))
          exact Finset.sum_le_sum fun q hq => by rw [if_neg (hT3_sub q hq).2.symm]
      have hsum_cols : ∑ q ∈ T3, (Real.exp (k * dot3 (P p0.1) (P q)) + Real.exp (k * dot3 (P p0.2) (P q))) ≤
          ∑ i ∈ T3, ∑ j : Fin 5, if i = j then (0 : ℝ) else Real.exp (k * dot3 (P i) (P j)) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hsub : {p0.1, p0.2} ⊆ (Finset.univ : Finset (Fin 5)) := fun _ _ => Finset.mem_univ _
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun j : Fin 5 => if q = j then (0 : ℝ) else Real.exp (k * dot3 (P q) (P j))) hsub
          (fun j _ _ => by by_cases h : q = j <;> simp [h, le_of_lt (Real.exp_pos _)])
        rw [Finset.sum_pair hp0_ne, if_neg (hT3_sub q hq).1, if_neg (hT3_sub q hq).2,
            dot3_comm (P q) (P p0.1), dot3_comm (P q) (P p0.2)] at h1
        exact h1
      have hsplit : (∑ i ∈ ({p0.1, p0.2} : Finset (Fin 5)), ∑ j : Fin 5, if i = j then (0 : ℝ) else Real.exp (k * dot3 (P i) (P j))) +
          (∑ i ∈ T3, ∑ j : Fin 5, if i = j then (0 : ℝ) else Real.exp (k * dot3 (P i) (P j))) ≤
          ∑ i : Fin 5, ∑ j : Fin 5, if i = j then (0 : ℝ) else Real.exp (k * dot3 (P i) (P j)) := by
        rw [← Finset.sum_union hdisj]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => Finset.sum_nonneg fun j _ => by by_cases h : i = j <;> simp [h, le_of_lt (Real.exp_pos _)])
      have hT3_eval : ∑ q ∈ T3, (Real.exp (k * dot3 (P p0.1) (P q)) + Real.exp (k * dot3 (P p0.2) (P q))) ≥ 2 * Sexp := by
        have hne01 : i0 ≠ i1 := ha12
        have hne02 : i0 ≠ i2 := ha01.symm
        have hne12 : i1 ≠ i2 := ha02.symm
        unfold T3
        rw [Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_insert (by simp [hne12]), Finset.sum_singleton]
        unfold Sexp; linarith [hpair2 i0, hpair2 i1, hpair2 i2]
      linarith [sum_exp_le_FkSphere (k := k) (by linarith) hS hD]
    have hgt541 : (541 / 200 : ℝ) < Sexp := by
      have hexp := Real.exp_lt_exp.mpr hH
      rw [Real.exp_log (by norm_num)] at hexp
      exact lt_of_lt_of_le hexp hgibbs
    linarith
  have hsin_abs : |Real.sin d| < 20 / 100 := by
    rw [abs_lt]; refine ⟨?_, hsin_lt⟩
    have h1 : -(16 / 100 : ℝ) ≤ Real.sin d := by
      by_cases hdn : 0 ≤ d
      · linarith [Real.sin_nonneg_of_nonneg_of_le_pi hdn (by linarith [Real.pi_pos])]
      · push Not at hdn
        have hle : Real.sin (-d) ≤ -d := Real.sin_le (by linarith)
        rw [Real.sin_neg] at hle; linarith
    linarith
  exact ⟨i0, i1, i2, E1, E2, d, φ,
    ha12, ha01.symm, ha02.symm, ha1a, ha1b, ha2a, ha2b, ha0a, ha0b,
    hE1, hE2, hUE1, hUE2, hE1E2,
    ht_pos, ht_16, hα_ge,
    (hzr i0 ha1a ha1b).1, (hzr i1 ha2a ha2b).1, (hzr i2 ha0a ha0b).1,
    (hzr i0 ha1a ha1b).2, (hzr i1 ha2a ha2b).2, (hzr i2 ha0a ha0b).2,
    hi1_E1, hi1_E2, hi2_E1, hi2_E2, hi0_E1, hi0_E2,
    hd_lo, hd_hi, hsin_lt, hsin_abs, hcos_d_pos, hφ_abs⟩

end RieszContinuousS.HalfLine40Geom
