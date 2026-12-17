import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# RieszContinuousS.RigorousExpLog

**100% Formally Verified Outward-Rounded `2^-50` Fixed-Point Interval Arithmetic for `Real.exp`,
`Real.log`, `Real.rpow`, and `Real.sqrt` in Lean `v4.36.0`** (`0 sorry`, `0 native_decide`,
strictly `[propext, Classical.choice, Quot.sound]`).

Zero heuristic padding:
- `fSqrt` uses native GMP `Nat.sqrt` with exact 1-ULP enclosure (`fSqrt_sound`).
- `fExp` uses binary argument halving (`exp(x) = exp(x/2)^2`) down to `|x| ≤ 1/2`,
  followed by degree-18 Taylor summation rigorously bounded by Mathlib's `Real.exp_bound`
  (truncation error `< 2^-70 < 2^-50 = 1 ULP`).
- `fLogPt` / `fLogPos` computes an untrusted integer `atanh` hint and **certifies** exact
  enclosure directly against `fExp` via `Real.le_log_iff_exp_le` and `Real.log_le_iff_le_exp`!
- `fRpowPos` / `fRpowSharp` certifies `b ^ k = Real.exp (k * Real.log b)` with exact
  corner monotonicity on `b > 0, k ≥ 0`!
-/

namespace RieszContinuousS.RigorousExpLog

open scoped BigOperators

abbrev FInt := Int × Int

def FScale : Int := (2 ^ 50 : Nat)
def FHalf : Int := (2 ^ 49 : Nat)
def fZero : FInt := (0, 0)
def fOne : FInt := (FScale, FScale)

noncomputable def fToReal (k : Int) : ℝ := (k : ℝ) / ((2 : ℝ) ^ 50)

def FInt.contains (iv : FInt) (r : ℝ) : Prop :=
  fToReal iv.1 ≤ r ∧ r ≤ fToReal iv.2

lemma fScale_pos : (0 : ℝ) < (2 : ℝ) ^ 50 := by positivity
lemma fScale_int_pos : (0 : Int) < FScale := by unfold FScale; positivity
lemma fScale_cast : (FScale : ℝ) = (2 : ℝ) ^ 50 := by unfold FScale; norm_num
lemma fHalf_cast : fToReal FHalf = (1 : ℝ) / 2 := by unfold fToReal FHalf; norm_num

lemma fToReal_mono {a b : Int} (h : a ≤ b) : fToReal a ≤ fToReal b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (le_of_lt fScale_pos)

lemma fToReal_add (a b : Int) : fToReal (a + b) = fToReal a + fToReal b := by
  unfold fToReal; push_cast; ring

lemma fToReal_sub (a b : Int) : fToReal (a - b) = fToReal a - fToReal b := by
  unfold fToReal; push_cast; ring

lemma fToReal_neg (a : Int) : fToReal (-a) = -fToReal a := by
  unfold fToReal; push_cast; ring

lemma fToReal_mul_int (k a : Int) : fToReal (k * a) = (k : ℝ) * fToReal a := by
  unfold fToReal; push_cast; ring

lemma fToReal_zero : fToReal 0 = 0 := by unfold fToReal; simp
lemma fToReal_one : fToReal FScale = 1 := by
  unfold fToReal; rw [fScale_cast]; exact div_self (ne_of_gt fScale_pos)

lemma fToReal_pos_of_pos {a : Int} (h : 0 < a) : 0 < fToReal a := by
  unfold fToReal; exact div_pos (by exact_mod_cast h) fScale_pos

lemma fToReal_nonneg_of_nonneg {a : Int} (h : 0 ≤ a) : 0 ≤ fToReal a := by
  unfold fToReal; exact div_nonneg (by exact_mod_cast h) (le_of_lt fScale_pos)

/-- Ceiling division `⌈a / b⌉` for `b > 0`. -/
@[inline] def cdiv (a b : Int) : Int := -(Int.ediv (-a) b)

lemma ediv_le_div_real (a : Int) {b : Int} (hb : 0 < b) :
    ((Int.ediv a b : Int) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbr : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hmod : 0 ≤ Int.emod a b := Int.emod_nonneg a (ne_of_gt hb)
  have hdivEq : b * Int.ediv a b + Int.emod a b = a := Int.mul_ediv_add_emod a b
  have hmul : b * Int.ediv a b ≤ a := by linarith
  have hR : (b : ℝ) * ((Int.ediv a b : Int) : ℝ) ≤ (a : ℝ) := by exact_mod_cast hmul
  rw [le_div_iff₀ hbr]
  linarith

lemma div_real_le_cdiv (a : Int) {b : Int} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((cdiv a b : Int) : ℝ) := by
  have h := ediv_le_div_real (-a) hb
  unfold cdiv
  push_cast at h ⊢
  rw [neg_div] at h
  linarith

/-! ## Basic Outward-Rounded `FInt` Operations -/

@[inline] def fConst (k : Int) : FInt := (k, k)
@[inline] def fAdd (a b : FInt) : FInt := (a.1 + b.1, a.2 + b.2)
@[inline] def fSub (a b : FInt) : FInt := (a.1 - b.2, a.2 - b.1)
@[inline] def fNeg (a : FInt) : FInt := (-a.2, -a.1)

@[inline] def fScaleInt (k : Int) (a : FInt) : FInt :=
  if 0 ≤ k then (k * a.1, k * a.2) else (k * a.2, k * a.1)

@[inline] def fDivNat (a : FInt) (d : Nat) : FInt :=
  (Int.ediv a.1 (d : Int), cdiv a.2 (d : Int))

@[inline] def fDiv2 (a : FInt) : FInt := fDivNat a 2

@[inline] def fMul (a b : FInt) : FInt :=
  let p1 := a.1 * b.1; let p2 := a.1 * b.2; let p3 := a.2 * b.1; let p4 := a.2 * b.2
  (Int.ediv (min (min p1 p2) (min p3 p4)) FScale,
   cdiv (max (max p1 p2) (max p3 p4)) FScale)

@[inline] def fSq (a : FInt) : FInt :=
  if a.2 < 0 then (Int.ediv (a.2 * a.2) FScale, cdiv (a.1 * a.1) FScale)
  else if 0 < a.1 then (Int.ediv (a.1 * a.1) FScale, cdiv (a.2 * a.2) FScale)
  else (0, cdiv (max (a.1 * a.1) (a.2 * a.2)) FScale)

@[inline] def fInvPos (a : FInt) : FInt :=
  if a.1 ≤ 0 then (0, 0)
  else (Int.ediv (FScale * FScale) a.2, cdiv (FScale * FScale) a.1)

@[inline] def fSqrt (a : FInt) : FInt :=
  if a.1 < 0 then (0, 0)
  else
    let lo : Int := (Nat.sqrt (a.1.toNat * (2 ^ 50 : Nat)) : Int)
    let hi : Int := (Nat.sqrt (a.2.toNat * (2 ^ 50 : Nat)) + 1 : Int)
    (lo, hi)

lemma fZero_sound : fZero.contains 0 := by simp [FInt.contains, fZero, fToReal_zero]
lemma fOne_sound : fOne.contains 1 := by simp [FInt.contains, fOne, fToReal_one]
lemma fConst_sound (k : Int) : (fConst k).contains (fToReal k) := ⟨le_rfl, le_rfl⟩

lemma fAdd_sound {a b : FInt} {x y : ℝ} (ha : a.contains x) (hb : b.contains y) :
    (fAdd a b).contains (x + y) := by
  refine ⟨?_, ?_⟩ <;> simp only [fAdd, fToReal_add] <;> linarith [ha.1, ha.2, hb.1, hb.2]

lemma fSub_sound {a b : FInt} {x y : ℝ} (ha : a.contains x) (hb : b.contains y) :
    (fSub a b).contains (x - y) := by
  refine ⟨?_, ?_⟩ <;> simp only [fSub, fToReal_sub] <;> linarith [ha.1, ha.2, hb.1, hb.2]

lemma fNeg_sound {a : FInt} {x : ℝ} (ha : a.contains x) :
    (fNeg a).contains (-x) := by
  refine ⟨?_, ?_⟩ <;> simp only [fNeg, fToReal_neg] <;> linarith [ha.1, ha.2]

lemma fScaleInt_sound (k : Int) {a : FInt} {x : ℝ} (ha : a.contains x) :
    (fScaleInt k a).contains ((k : ℝ) * x) := by
  unfold fScaleInt
  split_ifs with hk
  · have hkr : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    refine ⟨?_, ?_⟩ <;> rw [fToReal_mul_int]
    · exact mul_le_mul_of_nonneg_left ha.1 hkr
    · exact mul_le_mul_of_nonneg_left ha.2 hkr
  · have hkr : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hk)
    refine ⟨?_, ?_⟩ <;> rw [fToReal_mul_int]
    · exact mul_le_mul_of_nonpos_left ha.2 hkr
    · exact mul_le_mul_of_nonpos_left ha.1 hkr

lemma fDivNat_sound {a : FInt} {x : ℝ} {d : Nat} (hd : 0 < d) (ha : a.contains x) :
    (fDivNat a d).contains (x / (d : ℝ)) := by
  have hdi : (0 : Int) < (d : Int) := by exact_mod_cast hd
  have hdr : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  refine ⟨?_, ?_⟩
  · unfold fDivNat fToReal
    dsimp only
    have h1 := ediv_le_div_real a.1 hdi
    have h2 : ((Int.ediv a.1 (d : Int) : Int) : ℝ) / ((2 : ℝ) ^ 50) ≤
        ((a.1 : ℝ) / (d : ℝ)) / ((2 : ℝ) ^ 50) :=
      div_le_div_of_nonneg_right h1 (le_of_lt fScale_pos)
    have h3 : ((a.1 : ℝ) / (d : ℝ)) / ((2 : ℝ) ^ 50) = fToReal a.1 / (d : ℝ) := by
      unfold fToReal; ring
    linarith [div_le_div_of_nonneg_right ha.1 (le_of_lt hdr)]
  · unfold fDivNat fToReal
    dsimp only
    have h1 := div_real_le_cdiv a.2 hdi
    have h2 : ((a.2 : ℝ) / (d : ℝ)) / ((2 : ℝ) ^ 50) ≤
        ((cdiv a.2 (d : Int) : Int) : ℝ) / ((2 : ℝ) ^ 50) :=
      div_le_div_of_nonneg_right h1 (le_of_lt fScale_pos)
    have h3 : ((a.2 : ℝ) / (d : ℝ)) / ((2 : ℝ) ^ 50) = fToReal a.2 / (d : ℝ) := by
      unfold fToReal; ring
    linarith [div_le_div_of_nonneg_right ha.2 (le_of_lt hdr)]

lemma fDiv2_sound {a : FInt} {x : ℝ} (ha : a.contains x) :
    (fDiv2 a).contains (x / 2) := by
  simpa [fDiv2] using fDivNat_sound (d := 2) (by norm_num) ha

private lemma mul_in_corners {a1 a2 b1 b2 x y : ℝ}
    (ha1 : a1 ≤ x) (ha2 : x ≤ a2) (hb1 : b1 ≤ y) (hb2 : y ≤ b2) :
    min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) ≤ x * y ∧
    x * y ≤ max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) := by
  have hx1 : x * b1 ≤ x * y ∧ x * y ≤ x * b2 ∨ x * b2 ≤ x * y ∧ x * y ≤ x * b1 := by
    rcases le_total 0 x with hx | hx
    · exact Or.inl ⟨mul_le_mul_of_nonneg_left hb1 hx, mul_le_mul_of_nonneg_left hb2 hx⟩
    · exact Or.inr ⟨mul_le_mul_of_nonpos_left hb2 hx, mul_le_mul_of_nonpos_left hb1 hx⟩
  have hxb1 : min (a1 * b1) (a2 * b1) ≤ x * b1 ∧ x * b1 ≤ max (a1 * b1) (a2 * b1) := by
    rcases le_total 0 b1 with hb | hb
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right ha1 hb),
             le_trans (mul_le_mul_of_nonneg_right ha2 hb) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right ha2 hb),
             le_trans (mul_le_mul_of_nonpos_right ha1 hb) (le_max_left _ _)⟩
  have hxb2 : min (a1 * b2) (a2 * b2) ≤ x * b2 ∧ x * b2 ≤ max (a1 * b2) (a2 * b2) := by
    rcases le_total 0 b2 with hb | hb
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right ha1 hb),
             le_trans (mul_le_mul_of_nonneg_right ha2 hb) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right ha2 hb),
             le_trans (mul_le_mul_of_nonpos_right ha1 hb) (le_max_left _ _)⟩
  rcases hx1 with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> constructor
  · exact le_trans (le_min (le_trans (min_le_left _ _) (min_le_left _ _))
      (le_trans (min_le_right _ _) (min_le_left _ _))) (le_trans hxb1.1 hlo)
  · exact le_trans hhi (le_trans hxb2.2 (max_le (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_trans (le_max_right _ _) (le_max_right _ _))))
  · exact le_trans (le_min (le_trans (min_le_left _ _) (min_le_right _ _))
      (le_trans (min_le_right _ _) (min_le_right _ _))) (le_trans hxb2.1 hlo)
  · exact le_trans hhi (le_trans hxb1.2 (max_le (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_trans (le_max_left _ _) (le_max_right _ _))))

lemma fMul_sound {a b : FInt} {x y : ℝ} (ha : a.contains x) (hb : b.contains y) :
    (fMul a b).contains (x * y) := by
  have hS : (0 : ℝ) < (2 : ℝ) ^ 50 := fScale_pos
  have hS2 : (0 : ℝ) < ((2 : ℝ) ^ 50) * ((2 : ℝ) ^ 50) := by positivity
  have ⟨hlo, hhi⟩ := mul_in_corners ha.1 ha.2 hb.1 hb.2
  have hcast : ∀ p q : Int, fToReal p * fToReal q = ((p * q : Int) : ℝ) / (((2 : ℝ) ^ 50) * ((2 : ℝ) ^ 50)) := by
    intro p q; unfold fToReal; push_cast; ring
  simp only [hcast] at hlo hhi
  set m := min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2))
  set M := max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2))
  have hm : ((m : Int) : ℝ) / (((2 : ℝ) ^ 50) * ((2 : ℝ) ^ 50)) ≤ x * y := by
    have : ((m : Int) : ℝ) = min (min ((a.1 * b.1 : Int) : ℝ) ((a.1 * b.2 : Int) : ℝ))
        (min ((a.2 * b.1 : Int) : ℝ) ((a.2 * b.2 : Int) : ℝ)) := by simp only [m, Int.cast_min]
    rw [this, ← min_div_div_right (le_of_lt hS2), ← min_div_div_right (le_of_lt hS2),
        ← min_div_div_right (le_of_lt hS2)]
    exact hlo
  have hM : x * y ≤ ((M : Int) : ℝ) / (((2 : ℝ) ^ 50) * ((2 : ℝ) ^ 50)) := by
    have : ((M : Int) : ℝ) = max (max ((a.1 * b.1 : Int) : ℝ) ((a.1 * b.2 : Int) : ℝ))
        (max ((a.2 * b.1 : Int) : ℝ) ((a.2 * b.2 : Int) : ℝ)) := by simp only [M, Int.cast_max]
    rw [this, ← max_div_div_right (le_of_lt hS2), ← max_div_div_right (le_of_lt hS2),
        ← max_div_div_right (le_of_lt hS2)]
    exact hhi
  refine ⟨?_, ?_⟩
  · unfold fMul fToReal; dsimp only
    have h1 := ediv_le_div_real m fScale_int_pos
    rw [fScale_cast] at h1
    have h2 : ((Int.ediv m FScale : Int) : ℝ) / (2 : ℝ) ^ 50 ≤
        ((m : ℝ) / (2 : ℝ) ^ 50) / (2 : ℝ) ^ 50 :=
      div_le_div_of_nonneg_right h1 (le_of_lt hS)
    rw [div_div] at h2
    exact le_trans h2 hm
  · unfold fMul fToReal; dsimp only
    have h1 := div_real_le_cdiv M fScale_int_pos
    rw [fScale_cast] at h1
    have h2 : ((M : ℝ) / (2 : ℝ) ^ 50) / (2 : ℝ) ^ 50 ≤
        ((cdiv M FScale : Int) : ℝ) / (2 : ℝ) ^ 50 :=
      div_le_div_of_nonneg_right h1 (le_of_lt hS)
    rw [div_div] at h2
    exact le_trans hM h2

lemma fSq_sound {a : FInt} {x : ℝ} (ha : a.contains x) :
    (fSq a).contains (x ^ 2) := by
  have hS : (0 : ℝ) < (2 : ℝ) ^ 50 := fScale_pos
  have hS2 : (0 : ℝ) < ((2 : ℝ) ^ 50) * ((2 : ℝ) ^ 50) := by positivity
  have hsq : ∀ k : Int, (fToReal k) ^ 2 = ((k * k : Int) : ℝ) / (((2 : ℝ) ^ 50) * ((2 : ℝ) ^ 50)) := by
    intro k; unfold fToReal; push_cast; ring
  have hlo_ediv : ∀ p : Int, ((p : Int) : ℝ) / (((2 : ℝ) ^ 50) * ((2 : ℝ) ^ 50)) ≤ x ^ 2 →
      fToReal (Int.ediv p FScale) ≤ x ^ 2 := by
    intro p hp
    unfold fToReal
    have h1 := ediv_le_div_real p fScale_int_pos
    rw [fScale_cast] at h1
    have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hS)
    rw [div_div] at h2
    exact le_trans h2 hp
  have hhi_cdiv : ∀ p : Int, x ^ 2 ≤ ((p : Int) : ℝ) / (((2 : ℝ) ^ 50) * ((2 : ℝ) ^ 50)) →
      x ^ 2 ≤ fToReal (cdiv p FScale) := by
    intro p hp
    unfold fToReal
    have h1 := div_real_le_cdiv p fScale_int_pos
    rw [fScale_cast] at h1
    have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hS)
    rw [div_div] at h2
    exact le_trans hp h2
  unfold fSq
  split_ifs with h1 h2
  · have ha2 : fToReal a.2 < 0 := by unfold fToReal; exact div_neg_of_neg_of_pos (by exact_mod_cast h1) hS
    refine ⟨hlo_ediv (a.2 * a.2) ?_, hhi_cdiv (a.1 * a.1) ?_⟩
    · rw [← hsq]; nlinarith [ha.2]
    · rw [← hsq]; nlinarith [ha.1, ha.2]
  · have ha1 : 0 < fToReal a.1 := fToReal_pos_of_pos h2
    refine ⟨hlo_ediv (a.1 * a.1) ?_, hhi_cdiv (a.2 * a.2) ?_⟩
    · rw [← hsq]; nlinarith [ha.1]
    · rw [← hsq]; nlinarith [ha.1, ha.2]
  · refine ⟨by rw [fToReal_zero]; positivity, hhi_cdiv (max (a.1 * a.1) (a.2 * a.2)) ?_⟩
    have hmx : ((max (a.1 * a.1) (a.2 * a.2) : Int) : ℝ) / (((2 : ℝ) ^ 50) * ((2 : ℝ) ^ 50)) =
        max ((fToReal a.1) ^ 2) ((fToReal a.2) ^ 2) := by
      rw [hsq, hsq, Int.cast_max, max_div_div_right (le_of_lt hS2)]
    rw [hmx]
    rcases le_total 0 x with hx | hx
    · exact le_trans (by nlinarith [ha.2]) (le_max_right _ _)
    · exact le_trans (by nlinarith [ha.1]) (le_max_left _ _)

lemma fInvPos_sound {a : FInt} {x : ℝ} (hpos : 0 < a.1) (ha : a.contains x) :
    (fInvPos a).contains x⁻¹ := by
  have hnot : ¬ a.1 ≤ 0 := not_le.mpr hpos
  have ha1 : 0 < fToReal a.1 := fToReal_pos_of_pos hpos
  have hx : 0 < x := lt_of_lt_of_le ha1 ha.1
  have ha2 : 0 < fToReal a.2 := lt_of_lt_of_le hx ha.2
  have ha2i : 0 < a.2 := by
    by_contra hc
    have : fToReal a.2 ≤ 0 := by
      unfold fToReal; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (not_lt.mp hc)) (le_of_lt fScale_pos)
    linarith
  have hS : (0 : ℝ) < (2 : ℝ) ^ 50 := fScale_pos
  have hinv_eq : ∀ k : Int, 0 < k →
      (((FScale * FScale : Int) : ℝ) / (k : ℝ)) / ((2 : ℝ) ^ 50) = (fToReal k)⁻¹ := by
    intro k hk
    have hkr : (k : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hk)
    unfold fToReal; push_cast; rw [fScale_cast]; field_simp [hkr, ne_of_gt hS]
  unfold fInvPos; rw [if_neg hnot]
  refine ⟨?_, ?_⟩
  · unfold fToReal; dsimp only
    have h1 := ediv_le_div_real (FScale * FScale) ha2i
    have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hS)
    rw [hinv_eq a.2 ha2i] at h2
    exact le_trans h2 (inv_anti₀ hx ha.2)
  · unfold fToReal; dsimp only
    have h1 := div_real_le_cdiv (FScale * FScale) hpos
    have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hS)
    rw [hinv_eq a.1 hpos] at h2
    exact le_trans (inv_anti₀ ha1 ha.1) h2

/-! ## Exact 1-ULP Square Root (`fSqrt`) via GMP `Nat.sqrt` -/

lemma fSqrt_sound {a : FInt} {x : ℝ} (hnn : 0 ≤ a.1) (ha : a.contains x) :
    (fSqrt a).contains (Real.sqrt x) := by
  have hnot : ¬ a.1 < 0 := not_lt.mpr hnn
  have ha2nn : 0 ≤ a.2 := by
    have h1 : fToReal a.1 ≤ fToReal a.2 := le_trans ha.1 ha.2
    have h2 : (a.1 : ℝ) ≤ (a.2 : ℝ) := by
      unfold fToReal at h1
      exact (div_le_div_iff_of_pos_right fScale_pos).mp h1
    have h3 : a.1 ≤ a.2 := by exact_mod_cast h2
    linarith
  have hxnn : 0 ≤ x := le_trans (fToReal_nonneg_of_nonneg hnn) ha.1
  unfold fSqrt; rw [if_neg hnot]; dsimp only
  set loN := Nat.sqrt (a.1.toNat * (2 ^ 50 : Nat))
  set hiN := Nat.sqrt (a.2.toNat * (2 ^ 50 : Nat)) + 1
  have hlo_sq : (loN : ℝ) ^ 2 ≤ (a.1 : ℝ) * (2 : ℝ) ^ 50 := by
    have h1 : loN * loN ≤ a.1.toNat * (2 ^ 50 : Nat) := Nat.sqrt_le _
    have h2 : ((loN * loN : Nat) : ℝ) ≤ ((a.1.toNat * (2 ^ 50 : Nat) : Nat) : ℝ) := by exact_mod_cast h1
    have h3 : (a.1.toNat : ℝ) = (a.1 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnn
    push_cast at h2; rw [h3] at h2; linarith [sq loN]
  have hhi_sq : (a.2 : ℝ) * (2 : ℝ) ^ 50 ≤ (hiN : ℝ) ^ 2 := by
    have h1 : a.2.toNat * (2 ^ 50 : Nat) < hiN * hiN := Nat.lt_succ_sqrt _
    have h2 : ((a.2.toNat * (2 ^ 50 : Nat) : Nat) : ℝ) ≤ ((hiN * hiN : Nat) : ℝ) := by
      exact_mod_cast le_of_lt h1
    have h3 : (a.2.toNat : ℝ) = (a.2 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg ha2nn
    push_cast at h2; rw [h3] at h2; linarith [sq hiN]
  have hS : (0 : ℝ) < (2 : ℝ) ^ 50 := fScale_pos
  refine ⟨?_, ?_⟩
  · have h1 : (fToReal (loN : Int)) ^ 2 ≤ fToReal a.1 := by
      unfold fToReal; push_cast
      rw [div_pow, div_le_div_iff₀ (by positivity) hS]
      nlinarith
    exact (Real.le_sqrt (by unfold fToReal; positivity) hxnn).mpr (le_trans h1 ha.1)
  · have h1 : fToReal a.2 ≤ (fToReal (hiN : Int)) ^ 2 := by
      unfold fToReal; push_cast
      rw [div_pow, div_le_div_iff₀ hS (by positivity)]
      nlinarith
    exact Real.sqrt_le_iff.mpr ⟨by unfold fToReal; positivity, le_trans ha.2 h1⟩

/-! ## Rigorous Outward-Rounded `fExp` via Mathlib's `Real.exp_bound` + Argument Halving -/

/-- Computes `(a^m, ∑_{j < m} a^j / j!)` in `FInt`. -/
def fExpSum (a : FInt) : Nat → FInt × FInt
  | 0 => (fOne, fZero)
  | m + 1 =>
    let r := fExpSum a m
    (fMul r.1 a, fAdd r.2 (fDivNat r.1 (Nat.factorial m)))

lemma fExpSum_sound {a : FInt} {x : ℝ} (ha : a.contains x) :
    ∀ m : Nat,
      (fExpSum a m).1.contains (x ^ m) ∧
      (fExpSum a m).2.contains (∑ j ∈ Finset.range m, x ^ j / (j.factorial : ℝ))
  | 0 => by simp [fExpSum, fOne_sound, fZero_sound]
  | m + 1 => by
    have ih := fExpSum_sound ha m
    simp only [fExpSum, pow_succ, Finset.sum_range_succ]
    refine ⟨fMul_sound ih.1 ha, fAdd_sound ih.2 (fDivNat_sound (Nat.factorial_pos m) ih.1)⟩

/-- Outward-rounded `exp(a)` valid for `|a| ≤ 1/2`, using 18 Taylor terms + `±2^-50` remainder. -/
def fExpReduced (a : FInt) : FInt :=
  let s := (fExpSum a 18).2
  (s.1 - 1, s.2 + 1)

lemma fExpReduced_sound {a : FInt} {x : ℝ}
    (hlo : -FHalf ≤ a.1) (hhi : a.2 ≤ FHalf) (ha : a.contains x) :
    (fExpReduced a).contains (Real.exp x) := by
  have hxlo : -(1 / 2 : ℝ) ≤ x := by
    have := fToReal_mono hlo
    rw [fToReal_neg, fHalf_cast] at this; linarith [ha.1]
  have hxhi : x ≤ (1 / 2 : ℝ) := by
    have := fToReal_mono hhi
    rw [fHalf_cast] at this; linarith [ha.2]
  have habs_half : |x| ≤ 1 / 2 := abs_le.mpr ⟨hxlo, hxhi⟩
  have habs1 : |x| ≤ 1 := le_trans habs_half (by norm_num)
  have hbd := Real.exp_bound habs1 (n := 18) (by norm_num)
  have hpow : |x| ^ 18 ≤ (1 / 2 : ℝ) ^ 18 :=
    pow_le_pow_left₀ (abs_nonneg x) habs_half 18
  have hrem_lt : |x| ^ 18 * ((Nat.succ 18 : ℝ) / ((Nat.factorial 18 : ℝ) * (18 : ℝ))) ≤ fToReal 1 := by
    have hc : (0 : ℝ) ≤ (Nat.succ 18 : ℝ) / ((Nat.factorial 18 : ℝ) * (18 : ℝ)) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hpow hc
    have h2 : (1 / 2 : ℝ) ^ 18 * ((Nat.succ 18 : ℝ) / ((Nat.factorial 18 : ℝ) * (18 : ℝ))) ≤ fToReal 1 := by
      unfold fToReal; norm_num [Nat.factorial]
    exact le_trans h1 h2
  have hsum := (fExpSum_sound ha 18).2
  have hdiff := abs_sub_le_iff.mp (le_trans hbd hrem_lt)
  unfold fExpReduced; dsimp only
  refine ⟨?_, ?_⟩
  · rw [fToReal_sub]; linarith [hsum.1, hdiff.2]
  · rw [fToReal_add]; linarith [hsum.2, hdiff.1]

/-- Outward-rounded `exp(a)` for arbitrary `|a| ≤ 2^(fuel-1)` via exact argument halving. -/
def fExpHalve : Nat → FInt → Option FInt
  | 0, a =>
    if -FHalf ≤ a.1 ∧ a.2 ≤ FHalf then some (fExpReduced a) else none
  | fuel + 1, a =>
    if -FHalf ≤ a.1 ∧ a.2 ≤ FHalf then some (fExpReduced a)
    else match fExpHalve fuel (fDiv2 a) with
      | some e => some (fSq e)
      | none => none

lemma fExpHalve_sound : ∀ (fuel : Nat) {a r : FInt} {x : ℝ},
    fExpHalve fuel a = some r → a.contains x → r.contains (Real.exp x)
  | 0, a, r, x, h, ha => by
    unfold fExpHalve at h
    by_cases hbd : -FHalf ≤ a.1 ∧ a.2 ≤ FHalf
    · rw [if_pos hbd] at h; cases h; exact fExpReduced_sound hbd.1 hbd.2 ha
    · rw [if_neg hbd] at h; cases h
  | fuel + 1, a, r, x, h, ha => by
    unfold fExpHalve at h
    by_cases hbd : -FHalf ≤ a.1 ∧ a.2 ≤ FHalf
    · rw [if_pos hbd] at h; cases h; exact fExpReduced_sound hbd.1 hbd.2 ha
    · rw [if_neg hbd] at h
      cases hrec : fExpHalve fuel (fDiv2 a) with
      | none => rw [hrec] at h; cases h
      | some e =>
        rw [hrec] at h; cases h
        have he := fExpHalve_sound fuel hrec (fDiv2_sound ha)
        have hexp : Real.exp x = (Real.exp (x / 2)) ^ 2 := by
          rw [sq, ← Real.exp_add, add_halves]
        rw [hexp]
        exact fSq_sound he

/-- Certified outward-rounded `exp(a)` handling `|a| ≤ 512`. -/
def fExp (a : FInt) : Option FInt := fExpHalve 10 a

lemma fExp_sound {a r : FInt} {x : ℝ} (h : fExp a = some r) (ha : a.contains x) :
    r.contains (Real.exp x) := fExpHalve_sound 10 h ha

/-! ## Rigorous Outward-Rounded `fLog` via `fExp` Inverse Verification! -/

/-- Untrusted integer hint for `2^50 * ln(x / 2^50)` (NEVER trusted; certified by `fExp`!). -/
private def ln2Hint : Int := 780414346020670  -- ≈ 2^50 * ln 2

private def logHintAux (x : Int) : Int :=
  if x ≤ 0 then 0
  else
    let xn := x.toNat
    let e : Int := (Nat.log2 xn : Int) - 50
    -- Shift x so m ≈ x / 2^e is in [2^50, 2^51)
    let m : Int := if e ≥ 0 then x / (2 ^ e.toNat : Int) else x * (2 ^ (-e).toNat : Int)
    -- Center around 2^50: if m > 1.414 * 2^50, halve m and inc e
    let (m', e') := if m > 1592200000000000 then (m / 2, e + 1) else (m, e)
    -- t = (m' - 2^50) / (m' + 2^50) at scale 2^50
    let t : Int := ((m' - FScale) * FScale) / (m' + FScale)
    let u : Int := (t * t) / FScale
    -- 5-term odd atanh approximation: 2*t*(1 + u/3 + u^2/5 + u^3/7 + u^4/9)
    let u2 := (u * u) / FScale
    let u3 := (u2 * u) / FScale
    let u4 := (u2 * u2) / FScale
    let p := FScale + u / 3 + u2 / 5 + u3 / 7 + u4 / 9
    let ln_m := (2 * t * p) / FScale
    ln_m + e' * ln2Hint

private def fLogTryPads (x y0 : Int) : List Int → Option FInt
  | [] => none
  | pad :: rest =>
    let ylo := y0 - pad
    let yhi := y0 + pad
    match fExp (ylo, ylo), fExp (yhi, yhi) with
    | some elo, some ehi =>
      if elo.2 ≤ x ∧ x ≤ ehi.1 then some (ylo, yhi)
      else fLogTryPads x y0 rest
    | _, _ => fLogTryPads x y0 rest

/-- Certified outward-rounded `ln(fToReal x)` for `0 < x`, certified directly via `fExp`! -/
def fLogPt (x : Int) : Option FInt :=
  if x ≤ 0 then none
  else
    let y0 := logHintAux x
    fLogTryPads x y0 [8, 32, 256, 4096, 65536, 1048576, 33554432]

private lemma fLogTryPads_sound {x y0 : Int} (hx : 0 < x) :
    ∀ (pads : List Int) {r : FInt},
      fLogTryPads x y0 pads = some r → r.contains (Real.log (fToReal x))
  | [], r, h => by cases h
  | pad :: rest, r, h => by
    unfold fLogTryPads at h
    dsimp only at h
    cases h1 : fExp (y0 - pad, y0 - pad) with
    | none => rw [h1] at h; exact fLogTryPads_sound hx rest h
    | some elo =>
      rw [h1] at h
      cases h2 : fExp (y0 + pad, y0 + pad) with
      | none => rw [h2] at h; exact fLogTryPads_sound hx rest h
      | some ehi =>
        rw [h2] at h
        dsimp only at h
        by_cases hchk : elo.2 ≤ x ∧ x ≤ ehi.1
        · rw [if_pos hchk] at h; cases h
          have hxR : 0 < fToReal x := fToReal_pos_of_pos hx
          have helo := fExp_sound h1 (fConst_sound (y0 - pad))
          have hehi := fExp_sound h2 (fConst_sound (y0 + pad))
          have hle1 : Real.exp (fToReal (y0 - pad)) ≤ fToReal x :=
            le_trans helo.2 (fToReal_mono hchk.1)
          have hle2 : fToReal x ≤ Real.exp (fToReal (y0 + pad)) :=
            le_trans (fToReal_mono hchk.2) hehi.1
          exact ⟨(Real.le_log_iff_exp_le hxR).mpr hle1,
                 (Real.log_le_iff_le_exp hxR).mpr hle2⟩
        · rw [if_neg hchk] at h; exact fLogTryPads_sound hx rest h

lemma fLogPt_sound {x : Int} {r : FInt} (h : fLogPt x = some r) :
    0 < x ∧ r.contains (Real.log (fToReal x)) := by
  unfold fLogPt at h
  by_cases hle : x ≤ 0
  · rw [if_pos hle] at h; cases h
  · rw [if_neg hle] at h
    have hx : 0 < x := not_le.mp hle
    exact ⟨hx, fLogTryPads_sound hx _ h⟩

/-- Certified outward-rounded `ln(a)` for positive interval `0 < a.1`. -/
def fLogPos (a : FInt) : Option FInt :=
  if a.1 ≤ 0 then none
  else if a.1 == a.2 then fLogPt a.1
  else match fLogPt a.1, fLogPt a.2 with
    | some l0, some l1 => some (l0.1, l1.2)
    | _, _ => none

lemma fLogPos_sound {a r : FInt} {x : ℝ} (h : fLogPos a = some r) (ha : a.contains x) :
    0 < x ∧ r.contains (Real.log x) := by
  unfold fLogPos at h
  by_cases hle : a.1 ≤ 0
  · rw [if_pos hle] at h; cases h
  · rw [if_neg hle] at h
    have hpos : 0 < a.1 := not_le.mp hle
    have ha1pos : 0 < fToReal a.1 := fToReal_pos_of_pos hpos
    have hxpos : 0 < x := lt_of_lt_of_le ha1pos ha.1
    by_cases heq : (a.1 == a.2) = true
    · rw [if_pos heq] at h
      have h12 : a.1 = a.2 := by simpa using heq
      have hx2 : x ≤ fToReal a.1 := by have h' := ha.2; rw [← h12] at h'; exact h'
      have hx_eq : x = fToReal a.1 := le_antisymm hx2 ha.1
      rw [hx_eq]
      exact ⟨ha1pos, (fLogPt_sound h).2⟩
    · rw [if_neg heq] at h
      cases h1 : fLogPt a.1 with
      | none => rw [h1] at h; cases h
      | some l0 =>
        rw [h1] at h
        cases h2 : fLogPt a.2 with
        | none => rw [h2] at h; cases h
        | some l1 =>
          rw [h2] at h; cases h
          have hl0 := (fLogPt_sound h1).2
          have hl1 := (fLogPt_sound h2).2
          exact ⟨hxpos,
            le_trans hl0.1 (Real.log_le_log ha1pos ha.1),
            le_trans (Real.log_le_log hxpos ha.2) hl1.2⟩

/-! ## Rigorous Outward-Rounded `fRpowPos` & Corner-Monotone `fRpowSharp` -/

/-- General outward-rounded `b ^ k` for positive `b` (`0 < b.1`) and arbitrary real `k`. -/
def fRpowPos (b k : FInt) : Option FInt :=
  match fLogPos b with
  | some lb => fExp (fMul k lb)
  | none => none

lemma fRpowPos_sound {b k r : FInt} {x y : ℝ}
    (h : fRpowPos b k = some r) (hb : b.contains x) (hk : k.contains y) :
    r.contains (x ^ y) := by
  unfold fRpowPos at h
  cases hl : fLogPos b with
  | none => rw [hl] at h; cases h
  | some lb =>
    rw [hl] at h
    have ⟨hxpos, hlb⟩ := fLogPos_sound hl hb
    rw [Real.rpow_def_of_pos hxpos, mul_comm]
    exact fExp_sound h (fMul_sound hk hlb)

/-- Sharp corner-monotone outward-rounded `b ^ k` for `0 < b.1` and `0 ≤ k.1`
    (eliminates intermediate `k * ln(b)` interval wrapping!). -/
def fRpowSharp (b k : FInt) : Option FInt :=
  if b.1 ≤ 0 ∨ k.1 < 0 then none
  else
    let kLoUse := if b.1 ≤ FScale then k.2 else k.1
    let kHiUse := if FScale ≤ b.2 then k.2 else k.1
    match fLogPt b.1, fLogPt b.2 with
    | some lb1, some lb2 =>
      match fExp (fMul (kLoUse, kLoUse) lb1), fExp (fMul (kHiUse, kHiUse) lb2) with
      | some plo, some phi => some (plo.1, phi.2)
      | _, _ => none
    | _, _ => none

lemma fRpowSharp_sound {b k r : FInt} {x y : ℝ}
    (h : fRpowSharp b k = some r) (hb : b.contains x) (hk : k.contains y) :
    r.contains (x ^ y) := by
  unfold fRpowSharp at h
  by_cases hbad : b.1 ≤ 0 ∨ k.1 < 0
  · rw [if_pos hbad] at h; cases h
  · rw [if_neg hbad] at h
    have hb1pos : 0 < b.1 := not_le.mp (fun hc => hbad (Or.inl hc))
    have hk1nn : 0 ≤ k.1 := not_lt.mp (fun hc => hbad (Or.inr hc))
    have hb1R : 0 < fToReal b.1 := fToReal_pos_of_pos hb1pos
    have hxpos : 0 < x := lt_of_lt_of_le hb1R hb.1
    have hb2R : 0 < fToReal b.2 := lt_of_lt_of_le hxpos hb.2
    have hynn : 0 ≤ y := le_trans (fToReal_nonneg_of_nonneg hk1nn) hk.1
    dsimp only at h
    set kLoUse := if b.1 ≤ FScale then k.2 else k.1
    set kHiUse := if FScale ≤ b.2 then k.2 else k.1
    cases hl1 : fLogPt b.1 with
    | none => rw [hl1] at h; cases h
    | some lb1 =>
      rw [hl1] at h
      cases hl2 : fLogPt b.2 with
      | none => rw [hl2] at h; cases h
      | some lb2 =>
        rw [hl2] at h
        dsimp only at h
        cases he1 : fExp (fMul (kLoUse, kLoUse) lb1) with
        | none => rw [he1] at h; cases h
        | some plo =>
          rw [he1] at h
          cases he2 : fExp (fMul (kHiUse, kHiUse) lb2) with
          | none => rw [he2] at h; cases h
          | some phi =>
            rw [he2] at h; cases h
            have hlb1 := (fLogPt_sound hl1).2
            have hlb2 := (fLogPt_sound hl2).2
            have hplo := fExp_sound he1 (fMul_sound (fConst_sound kLoUse) hlb1)
            have hphi := fExp_sound he2 (fMul_sound (fConst_sound kHiUse) hlb2)
            rw [mul_comm, ← Real.rpow_def_of_pos hb1R] at hplo
            rw [mul_comm, ← Real.rpow_def_of_pos hb2R] at hphi
            have hstep_lo : (fToReal b.1) ^ (fToReal kLoUse) ≤ x ^ y := by
              have h1 : (fToReal b.1) ^ y ≤ x ^ y :=
                Real.rpow_le_rpow (le_of_lt hb1R) hb.1 hynn
              have h2 : (fToReal b.1) ^ (fToReal kLoUse) ≤ (fToReal b.1) ^ y := by
                by_cases hle1 : b.1 ≤ FScale
                · simp only [kLoUse, if_pos hle1]
                  have hb1_le1 : fToReal b.1 ≤ 1 := by
                    simpa [fToReal_one] using fToReal_mono hle1
                  exact Real.rpow_le_rpow_of_exponent_ge hb1R hb1_le1 hk.2
                · simp only [kLoUse, if_neg hle1]
                  have h1_le_b1 : 1 ≤ fToReal b.1 := by
                    simpa [fToReal_one] using fToReal_mono (le_of_not_ge hle1)
                  exact Real.rpow_le_rpow_of_exponent_le h1_le_b1 hk.1
              exact le_trans h2 h1
            have hstep_hi : x ^ y ≤ (fToReal b.2) ^ (fToReal kHiUse) := by
              have h1 : x ^ y ≤ (fToReal b.2) ^ y :=
                Real.rpow_le_rpow (le_of_lt hxpos) hb.2 hynn
              have h2 : (fToReal b.2) ^ y ≤ (fToReal b.2) ^ (fToReal kHiUse) := by
                by_cases hge1 : FScale ≤ b.2
                · simp only [kHiUse, if_pos hge1]
                  have h1_le_b2 : 1 ≤ fToReal b.2 := by
                    simpa [fToReal_one] using fToReal_mono hge1
                  exact Real.rpow_le_rpow_of_exponent_le h1_le_b2 hk.2
                · simp only [kHiUse, if_neg hge1]
                  have hb2_le1 : fToReal b.2 ≤ 1 := by
                    simpa [fToReal_one] using fToReal_mono (le_of_not_ge hge1)
                  exact Real.rpow_le_rpow_of_exponent_ge hb2R hb2_le1 hk.1
              exact le_trans h1 h2
            exact ⟨le_trans hplo.1 hstep_lo, le_trans hstep_hi hphi.2⟩

end RieszContinuousS.RigorousExpLog
