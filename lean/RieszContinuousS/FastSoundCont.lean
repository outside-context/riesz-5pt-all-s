import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import RieszContinuousS.FastOpsCont
import RieszContinuousS.ContinuousEnergy
import RieszContinuousS.OuterCertProto
import RieszContinuousS.BenchOuter32

/-!
# RieszContinuousS.FastSoundCont

**100% Pure-Kernel Lean `v4.36.0` Soundness Proof for `FastOpsCont` & `BenchOuter32`**
(`0 sorry`, `0 native_decide`, strictly `[propext, Classical.choice, Quot.sound]`).

Proves that every pure-`Nat` GMP-native operation in `FastOpsCont.lean` is a mathematically
sound outward enclosure of the real-valued 5-point Riesz energy `FkStereo7 k v` and coordinate
gradient `gradFk_7 k v m` across continuous real exponents `k ∈ [7 + kLo/2^18, 7 + kHi/2^18]`:
1. `sqrt40Lo_sound`, `sqrt40Hi_sound`, `sqrt40Near1Lo_sound`, `sqrt40Near1Hi_sound`
   (unconditional 4-line proofs via `L = min(y, X/y)` and `U = max(y, X/y + 1)`!).
2. `pow7PlusLo_sound`, `pow7PlusHi_sound`, `nPowK_sound` (soundness of adaptive `m`-bit
   dyadic power `nPowK` for ALL `m ≤ 18`, including `m = 0` zero-sqrt and `m = 1` 1-sqrt!).
3. `fpUpper40_sound`: proves `∃ q ∈ (0, 1), FkStereo7 k (fpCP q) ≤ nToReal (fpUpper40 kLo kHi m)`.
4. `checkNatCont_sound`: proves `checkNatCont B kLo kHi m = true` implies EVERY `(k, v) ∈ kIv × B`
   is strictly beaten by a feasible Square Pyramid `fpCP q`!
5. `checkGrad1Cont_sound`: proves `checkGrad1Cont B kLo kHi coord m = true` implies EVERY
   `(k, v) ∈ kIv × B` has `gradFk_7 k v coord ≠ 0`!
6. `bench32_all_continuous_s_eliminated`: ties the `#kernel_rfl` receipt in `BenchOuter32`
   (`161ms` / `173ms` / `321ms` idle single-core for `m = 0, 1, 10` on all 32 real continuous-`s`
   outer leaves, `542×` faster than the `87.27s` `OuterCertProto` Taylor baseline) directly to
   real-valued elimination of all 32 continuous-`s` 8D boxes!
-/

namespace RieszContinuousS.FastSoundCont

open RieszContinuousS.FastOpsCont
open RieszContinuousS.ContinuousEnergy
open RieszContinuousS.OuterCertProto

/-! ## Section 1: Real Denotation of Pure-`Nat` `2^-40` Intervals -/

noncomputable def nToReal (n : Nat) : ℝ := (n : ℝ) / ((2 : ℝ) ^ 40)

noncomputable def zToReal (neg : Bool) (mag : Nat) : ℝ :=
  if neg then -nToReal mag else nToReal mag

def _root_.RieszContinuousS.FastOpsCont.NIv.contains (iv : NIv) (x : ℝ) : Prop :=
  nToReal iv.lo ≤ x ∧ x ≤ nToReal iv.hi

def _root_.RieszContinuousS.FastOpsCont.ZIv.contains (iv : ZIv) (x : ℝ) : Prop :=
  zToReal iv.ln iv.lm ≤ x ∧ x ≤ zToReal iv.hn iv.hm

def _root_.RieszContinuousS.FastOpsCont.Box40.contains (B : Box40) (v : Fin 7 → ℝ) : Prop :=
  B.b0.contains (v 0) ∧ B.b1.contains (v 1) ∧ B.b2.contains (v 2) ∧
  B.b3.contains (v 3) ∧ B.b4.contains (v 4) ∧ B.b5.contains (v 5) ∧ B.b6.contains (v 6)

def kIvContains (kLo kHi : Nat) (k : ℝ) : Prop :=
  7 + (kLo : ℝ) / ((2 : ℝ) ^ 18) ≤ k ∧ k ≤ 7 + (kHi : ℝ) / ((2 : ℝ) ^ 18)

lemma s40_pos : (0 : ℝ) < (2 : ℝ) ^ 40 := by positivity
lemma s40_cast : (S40 : ℝ) = (2 : ℝ) ^ 40 := by unfold S40; norm_num
lemma s80_cast : (S80 : ℝ) = ((2 : ℝ) ^ 40) * ((2 : ℝ) ^ 40) := by unfold S80; norm_num
lemma nToReal_nonneg (n : Nat) : 0 ≤ nToReal n := div_nonneg (Nat.cast_nonneg n) (le_of_lt s40_pos)
lemma nToReal_zero : nToReal 0 = 0 := by unfold nToReal; simp
lemma nToReal_S40 : nToReal S40 = 1 := by unfold nToReal; rw [s40_cast]; exact div_self (ne_of_gt s40_pos)
lemma nToReal_mono {a b : Nat} (h : a ≤ b) : nToReal a ≤ nToReal b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (le_of_lt s40_pos)
lemma nToReal_lt_mono {a b : Nat} (h : a < b) : nToReal a < nToReal b :=
  div_lt_div_of_pos_right (by exact_mod_cast h) s40_pos
lemma nToReal_add (a b : Nat) : nToReal (Nat.add a b) = nToReal a + nToReal b := by
  unfold nToReal; change ((a + b : Nat) : ℝ) / _ = _; push_cast; ring
lemma nToReal_mul_nat (k a : Nat) : nToReal (Nat.mul k a) = (k : ℝ) * nToReal a := by
  unfold nToReal; change ((k * a : Nat) : ℝ) / _ = _; push_cast; ring

private lemma nat_shr_eq (a b : Nat) : Nat.shiftRight a b = a / 2 ^ b :=
  Nat.shiftRight_eq_div_pow a b

private lemma nat_shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b :=
  Nat.shiftLeft_eq a b

private lemma nat_land_one (a : Nat) : Nat.land a 1 = a % 2 :=
  Nat.and_one_is_mod a

private lemma nat_lt_of_ble_false {a b : Nat} (h : ¬Nat.ble a b = true) : b < a := by
  have : ¬(a ≤ b) := fun hle => h (Nat.ble_eq.mpr hle)
  omega

private lemma nat_le_of_ble_true {a b : Nat} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.ble_eq.mp h

private lemma nat_mod_pow_succ (f m : Nat) : f % 2 ^ (m + 1) = ((f / 2 ^ m) % 2) * 2 ^ m + f % 2 ^ m := by
  have h1 := Nat.div_add_mod (f % 2 ^ (m + 1)) (2 ^ m)
  have h2 : (f % 2 ^ (m + 1)) % 2 ^ m = f % 2 ^ m := by
    rw [pow_succ]; exact Nat.mod_mul_right_mod f (2 ^ m) 2
  have h3 : (f % 2 ^ (m + 1)) / 2 ^ m = (f / 2 ^ m) % 2 := by
    rw [pow_succ, Nat.mod_mul_right_div_self]
  rw [h2, h3] at h1
  linarith

lemma shF_le (p : Nat) : ((shF p : Nat) : ℝ) ≤ (p : ℝ) / ((2 : ℝ) ^ 40) := by
  unfold shF
  rw [nat_shr_eq]
  have h : (p / 2 ^ 40) * 2 ^ 40 ≤ p := Nat.div_mul_le_self p (2 ^ 40)
  have hR : ((p / 2 ^ 40 : Nat) : ℝ) * ((2 : ℝ) ^ 40) ≤ (p : ℝ) := by exact_mod_cast h
  rwa [le_div_iff₀ s40_pos]

lemma le_shC (p : Nat) : (p : ℝ) / ((2 : ℝ) ^ 40) ≤ ((shC p : Nat) : ℝ) := by
  unfold shC S40M1
  rw [nat_shr_eq]
  have h : p ≤ ((p + (2 ^ 40 - 1)) / 2 ^ 40) * 2 ^ 40 := by
    have hmod := Nat.div_add_mod (p + (2 ^ 40 - 1)) (2 ^ 40)
    have hlt := Nat.mod_lt (p + (2 ^ 40 - 1)) (by positivity : 0 < 2 ^ 40)
    omega
  have hR : (p : ℝ) ≤ (((p + 1099511627775) / 2 ^ 40 : Nat) : ℝ) * ((2 : ℝ) ^ 40) := by
    have heq : 1099511627775 = 2 ^ 40 - 1 := by norm_num
    rw [heq]; exact_mod_cast h
  rwa [div_le_iff₀ s40_pos]

lemma nToReal_shF_mul (a b : Nat) : nToReal (shF (Nat.mul a b)) ≤ nToReal a * nToReal b := by
  unfold nToReal
  have h := shF_le (Nat.mul a b)
  have h2 := div_le_div_of_nonneg_right h (le_of_lt s40_pos)
  rw [div_div] at h2
  have heq : ((Nat.mul a b : Nat) : ℝ) / ((2 : ℝ) ^ 40 * (2 : ℝ) ^ 40) =
      (a : ℝ) / (2 : ℝ) ^ 40 * ((b : ℝ) / (2 : ℝ) ^ 40) := by
    change ((a * b : Nat) : ℝ) / _ = _; push_cast; ring
  rwa [heq] at h2

lemma mul_le_nToReal_shC (a b : Nat) : nToReal a * nToReal b ≤ nToReal (shC (Nat.mul a b)) := by
  unfold nToReal
  have h := le_shC (Nat.mul a b)
  have h2 := div_le_div_of_nonneg_right h (le_of_lt s40_pos)
  rw [div_div] at h2
  have heq : ((Nat.mul a b : Nat) : ℝ) / ((2 : ℝ) ^ 40 * (2 : ℝ) ^ 40) =
      (a : ℝ) / (2 : ℝ) ^ 40 * ((b : ℝ) / (2 : ℝ) ^ 40) := by
    change ((a * b : Nat) : ℝ) / _ = _; push_cast; ring
  rwa [heq] at h2

/-! ## Section 2: Unconditional 4-Line Soundness of GMP-Native Newton Square Root -/

private lemma nat_min_div_sq_le (X y : Nat) :
    (if Nat.ble y (Nat.div X y) then y else Nat.div X y) ^ 2 ≤ X := by
  have hmul : Nat.div X y * y ≤ X := Nat.div_mul_le_self X y
  split_ifs with h
  · have hle : y ≤ Nat.div X y := nat_le_of_ble_true h
    calc y ^ 2 = y * y := sq y
      _ ≤ Nat.div X y * y := Nat.mul_le_mul_right y hle
      _ ≤ X := hmul
  · have hgt : Nat.div X y < y := nat_lt_of_ble_false h
    calc (Nat.div X y) ^ 2 = Nat.div X y * Nat.div X y := sq _
      _ ≤ Nat.div X y * y := Nat.mul_le_mul_left _ (le_of_lt hgt)
      _ ≤ X := hmul

private lemma nat_le_max_div_succ_sq (X y : Nat) (hy : 0 < y) :
    X ≤ (if Nat.ble y (Nat.add (Nat.div X y) 1) then Nat.add (Nat.div X y) 1 else y) ^ 2 := by
  have hlt : X < (Nat.div X y + 1) * y := by
    have hmod : y * (X / y) + X % y = X := Nat.div_add_mod X y
    have hmlt : X % y < y := Nat.mod_lt X hy
    change X < (X / y + 1) * y; nlinarith
  have hleX : X ≤ (Nat.div X y + 1) * y := le_of_lt hlt
  split_ifs with h
  · have hle : y ≤ Nat.div X y + 1 := nat_le_of_ble_true h
    calc X ≤ (Nat.div X y + 1) * y := hleX
      _ ≤ (Nat.div X y + 1) * (Nat.div X y + 1) := Nat.mul_le_mul_left _ hle
      _ = (Nat.div X y + 1) ^ 2 := (sq _).symm
  · have hgt : Nat.div X y + 1 < y := nat_lt_of_ble_false h
    calc X ≤ (Nat.div X y + 1) * y := hleX
      _ ≤ y * y := Nat.mul_le_mul_right y (le_of_lt hgt)
      _ = y ^ 2 := (sq y).symm

private lemma newton_step_pos {X y : Nat} (hX : 0 < X) (hy : 0 < y) :
    0 < Nat.shiftRight (Nat.add y (Nat.div X y)) 1 := by
  rw [nat_shr_eq, pow_one]
  change 0 < (y + X / y) / 2
  by_cases h1 : y = 1
  · subst h1; simp only [Nat.div_one]; omega
  · have h2 : 2 ≤ y := by omega
    have hle : y ≤ y + X / y := Nat.le_add_right y (X / y)
    omega

private lemma newton_lo_toReal (x y : Nat) :
    nToReal (if Nat.ble y (Nat.div (Nat.shiftLeft x 40) y) then y else Nat.div (Nat.shiftLeft x 40) y)
      ≤ Real.sqrt (nToReal x) := by
  set lo := if Nat.ble y (Nat.div (Nat.shiftLeft x 40) y) then y else Nat.div (Nat.shiftLeft x 40) y
  have hsq : lo ^ 2 ≤ Nat.shiftLeft x 40 := nat_min_div_sq_le (Nat.shiftLeft x 40) y
  rw [nat_shl_eq] at hsq
  have hR : (lo : ℝ) ^ 2 ≤ (x : ℝ) * (2 : ℝ) ^ 40 := by exact_mod_cast hsq
  have hdiv : (nToReal lo) ^ 2 ≤ nToReal x := by
    unfold nToReal; rw [div_pow, div_le_div_iff₀ (by positivity) s40_pos]; nlinarith
  exact (Real.le_sqrt (nToReal_nonneg lo) (nToReal_nonneg x)).mpr hdiv

private lemma newton_hi_toReal (x y : Nat) (hy : 0 < y) :
    Real.sqrt (nToReal x) ≤
      nToReal (if Nat.ble y (Nat.add (Nat.div (Nat.shiftLeft x 40) y) 1)
               then Nat.add (Nat.div (Nat.shiftLeft x 40) y) 1 else y) := by
  set hi := if Nat.ble y (Nat.add (Nat.div (Nat.shiftLeft x 40) y) 1)
            then Nat.add (Nat.div (Nat.shiftLeft x 40) y) 1 else y
  have hsq : Nat.shiftLeft x 40 ≤ hi ^ 2 := nat_le_max_div_succ_sq (Nat.shiftLeft x 40) y hy
  rw [nat_shl_eq] at hsq
  have hR : (x : ℝ) * (2 : ℝ) ^ 40 ≤ (hi : ℝ) ^ 2 := by exact_mod_cast hsq
  have hdiv : nToReal x ≤ (nToReal hi) ^ 2 := by
    unfold nToReal; rw [div_pow, div_le_div_iff₀ s40_pos (by positivity)]; nlinarith
  exact Real.sqrt_le_iff.mpr ⟨nToReal_nonneg hi, hdiv⟩

lemma sqrt40Lo_sound (x : Nat) : nToReal (sqrt40Lo x) ≤ Real.sqrt (nToReal x) := by
  unfold sqrt40Lo
  by_cases hx : Nat.beq x 0 = true
  · rw [ite_eq_left hx, nToReal_zero]; exact Real.sqrt_nonneg _
  · rw [ite_eq_right hx]; exact newton_lo_toReal x _

lemma sqrt40Hi_sound (x : Nat) : Real.sqrt (nToReal x) ≤ nToReal (sqrt40Hi x) := by
  unfold sqrt40Hi
  by_cases hx : Nat.beq x 0 = true
  · rw [ite_eq_left hx]
    have hx0 : x = 0 := by simpa using hx
    subst hx0; simp [nToReal_zero]
  · rw [ite_eq_right hx]
    have hxpos : 0 < x := Nat.pos_of_ne_zero (by simpa using hx)
    have hX : 0 < Nat.shiftLeft x 40 := by rw [nat_shl_eq]; positivity
    have hy0 : 0 < Nat.add (Nat.shiftRight (Nat.add x S40) 1) 1 := Nat.succ_pos _
    exact newton_hi_toReal x _ (newton_step_pos hX (newton_step_pos hX (newton_step_pos hX hy0)))

lemma sqrt40Near1Lo_sound (x : Nat) : nToReal (sqrt40Near1Lo x) ≤ Real.sqrt (nToReal x) := by
  unfold sqrt40Near1Lo
  by_cases hx : Nat.beq x 0 = true
  · rw [ite_eq_left hx, nToReal_zero]; exact Real.sqrt_nonneg _
  · rw [ite_eq_right hx]; exact newton_lo_toReal x _

lemma sqrt40Near1Hi_sound (x : Nat) : Real.sqrt (nToReal x) ≤ nToReal (sqrt40Near1Hi x) := by
  unfold sqrt40Near1Hi
  by_cases hx : Nat.beq x 0 = true
  · rw [ite_eq_left hx]
    have hx0 : x = 0 := by simpa using hx
    subst hx0; simp [nToReal_zero]
  · rw [ite_eq_right hx]
    have hxpos : 0 < x := Nat.pos_of_ne_zero (by simpa using hx)
    have hX : 0 < Nat.shiftLeft x 40 := by rw [nat_shl_eq]; positivity
    have hy0 : 0 < Nat.add (Nat.shiftRight (Nat.add x S40) 1) 1 := Nat.succ_pos _
    exact newton_hi_toReal x _ (newton_step_pos hX hy0)

/-! ## Section 3: Soundness of Adaptive `m`-Bit Dyadic Power `nPowK` -/

lemma sqrtChainLo_sound : ∀ (m f s acc : Nat) {rs racc : ℝ},
    0 ≤ rs → 0 ≤ racc → nToReal s ≤ rs → nToReal acc ≤ racc →
    nToReal (sqrtChainLo m f s acc) ≤ racc * rs ^ (((f % 2 ^ m : Nat) : ℝ) / ((2 : ℝ) ^ m))
  | 0, f, s, acc, rs, racc, _, _, _, hacc => by
    simp only [sqrtChainLo, pow_zero, Nat.mod_one, Nat.cast_zero, zero_div, Real.rpow_zero, mul_one]
    exact hacc
  | m + 1, f, s, acc, rs, racc, hrs, hracc, hs, hacc => by
    unfold sqrtChainLo
    dsimp only
    have hs'_le : nToReal (sqrt40Near1Lo s) ≤ Real.sqrt rs :=
      le_trans (sqrt40Near1Lo_sound s) (Real.sqrt_le_sqrt hs)
    set bit := Nat.land (Nat.shiftRight f m) 1
    have hbit_eq : bit = (f / 2 ^ m) % 2 := by
      unfold bit; rw [nat_land_one, nat_shr_eq]
    have hmod_decomp : f % 2 ^ (m + 1) = ((f / 2 ^ m) % 2) * 2 ^ m + f % 2 ^ m :=
      nat_mod_pow_succ f m
    have hexp_split : (((f % 2 ^ (m + 1) : Nat) : ℝ) / ((2 : ℝ) ^ (m + 1))) =
        (((f / 2 ^ m) % 2 : Nat) : ℝ) / 2 + (((f % 2 ^ m : Nat) : ℝ) / ((2 : ℝ) ^ m)) / 2 := by
      rw [hmod_decomp]; push_cast; rw [pow_succ]; field_simp
    have hsqrt_rpow : (Real.sqrt rs) ^ (((f % 2 ^ m : Nat) : ℝ) / ((2 : ℝ) ^ m)) =
        rs ^ ((((f % 2 ^ m : Nat) : ℝ) / ((2 : ℝ) ^ m)) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hrs]; congr 1; ring
    by_cases h1 : Nat.beq bit 1 = true
    · rw [ite_eq_left h1]
      have hbit1 : (f / 2 ^ m) % 2 = 1 := by
        have : bit = 1 := by simpa using h1
        omega
      have hacc'_le : nToReal (shF (Nat.mul acc (sqrt40Near1Lo s))) ≤ racc * Real.sqrt rs :=
        le_trans (nToReal_shF_mul acc _) (mul_le_mul hacc hs'_le (nToReal_nonneg _) hracc)
      have ih := sqrtChainLo_sound m f (sqrt40Near1Lo s) (shF (Nat.mul acc (sqrt40Near1Lo s)))
        (Real.sqrt_nonneg rs) (mul_nonneg hracc (Real.sqrt_nonneg rs)) hs'_le hacc'_le
      refine le_trans ih ?_
      rw [hsqrt_rpow, hexp_split, hbit1, Nat.cast_one, mul_assoc, Real.sqrt_eq_rpow]
      rcases eq_or_lt_of_le hrs with rfl | hrs_pos
      · have hpos_exp : 0 < (1 : ℝ) / 2 + ((f % 2 ^ m : Nat) : ℝ) / (2 : ℝ) ^ m / 2 := by positivity
        rw [Real.zero_rpow (ne_of_gt hpos_exp), Real.zero_rpow (by norm_num), zero_mul]
      · rw [← Real.rpow_add hrs_pos]
    · rw [ite_eq_right h1]
      have hbit0 : (f / 2 ^ m) % 2 = 0 := by
        have hlt : (f / 2 ^ m) % 2 < 2 := Nat.mod_lt _ (by norm_num)
        have hne : bit ≠ 1 := by simpa using h1
        omega
      have ih := sqrtChainLo_sound m f (sqrt40Near1Lo s) acc (Real.sqrt_nonneg rs) hracc hs'_le hacc
      refine le_trans ih ?_
      rw [hsqrt_rpow, hexp_split, hbit0, Nat.cast_zero, zero_div, zero_add]

lemma sqrtChainHi_sound : ∀ (m f s acc : Nat) {rs racc : ℝ},
    0 ≤ rs → 0 ≤ racc → rs ≤ nToReal s → racc ≤ nToReal acc →
    racc * rs ^ (((f % 2 ^ m : Nat) : ℝ) / ((2 : ℝ) ^ m)) ≤ nToReal (sqrtChainHi m f s acc)
  | 0, f, s, acc, rs, racc, _, _, _, hacc => by
    simp only [sqrtChainHi, pow_zero, Nat.mod_one, Nat.cast_zero, zero_div, Real.rpow_zero, mul_one]
    exact hacc
  | m + 1, f, s, acc, rs, racc, hrs, hracc, hs, hacc => by
    unfold sqrtChainHi
    dsimp only
    have hs'_ge : Real.sqrt rs ≤ nToReal (sqrt40Near1Hi s) :=
      le_trans (Real.sqrt_le_sqrt hs) (sqrt40Near1Hi_sound s)
    set bit := Nat.land (Nat.shiftRight f m) 1
    have hbit_eq : bit = (f / 2 ^ m) % 2 := by
      unfold bit; rw [nat_land_one, nat_shr_eq]
    have hmod_decomp : f % 2 ^ (m + 1) = ((f / 2 ^ m) % 2) * 2 ^ m + f % 2 ^ m :=
      nat_mod_pow_succ f m
    have hexp_split : (((f % 2 ^ (m + 1) : Nat) : ℝ) / ((2 : ℝ) ^ (m + 1))) =
        (((f / 2 ^ m) % 2 : Nat) : ℝ) / 2 + (((f % 2 ^ m : Nat) : ℝ) / ((2 : ℝ) ^ m)) / 2 := by
      rw [hmod_decomp]; push_cast; rw [pow_succ]; field_simp
    have hsqrt_rpow : (Real.sqrt rs) ^ (((f % 2 ^ m : Nat) : ℝ) / ((2 : ℝ) ^ m)) =
        rs ^ ((((f % 2 ^ m : Nat) : ℝ) / ((2 : ℝ) ^ m)) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hrs]; congr 1; ring
    by_cases h1 : Nat.beq bit 1 = true
    · rw [ite_eq_left h1]
      have hbit1 : (f / 2 ^ m) % 2 = 1 := by
        have : bit = 1 := by simpa using h1
        omega
      have hacc'_ge : racc * Real.sqrt rs ≤ nToReal (shC (Nat.mul acc (sqrt40Near1Hi s))) :=
        le_trans (mul_le_mul hacc hs'_ge (Real.sqrt_nonneg _) (nToReal_nonneg _)) (mul_le_nToReal_shC acc _)
      have ih := sqrtChainHi_sound m f (sqrt40Near1Hi s) (shC (Nat.mul acc (sqrt40Near1Hi s)))
        (Real.sqrt_nonneg rs) (mul_nonneg hracc (Real.sqrt_nonneg rs)) hs'_ge hacc'_ge
      refine le_trans ?_ ih
      rw [hsqrt_rpow, hexp_split, hbit1, Nat.cast_one, mul_assoc, Real.sqrt_eq_rpow]
      rcases eq_or_lt_of_le hrs with rfl | hrs_pos
      · have hpos_exp : 0 < (1 : ℝ) / 2 + ((f % 2 ^ m : Nat) : ℝ) / (2 : ℝ) ^ m / 2 := by positivity
        rw [Real.zero_rpow (ne_of_gt hpos_exp), Real.zero_rpow (by norm_num), zero_mul]
      · rw [← Real.rpow_add hrs_pos]
    · rw [ite_eq_right h1]
      have hbit0 : (f / 2 ^ m) % 2 = 0 := by
        have hlt : (f / 2 ^ m) % 2 < 2 := Nat.mod_lt _ (by norm_num)
        have hne : bit ≠ 1 := by simpa using h1
        omega
      have ih := sqrtChainHi_sound m f (sqrt40Near1Hi s) acc (Real.sqrt_nonneg rs) hracc hs'_ge hacc
      refine le_trans ?_ ih
      rw [hsqrt_rpow, hexp_split, hbit0, Nat.cast_zero, zero_div, zero_add]

lemma pow7PlusLo_sound {x f m : Nat} (hf : f ≤ 2 ^ m) :
    nToReal (pow7PlusLo x f m) ≤ (nToReal x) ^ (7 + (f : ℝ) / ((2 : ℝ) ^ m)) := by
  have hx : 0 ≤ nToReal x := nToReal_nonneg x
  unfold pow7PlusLo; dsimp only
  have hx2 : nToReal (shF (Nat.mul x x)) ≤ (nToReal x) ^ 2 := by
    rw [sq]; exact nToReal_shF_mul x x
  have hx4 : nToReal (shF (Nat.mul (shF (Nat.mul x x)) (shF (Nat.mul x x)))) ≤ (nToReal x) ^ 4 := by
    calc nToReal (shF (Nat.mul _ _)) ≤ (nToReal (shF (Nat.mul x x))) * (nToReal (shF (Nat.mul x x))) := nToReal_shF_mul _ _
      _ ≤ (nToReal x) ^ 2 * (nToReal x) ^ 2 := mul_le_mul hx2 hx2 (nToReal_nonneg _) (by positivity)
      _ = (nToReal x) ^ 4 := by ring
  by_cases htop : Nat.beq f (Nat.shiftLeft 1 m) = true
  · rw [ite_eq_left htop]
    have hfeq : f = 2 ^ m := by
      have : f = Nat.shiftLeft 1 m := by simpa using htop
      rw [nat_shl_eq, one_mul] at this; exact this
    rw [hfeq]; push_cast
    have hexp : (7 : ℝ) + (2 : ℝ) ^ m / (2 : ℝ) ^ m = 8 := by
      rw [div_self (by positivity)]; norm_num
    rw [hexp, show (8 : ℝ) = ((8 : Nat) : ℝ) by norm_num, Real.rpow_natCast]
    calc nToReal (shF (Nat.mul _ _)) ≤ _ * _ := nToReal_shF_mul _ _
      _ ≤ (nToReal x) ^ 4 * (nToReal x) ^ 4 := mul_le_mul hx4 hx4 (nToReal_nonneg _) (by positivity)
      _ = (nToReal x) ^ 8 := by ring
  · rw [ite_eq_right htop]
    have hflt : f < 2 ^ m := by
      have hne : f ≠ 2 ^ m := by
        intro hc; apply htop; rw [hc, nat_shl_eq, one_mul]; exact Nat.beq_refl _
      omega
    have hx7 : nToReal (shF (Nat.mul (shF (Nat.mul (shF (Nat.mul (shF (Nat.mul x x)) (shF (Nat.mul x x)))) (shF (Nat.mul x x)))) x)) ≤ (nToReal x) ^ 7 := by
      have hx6 : nToReal (shF (Nat.mul (shF (Nat.mul (shF (Nat.mul x x)) (shF (Nat.mul x x)))) (shF (Nat.mul x x)))) ≤ (nToReal x) ^ 6 := by
        calc nToReal (shF (Nat.mul _ _)) ≤ _ * _ := nToReal_shF_mul _ _
          _ ≤ (nToReal x) ^ 4 * (nToReal x) ^ 2 := mul_le_mul hx4 hx2 (nToReal_nonneg _) (by positivity)
          _ = (nToReal x) ^ 6 := by ring
      calc nToReal (shF (Nat.mul _ _)) ≤ _ * _ := nToReal_shF_mul _ _
        _ ≤ (nToReal x) ^ 6 * nToReal x := mul_le_mul hx6 le_rfl hx (by positivity)
        _ = (nToReal x) ^ 7 := by ring
    cases m with
    | zero =>
      have hf0 : f = 0 := by omega
      subst hf0; simp only [Nat.cast_zero, pow_zero, zero_div, add_zero]
      rw [show (7 : ℝ) = ((7 : Nat) : ℝ) by norm_num, Real.rpow_natCast]; exact hx7
    | succ m' =>
      dsimp only
      have hs1 : nToReal (sqrt40Lo x) ≤ Real.sqrt (nToReal x) := sqrt40Lo_sound x
      set bit := Nat.land (Nat.shiftRight f m') 1
      have hbit_eq : bit = (f / 2 ^ m') % 2 := by
        unfold bit; rw [nat_land_one, nat_shr_eq]
      have hmod_decomp : f = ((f / 2 ^ m') % 2) * 2 ^ m' + f % 2 ^ m' := by
        have h := nat_mod_pow_succ f m'; rwa [Nat.mod_eq_of_lt hflt] at h
      have hexp_split : (f : ℝ) / ((2 : ℝ) ^ (m' + 1)) =
          (((f / 2 ^ m') % 2 : Nat) : ℝ) / 2 + (((f % 2 ^ m' : Nat) : ℝ) / ((2 : ℝ) ^ m')) / 2 := by
        conv_lhs => rw [hmod_decomp]
        push_cast; rw [pow_succ]; field_simp
      have hsqrt_rpow : (Real.sqrt (nToReal x)) ^ (((f % 2 ^ m' : Nat) : ℝ) / ((2 : ℝ) ^ m')) =
          (nToReal x) ^ ((((f % 2 ^ m' : Nat) : ℝ) / ((2 : ℝ) ^ m')) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]; congr 1; ring
      by_cases h1 : Nat.beq bit 1 = true
      · rw [ite_eq_left h1]
        have hbit1 : (f / 2 ^ m') % 2 = 1 := by
          have : bit = 1 := by simpa using h1
          omega
        have hacc1 : nToReal (shF (Nat.mul _ (sqrt40Lo x))) ≤ (nToReal x) ^ 7 * Real.sqrt (nToReal x) :=
          le_trans (nToReal_shF_mul _ _) (mul_le_mul hx7 hs1 (nToReal_nonneg _) (by positivity))
        have ih := sqrtChainLo_sound m' f (sqrt40Lo x) _ (Real.sqrt_nonneg _) (by positivity) hs1 hacc1
        refine le_trans ih ?_
        rw [hsqrt_rpow, hexp_split, hbit1, Nat.cast_one, mul_assoc, Real.sqrt_eq_rpow]
        rcases eq_or_lt_of_le hx with hx0 | hxpos
        · rw [← hx0, zero_pow (by norm_num : 7 ≠ 0), zero_mul, Real.zero_rpow (by positivity)]
        · rw [← Real.rpow_add hxpos, show (nToReal x) ^ 7 = (nToReal x) ^ (7 : ℝ) by rw [show (7 : ℝ) = ((7 : Nat) : ℝ) by norm_num, Real.rpow_natCast], ← Real.rpow_add hxpos]
      · rw [ite_eq_right h1]
        have hbit0 : (f / 2 ^ m') % 2 = 0 := by
          have hlt : (f / 2 ^ m') % 2 < 2 := Nat.mod_lt _ (by norm_num)
          have hne : bit ≠ 1 := by simpa using h1
          omega
        have ih := sqrtChainLo_sound m' f (sqrt40Lo x) _ (Real.sqrt_nonneg _) (by positivity) hs1 hx7
        refine le_trans ih ?_
        rw [hsqrt_rpow, hexp_split, hbit0, Nat.cast_zero, zero_div, zero_add]
        rcases eq_or_lt_of_le hx with hx0 | hxpos
        · rw [← hx0, zero_pow (by norm_num), zero_mul, Real.zero_rpow (by positivity)]
        · rw [show (nToReal x) ^ 7 = (nToReal x) ^ (7 : ℝ) from by exact_mod_cast (Real.rpow_natCast (nToReal x) 7).symm, ← Real.rpow_add hxpos]

lemma pow7PlusHi_sound {x f m : Nat} (hf : f ≤ 2 ^ m) :
    (nToReal x) ^ (7 + (f : ℝ) / ((2 : ℝ) ^ m)) ≤ nToReal (pow7PlusHi x f m) := by
  have hx : 0 ≤ nToReal x := nToReal_nonneg x
  unfold pow7PlusHi; dsimp only
  have hx2 : (nToReal x) ^ 2 ≤ nToReal (shC (Nat.mul x x)) := by
    rw [sq]; exact mul_le_nToReal_shC x x
  have hx4 : (nToReal x) ^ 4 ≤ nToReal (shC (Nat.mul (shC (Nat.mul x x)) (shC (Nat.mul x x)))) := by
    calc (nToReal x) ^ 4 = (nToReal x) ^ 2 * (nToReal x) ^ 2 := by ring
      _ ≤ nToReal (shC (Nat.mul x x)) * nToReal (shC (Nat.mul x x)) := mul_le_mul hx2 hx2 (by positivity) (nToReal_nonneg _)
      _ ≤ nToReal (shC (Nat.mul _ _)) := mul_le_nToReal_shC _ _
  by_cases htop : Nat.beq f (Nat.shiftLeft 1 m) = true
  · rw [ite_eq_left htop]
    have hfeq : f = 2 ^ m := by
      have : f = Nat.shiftLeft 1 m := by simpa using htop
      rw [nat_shl_eq, one_mul] at this; exact this
    rw [hfeq]; push_cast
    have hexp : (7 : ℝ) + (2 : ℝ) ^ m / (2 : ℝ) ^ m = 8 := by
      rw [div_self (by positivity)]; norm_num
    rw [hexp, show (8 : ℝ) = ((8 : Nat) : ℝ) by norm_num, Real.rpow_natCast]
    calc (nToReal x) ^ 8 = (nToReal x) ^ 4 * (nToReal x) ^ 4 := by ring
      _ ≤ _ * _ := mul_le_mul hx4 hx4 (by positivity) (nToReal_nonneg _)
      _ ≤ nToReal (shC (Nat.mul _ _)) := mul_le_nToReal_shC _ _
  · rw [ite_eq_right htop]
    have hflt : f < 2 ^ m := by
      have hne : f ≠ 2 ^ m := by
        intro hc; apply htop; rw [hc, nat_shl_eq, one_mul]; exact Nat.beq_refl _
      omega
    have hx7 : (nToReal x) ^ 7 ≤ nToReal (shC (Nat.mul (shC (Nat.mul (shC (Nat.mul (shC (Nat.mul x x)) (shC (Nat.mul x x)))) (shC (Nat.mul x x)))) x)) := by
      have hx6 : (nToReal x) ^ 6 ≤ nToReal (shC (Nat.mul (shC (Nat.mul (shC (Nat.mul x x)) (shC (Nat.mul x x)))) (shC (Nat.mul x x)))) := by
        calc (nToReal x) ^ 6 = (nToReal x) ^ 4 * (nToReal x) ^ 2 := by ring
          _ ≤ _ * _ := mul_le_mul hx4 hx2 (by positivity) (nToReal_nonneg _)
          _ ≤ nToReal (shC (Nat.mul _ _)) := mul_le_nToReal_shC _ _
      calc (nToReal x) ^ 7 = (nToReal x) ^ 6 * nToReal x := by ring
        _ ≤ _ * nToReal x := mul_le_mul hx6 le_rfl hx (nToReal_nonneg _)
        _ ≤ nToReal (shC (Nat.mul _ _)) := mul_le_nToReal_shC _ _
    cases m with
    | zero =>
      have hf0 : f = 0 := by omega
      subst hf0; simp only [Nat.cast_zero, pow_zero, zero_div, add_zero]
      rw [show (7 : ℝ) = ((7 : Nat) : ℝ) by norm_num, Real.rpow_natCast]; exact hx7
    | succ m' =>
      dsimp only
      have hs1 : Real.sqrt (nToReal x) ≤ nToReal (sqrt40Hi x) := sqrt40Hi_sound x
      set bit := Nat.land (Nat.shiftRight f m') 1
      have hbit_eq : bit = (f / 2 ^ m') % 2 := by
        unfold bit; rw [nat_land_one, nat_shr_eq]
      have hmod_decomp : f = ((f / 2 ^ m') % 2) * 2 ^ m' + f % 2 ^ m' := by
        have h := nat_mod_pow_succ f m'; rwa [Nat.mod_eq_of_lt hflt] at h
      have hexp_split : (f : ℝ) / ((2 : ℝ) ^ (m' + 1)) =
          (((f / 2 ^ m') % 2 : Nat) : ℝ) / 2 + (((f % 2 ^ m' : Nat) : ℝ) / ((2 : ℝ) ^ m')) / 2 := by
        conv_lhs => rw [hmod_decomp]
        push_cast; rw [pow_succ]; field_simp
      have hsqrt_rpow : (Real.sqrt (nToReal x)) ^ (((f % 2 ^ m' : Nat) : ℝ) / ((2 : ℝ) ^ m')) =
          (nToReal x) ^ ((((f % 2 ^ m' : Nat) : ℝ) / ((2 : ℝ) ^ m')) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]; congr 1; ring
      by_cases h1 : Nat.beq bit 1 = true
      · rw [ite_eq_left h1]
        have hbit1 : (f / 2 ^ m') % 2 = 1 := by
          have : bit = 1 := by simpa using h1
          omega
        have hacc1 : (nToReal x) ^ 7 * Real.sqrt (nToReal x) ≤ nToReal (shC (Nat.mul _ (sqrt40Hi x))) :=
          le_trans (mul_le_mul hx7 hs1 (Real.sqrt_nonneg _) (nToReal_nonneg _)) (mul_le_nToReal_shC _ _)
        have ih := sqrtChainHi_sound m' f (sqrt40Hi x) _ (Real.sqrt_nonneg _) (by positivity) hs1 hacc1
        refine le_trans ?_ ih
        rw [hsqrt_rpow, hexp_split, hbit1, Nat.cast_one, mul_assoc, Real.sqrt_eq_rpow]
        rcases eq_or_lt_of_le hx with hx0 | hxpos
        · rw [← hx0, zero_pow (by norm_num : 7 ≠ 0), zero_mul, Real.zero_rpow (by positivity)]
        · rw [← Real.rpow_add hxpos, show (nToReal x) ^ 7 = (nToReal x) ^ (7 : ℝ) by rw [show (7 : ℝ) = ((7 : Nat) : ℝ) by norm_num, Real.rpow_natCast], ← Real.rpow_add hxpos]
      · rw [ite_eq_right h1]
        have hbit0 : (f / 2 ^ m') % 2 = 0 := by
          have hlt : (f / 2 ^ m') % 2 < 2 := Nat.mod_lt _ (by norm_num)
          have hne : bit ≠ 1 := by simpa using h1
          omega
        have ih := sqrtChainHi_sound m' f (sqrt40Hi x) _ (Real.sqrt_nonneg _) (by positivity) hs1 hx7
        refine le_trans ?_ ih
        rw [hsqrt_rpow, hexp_split, hbit0, Nat.cast_zero, zero_div, zero_add]
        rcases eq_or_lt_of_le hx with hx0 | hxpos
        · rw [← hx0, zero_pow (by norm_num), zero_mul, Real.zero_rpow (by positivity)]
        · rw [show (nToReal x) ^ 7 = (nToReal x) ^ (7 : ℝ) from by exact_mod_cast (Real.rpow_natCast (nToReal x) 7).symm, ← Real.rpow_add hxpos]

theorem nPowK_sound {a : NIv} {kLo kHi m : Nat} {x k : ℝ}
    (hm : m ≤ 18) (hkHi : kHi ≤ 2 ^ 18) (hx0 : 0 < x) (ha : a.contains x) (hk : kIvContains kLo kHi k) :
    (nPowK a kLo kHi m).contains (x ^ k) := by
  unfold nPowK; dsimp only
  set shift := 18 - m
  set flo := Nat.shiftRight kLo shift
  set fhi := Nat.shiftRight (Nat.add kHi (Nat.sub (Nat.shiftLeft 1 shift) 1)) shift
  have hshift_add : m + shift = 18 := by omega
  have hpow_split : (2 : Nat) ^ 18 = 2 ^ m * 2 ^ shift := by rw [← pow_add, hshift_add]
  have hpow_splitR : (2 : ℝ) ^ 18 = (2 : ℝ) ^ m * (2 : ℝ) ^ shift := by rw [← pow_add, hshift_add]
  have hflo_le_kLo : (flo : ℝ) / ((2 : ℝ) ^ m) ≤ (kLo : ℝ) / ((2 : ℝ) ^ 18) := by
    have h1 : flo * 2 ^ shift ≤ kLo := by
      unfold flo; rw [nat_shr_eq]; exact Nat.div_mul_le_self kLo (2 ^ shift)
    have h1R : (flo : ℝ) * (2 : ℝ) ^ shift ≤ (kLo : ℝ) := by exact_mod_cast h1
    rw [hpow_splitR, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    nlinarith
  have hkHi_le_fhi : (kHi : ℝ) / ((2 : ℝ) ^ 18) ≤ (fhi : ℝ) / ((2 : ℝ) ^ m) := by
    have h1 : kHi ≤ fhi * 2 ^ shift := by
      unfold fhi; rw [nat_shr_eq, nat_shl_eq, one_mul]
      have hpos : 0 < 2 ^ shift := by positivity
      have hmod := Nat.div_add_mod (kHi + (2 ^ shift - 1)) (2 ^ shift)
      have hlt := Nat.mod_lt (kHi + (2 ^ shift - 1)) hpos
      have hle : kHi ≤ 2 ^ shift * ((kHi + (2 ^ shift - 1)) / 2 ^ shift) := by omega
      rwa [Nat.mul_comm] at hle
    have h1R : (kHi : ℝ) ≤ (fhi : ℝ) * (2 : ℝ) ^ shift := by exact_mod_cast h1
    rw [hpow_splitR, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    nlinarith
  have hfhi_le : fhi ≤ 2 ^ m := by
    unfold fhi; rw [nat_shr_eq, nat_shl_eq, one_mul]
    have h1 : kHi + (2 ^ shift - 1) < (2 ^ m + 1) * 2 ^ shift := by
      rw [add_mul, one_mul, ← hpow_split]
      have hpos : 0 < 2 ^ shift := by positivity
      omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by positivity)).mpr h1)
  have hflo_le : flo ≤ 2 ^ m := by
    unfold flo; rw [nat_shr_eq]
    have h1 : kLo ≤ 2 ^ m * 2 ^ shift := by
      have : kLo ≤ kHi := by
        have h : (kLo : ℝ) / (2 : ℝ) ^ 18 ≤ (kHi : ℝ) / (2 : ℝ) ^ 18 := by linarith [hk.1, hk.2]
        have h2 : (kLo : ℝ) ≤ (kHi : ℝ) := (div_le_div_iff_of_pos_right (by positivity)).mp h
        exact_mod_cast h2
      omega
    exact Nat.div_le_of_le_mul (by rw [mul_comm]; exact h1)
  have hk_lo : 7 + (flo : ℝ) / ((2 : ℝ) ^ m) ≤ k := by linarith [hk.1]
  have hk_hi : k ≤ 7 + (fhi : ℝ) / ((2 : ℝ) ^ m) := by linarith [hk.2]
  have hk_nn : 0 ≤ k := by linarith [show (0 : ℝ) ≤ (flo : ℝ) / (2 : ℝ) ^ m by positivity]
  constructor
  · by_cases hle1 : Nat.ble a.lo S40 = true
    · rw [ite_eq_left hle1]
      have hal : nToReal a.lo ≤ 1 := by
        rw [← nToReal_S40]; exact nToReal_mono (nat_le_of_ble_true hle1)
      have hstep : (nToReal a.lo) ^ (7 + (fhi : ℝ) / (2 : ℝ) ^ m) ≤ x ^ k := by
        rcases eq_or_lt_of_le (nToReal_nonneg a.lo) with ha0 | hapos
        · rw [← ha0, Real.zero_rpow (by positivity)]; exact Real.rpow_nonneg (le_of_lt hx0) k
        · exact le_trans (Real.rpow_le_rpow_of_exponent_ge hapos hal hk_hi)
            (Real.rpow_le_rpow (le_of_lt hapos) ha.1 hk_nn)
      exact le_trans (pow7PlusLo_sound hfhi_le) hstep
    · rw [ite_eq_right hle1]
      have hal : 1 ≤ nToReal a.lo := by
        rw [← nToReal_S40]; exact nToReal_mono (le_of_lt (nat_lt_of_ble_false hle1))
      have hstep : (nToReal a.lo) ^ (7 + (flo : ℝ) / (2 : ℝ) ^ m) ≤ x ^ k :=
        le_trans (Real.rpow_le_rpow_of_exponent_le hal hk_lo)
          (Real.rpow_le_rpow (by linarith) ha.1 hk_nn)
      exact le_trans (pow7PlusLo_sound hflo_le) hstep
  · by_cases hge1 : Nat.ble S40 a.hi = true
    · rw [ite_eq_left hge1]
      have hah : 1 ≤ nToReal a.hi := by
        rw [← nToReal_S40]; exact nToReal_mono (nat_le_of_ble_true hge1)
      have hstep : x ^ k ≤ (nToReal a.hi) ^ (7 + (fhi : ℝ) / (2 : ℝ) ^ m) :=
        le_trans (Real.rpow_le_rpow (le_of_lt hx0) ha.2 hk_nn)
          (Real.rpow_le_rpow_of_exponent_le hah hk_hi)
      exact le_trans hstep (pow7PlusHi_sound hfhi_le)
    · rw [ite_eq_right hge1]
      have hah : nToReal a.hi ≤ 1 := by
        rw [← nToReal_S40]; exact nToReal_mono (le_of_lt (nat_lt_of_ble_false hge1))
      have hah_pos : 0 < nToReal a.hi := lt_of_lt_of_le hx0 ha.2
      have hstep : x ^ k ≤ (nToReal a.hi) ^ (7 + (flo : ℝ) / (2 : ℝ) ^ m) :=
        le_trans (Real.rpow_le_rpow (le_of_lt hx0) ha.2 hk_nn)
          (Real.rpow_le_rpow_of_exponent_ge hah_pos hah hk_lo)
      exact le_trans hstep (pow7PlusHi_sound hflo_le)

/-! ## Section 4: Pure-`Nat` Interval Arithmetic, `fpUpper40`, `checkNatCont`, `checkGrad1Cont` -/

lemma nAdd_sound {a b : NIv} {x y : ℝ} (ha : a.contains x) (hb : b.contains y) :
    (nAdd a b).contains (x + y) := by
  constructor <;> simp only [nAdd, nToReal_add] <;> linarith [ha.1, ha.2, hb.1, hb.2]

lemma nScale_sound (c : Nat) {a : NIv} {x : ℝ} (ha : a.contains x) :
    (nScale c a).contains ((c : ℝ) * x) := by
  have hc : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  constructor <;> simp only [nScale, nToReal_mul_nat] <;> nlinarith [ha.1, ha.2]

lemma nMul_sound {a b : NIv} {x y : ℝ} (ha : a.contains x) (hb : b.contains y) :
    (nMul a b).contains (x * y) := by
  have hx : 0 ≤ x := le_trans (nToReal_nonneg _) ha.1
  have hy : 0 ≤ y := le_trans (nToReal_nonneg _) hb.1
  constructor
  · exact le_trans (nToReal_shF_mul _ _) (mul_le_mul ha.1 hb.1 (nToReal_nonneg _) hx)
  · exact le_trans (mul_le_mul ha.2 hb.2 hy (nToReal_nonneg _)) (mul_le_nToReal_shC _ _)

lemma nSq_sound {a : NIv} {x : ℝ} (ha : a.contains x) : (nSq a).contains (x ^ 2) := by
  rw [sq]; exact nMul_sound ha ha

lemma nDiv2_sound {a : NIv} {x : ℝ} (ha : a.contains x) : (nDiv2 a).contains (x / 2) := by
  constructor
  · unfold nDiv2 nToReal; dsimp only; rw [nat_shr_eq, pow_one]
    have h : (a.lo / 2 : Nat) * 2 ≤ a.lo := Nat.div_mul_le_self a.lo 2
    have hR : ((a.lo / 2 : Nat) : ℝ) * 2 ≤ (a.lo : ℝ) := by exact_mod_cast h
    have ha1 := ha.1; unfold nToReal at ha1
    rw [div_le_div_iff₀ s40_pos (by norm_num)]
    have : (a.lo : ℝ) ≤ x * (2 : ℝ) ^ 40 := (div_le_iff₀ s40_pos).mp ha1
    linarith
  · unfold nDiv2 nToReal; dsimp only; rw [nat_shr_eq, pow_one]
    have h : a.hi ≤ ((a.hi + 1) / 2 : Nat) * 2 := by
      have hmod := Nat.div_add_mod (a.hi + 1) 2
      have hlt := Nat.mod_lt (a.hi + 1) (by norm_num : 0 < 2)
      omega
    have hR : (a.hi : ℝ) ≤ (((a.hi + 1) / 2 : Nat) : ℝ) * 2 := by exact_mod_cast h
    have ha2 := ha.2; unfold nToReal at ha2
    have : x * (2 : ℝ) ^ 40 ≤ (a.hi : ℝ) := (le_div_iff₀ s40_pos).mp ha2
    rw [div_le_div_iff₀ (by norm_num) s40_pos]
    change x * (2 : ℝ) ^ 40 ≤ (((a.hi + 1) / 2 : Nat) : ℝ) * 2
    linarith

lemma nInv_sound {a : NIv} {x : ℝ} (hlo : 0 < a.lo) (ha : a.contains x) :
    (nInv a).contains (1 / x) := by
  have hxpos : 0 < x := lt_of_lt_of_le (by rw [← nToReal_zero]; exact nToReal_lt_mono hlo) ha.1
  have hhi : 0 < a.hi := by
    have : nToReal a.lo ≤ nToReal a.hi := le_trans ha.1 ha.2
    have : (a.lo : ℝ) ≤ (a.hi : ℝ) := (div_le_div_iff_of_pos_right s40_pos).mp this
    have : a.lo ≤ a.hi := by exact_mod_cast this
    omega
  have hbeq : Nat.beq a.lo 0 = false := by
    cases h : Nat.beq a.lo 0
    · rfl
    · have : a.lo = 0 := by simpa using h
      omega
  unfold nInv; rw [hbeq]
  simp only [Bool.false_eq_true, ↓reduceIte]
  constructor
  · unfold nToReal
    have h1 : (S80 / a.hi) * a.hi ≤ S80 := Nat.div_mul_le_self S80 a.hi
    have h1R : ((S80 / a.hi : Nat) : ℝ) * (a.hi : ℝ) ≤ (S80 : ℝ) := by exact_mod_cast h1
    rw [s80_cast] at h1R
    have ha2 : x * (2 : ℝ) ^ 40 ≤ (a.hi : ℝ) := (le_div_iff₀ s40_pos).mp ha.2
    have hmul : ((S80 / a.hi : Nat) : ℝ) * x * (2 : ℝ) ^ 40 ≤ (2 : ℝ) ^ 40 * (2 : ℝ) ^ 40 := by
      have h' := le_trans (mul_le_mul_of_nonneg_left ha2 (Nat.cast_nonneg _)) h1R
      linarith [mul_assoc ((S80 / a.hi : Nat) : ℝ) x ((2 : ℝ) ^ 40)]
    rw [div_le_div_iff₀ s40_pos hxpos, one_mul]
    exact le_of_mul_le_mul_right hmul s40_pos
  · unfold nToReal
    have h1 : S80 ≤ ((S80M1 + a.lo) / a.lo) * a.lo := by
      have hmod := Nat.div_add_mod (S80M1 + a.lo) a.lo
      have hlt := Nat.mod_lt (S80M1 + a.lo) hlo
      have hs80 : S80 = S80M1 + 1 := by decide
      have hle : S80 ≤ a.lo * ((S80M1 + a.lo) / a.lo) := by omega
      rwa [Nat.mul_comm] at hle
    have h1R : (S80 : ℝ) ≤ (((S80M1 + a.lo) / a.lo : Nat) : ℝ) * (a.lo : ℝ) := by exact_mod_cast h1
    rw [s80_cast] at h1R
    have ha1 : (a.lo : ℝ) ≤ x * (2 : ℝ) ^ 40 := (div_le_iff₀ s40_pos).mp ha.1
    have hmul : (2 : ℝ) ^ 40 * (2 : ℝ) ^ 40 ≤ (((S80M1 + a.lo) / a.lo : Nat) : ℝ) * x * (2 : ℝ) ^ 40 := by
      have h' := le_trans h1R (mul_le_mul_of_nonneg_left ha1 (Nat.cast_nonneg _))
      linarith [mul_assoc (((S80M1 + a.lo) / a.lo : Nat) : ℝ) x ((2 : ℝ) ^ 40)]
    rw [div_le_div_iff₀ hxpos s40_pos, one_mul]
    exact le_of_mul_le_mul_right hmul s40_pos

lemma kToNIv_sound {kLo kHi : Nat} {k : ℝ} (hk : kIvContains kLo kHi k) :
    (kToNIv kLo kHi).contains k := by
  have hcast (n : Nat) : nToReal (Nat.add (Nat.mul 7 S40) (Nat.shiftLeft n 22)) = 7 + (n : ℝ) / (2 : ℝ) ^ 18 := by
    rw [nToReal_add, nToReal_mul_nat, nToReal_S40, nat_shl_eq]
    unfold nToReal
    have hpow : (2 : ℝ) ^ 40 = (2 : ℝ) ^ 18 * (2 : ℝ) ^ 22 := by norm_num
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hpow]
    field_simp
    ring
  unfold NIv.contains kToNIv; dsimp only
  rw [hcast kLo, hcast kHi]
  exact hk

lemma zToReal_neg (b : Bool) (m : Nat) : zToReal (!b) m = -zToReal b m := by
  cases b <;> simp [zToReal]

lemma zAdd_sound (an : Bool) (am : Nat) (bn : Bool) (bm : Nat) :
    let r := zAdd an am bn bm
    zToReal r.1 r.2 = zToReal an am + zToReal bn bm := by
  cases an <;> cases bn
  · simp only [zAdd, zToReal, Bool.false_eq_true, ↓reduceIte, nToReal_add]
  · unfold zAdd
    by_cases h : Nat.ble bm am = true
    · simp only [h, ↓reduceIte, zToReal, Bool.false_eq_true]
      have hle : bm ≤ am := nat_le_of_ble_true h
      unfold nToReal; change ((am - bm : Nat) : ℝ) / _ = _
      rw [Nat.cast_sub hle]; ring
    · simp only [h, ↓reduceIte, zToReal, Bool.false_eq_true]
      have hlt : am < bm := nat_lt_of_ble_false h
      unfold nToReal; change -(((bm - am : Nat) : ℝ) / _) = _
      rw [Nat.cast_sub (le_of_lt hlt)]; ring
  · unfold zAdd
    by_cases h : Nat.ble am bm = true
    · simp only [h, ↓reduceIte, zToReal, Bool.false_eq_true]
      have hle : am ≤ bm := nat_le_of_ble_true h
      unfold nToReal; change ((bm - am : Nat) : ℝ) / _ = _
      rw [Nat.cast_sub hle]; ring
    · simp only [h, ↓reduceIte, zToReal, Bool.false_eq_true]
      have hlt : bm < am := nat_lt_of_ble_false h
      unfold nToReal; change -(((am - bm : Nat) : ℝ) / _) = _
      rw [Nat.cast_sub (le_of_lt hlt)]; ring
  · simp only [zAdd, zToReal, ↓reduceIte, nToReal_add]; ring

lemma zAddIv_sound {a b : ZIv} {x y : ℝ} (ha : a.contains x) (hb : b.contains y) :
    (zAddIv a b).contains (x + y) := by
  unfold zAddIv
  have h1 := zAdd_sound a.ln a.lm b.ln b.lm
  have h2 := zAdd_sound a.hn a.hm b.hn b.hm
  dsimp only at h1 h2 ⊢
  constructor
  · change zToReal (zAdd a.ln a.lm b.ln b.lm).1 (zAdd a.ln a.lm b.ln b.lm).2 ≤ x + y
    rw [h1]; linarith [ha.1, hb.1]
  · change x + y ≤ zToReal (zAdd a.hn a.hm b.hn b.hm).1 (zAdd a.hn a.hm b.hn b.hm).2
    rw [h2]; linarith [ha.2, hb.2]

lemma zSubIv_sound {a b : ZIv} {x y : ℝ} (ha : a.contains x) (hb : b.contains y) :
    (zSubIv a b).contains (x - y) := by
  unfold zSubIv
  have h1 := zAdd_sound a.ln a.lm (!b.hn) b.hm
  have h2 := zAdd_sound a.hn a.hm (!b.ln) b.lm
  dsimp only at h1 h2 ⊢
  rw [zToReal_neg] at h1 h2
  constructor
  · change zToReal (zAdd a.ln a.lm (!b.hn) b.hm).1 (zAdd a.ln a.lm (!b.hn) b.hm).2 ≤ x - y
    rw [h1]; linarith [ha.1, hb.2]
  · change x - y ≤ zToReal (zAdd a.hn a.hm (!b.ln) b.lm).1 (zAdd a.hn a.hm (!b.ln) b.lm).2
    rw [h2]; linarith [ha.2, hb.1]

lemma zSqToN_sound {a : ZIv} {x : ℝ} (ha : a.contains x) : (zSqToN a).contains (x ^ 2) := by
  obtain ⟨h1, h2⟩ := ha
  unfold zSqToN
  cases hln : a.ln <;> cases hhn : a.hn <;> simp only [hln, hhn, zToReal, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
  · exact nSq_sound ⟨h1, h2⟩
  · have hmx : |x| ≤ nToReal (if Nat.ble a.lm a.hm then a.hm else a.lm) := by
      split_ifs with h
      · have hle : nToReal a.lm ≤ nToReal a.hm := nToReal_mono (nat_le_of_ble_true h)
        exact abs_le.mpr ⟨by linarith [nToReal_nonneg a.lm, nToReal_nonneg a.hm], by linarith [nToReal_nonneg a.hm]⟩
      · exact abs_le.mpr ⟨by linarith [nToReal_nonneg a.lm], by linarith [nToReal_nonneg a.lm, nToReal_nonneg a.hm]⟩
    constructor
    · rw [nToReal_zero]; positivity
    · calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
        _ ≤ (nToReal (if Nat.ble a.lm a.hm then a.hm else a.lm)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg x) hmx 2
        _ = nToReal _ * nToReal _ := sq _
        _ ≤ _ := mul_le_nToReal_shC _ _
  · have hmx : |x| ≤ nToReal (if Nat.ble a.lm a.hm then a.hm else a.lm) := by
      split_ifs with h
      · have hle : nToReal a.lm ≤ nToReal a.hm := nToReal_mono (nat_le_of_ble_true h)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have hle : nToReal a.hm ≤ nToReal a.lm := nToReal_mono (le_of_lt (nat_lt_of_ble_false h))
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    constructor
    · rw [nToReal_zero]; positivity
    · calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
        _ ≤ (nToReal (if Nat.ble a.lm a.hm then a.hm else a.lm)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg x) hmx 2
        _ = nToReal _ * nToReal _ := sq _
        _ ≤ _ := mul_le_nToReal_shC _ _
  · have hneg : (⟨a.hm, a.lm⟩ : NIv).contains (-x) := ⟨by linarith, by linarith⟩
    have hsq := nSq_sound hneg
    rwa [neg_sq] at hsq

lemma nMulZ_sound {p : NIv} {z : ZIv} {rp rz : ℝ} (hp : p.contains rp) (hz : z.contains rz) :
    (nMulZ p z).contains (rp * rz) := by
  have hrp : 0 ≤ rp := le_trans (nToReal_nonneg _) hp.1
  constructor
  · unfold nMulZ; dsimp only
    cases hln : z.ln
    · have hz1 : nToReal z.lm ≤ rz := by simpa [zToReal, hln] using hz.1
      simp only [zToReal, Bool.false_eq_true, ↓reduceIte]
      exact le_trans (nToReal_shF_mul _ _) (mul_le_mul hp.1 hz1 (nToReal_nonneg _) hrp)
    · have hz1 : -nToReal z.lm ≤ rz := by simpa [zToReal, hln] using hz.1
      by_cases h0 : Nat.beq z.lm 0 = true
      · simp only [h0, ↓reduceIte, zToReal, Bool.false_eq_true]
        have hzm : z.lm = 0 := by simpa using h0
        rw [hzm, nToReal_zero, neg_zero] at hz1
        rw [nToReal_zero]; exact mul_nonneg hrp hz1
      · simp only [h0, Bool.false_eq_true, ↓reduceIte, zToReal]
        have h1 : rp * (-rz) ≤ nToReal p.hi * nToReal z.lm := by
          by_cases hrz : 0 ≤ -rz
          · exact mul_le_mul hp.2 (by linarith) hrz (nToReal_nonneg _)
          · have : rp * (-rz) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hrp (by linarith)
            exact le_trans this (mul_nonneg (nToReal_nonneg _) (nToReal_nonneg _))
        have h2 := le_trans h1 (mul_le_nToReal_shC p.hi z.lm)
        linarith [mul_neg rp rz]
  · unfold nMulZ; dsimp only
    cases hhn : z.hn
    · have hz2 : rz ≤ nToReal z.hm := by simpa [zToReal, hhn] using hz.2
      simp only [zToReal, Bool.false_eq_true, ↓reduceIte]
      have h1 : rp * rz ≤ nToReal p.hi * nToReal z.hm := by
        by_cases hrz : 0 ≤ rz
        · exact mul_le_mul hp.2 hz2 hrz (nToReal_nonneg _)
        · have : rp * rz ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hrp (by linarith)
          exact le_trans this (mul_nonneg (nToReal_nonneg _) (nToReal_nonneg _))
      exact le_trans h1 (mul_le_nToReal_shC p.hi z.hm)
    · have hz2 : rz ≤ -nToReal z.hm := by simpa [zToReal, hhn] using hz.2
      by_cases h0 : Nat.beq z.hm 0 = true
      · simp only [h0, ↓reduceIte, zToReal, Bool.false_eq_true]
        have hzm : z.hm = 0 := by simpa using h0
        rw [hzm, nToReal_zero, neg_zero] at hz2
        rw [nToReal_zero]; exact mul_nonpos_of_nonneg_of_nonpos hrp hz2
      · simp only [h0, Bool.false_eq_true, ↓reduceIte, zToReal]
        have h1 : nToReal p.lo * nToReal z.hm ≤ rp * (-rz) :=
          mul_le_mul hp.1 (by linarith) (nToReal_nonneg _) hrp
        have h2 := le_trans (nToReal_shF_mul p.lo z.hm) h1
        linarith [mul_neg rp rz]

lemma sqLoZ_sound {a : ZIv} {x : ℝ} (ha : a.contains x) : nToReal (sqLoZ a) ≤ x ^ 2 := by
  obtain ⟨h1, h2⟩ := ha
  unfold sqLoZ
  cases hln : a.ln <;> cases hhn : a.hn <;> simp only [hln, hhn, zToReal, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
  · exact le_trans (nToReal_shF_mul _ _) (by rw [sq]; exact mul_le_mul h1 h1 (nToReal_nonneg _) (le_trans (nToReal_nonneg _) h1))
  · rw [nToReal_zero]; positivity
  · rw [nToReal_zero]; positivity
  · have : nToReal a.hm ≤ -x := by linarith
    have hsq := le_trans (nToReal_shF_mul a.hm a.hm) (mul_le_mul this this (nToReal_nonneg _) (le_trans (nToReal_nonneg _) this))
    linarith [sq x]

lemma diffSqHiZ_sound {a b : ZIv} {x y : ℝ} (ha : a.contains x) (hb : b.contains y) :
    (x - y) ^ 2 ≤ nToReal (diffSqHiZ a b) := by
  unfold diffSqHiZ
  have h1 := zAdd_sound a.ln a.lm (!b.hn) b.hm
  have h2 := zAdd_sound a.hn a.hm (!b.ln) b.lm
  dsimp only at h1 h2 ⊢
  rw [zToReal_neg] at h1 h2
  set d1 := zAdd a.ln a.lm (!b.hn) b.hm
  set d2 := zAdd a.hn a.hm (!b.ln) b.lm
  have hlo : zToReal d1.1 d1.2 ≤ x - y := by rw [h1]; linarith [ha.1, hb.2]
  have hhi : x - y ≤ zToReal d2.1 d2.2 := by rw [h2]; linarith [ha.2, hb.1]
  have h1abs : -nToReal d1.2 ≤ zToReal d1.1 d1.2 := by
    cases d1.1 <;> simp [zToReal] <;> linarith [nToReal_nonneg d1.2]
  have h2abs : zToReal d2.1 d2.2 ≤ nToReal d2.2 := by
    cases d2.1 <;> simp [zToReal] <;> linarith [nToReal_nonneg d2.2]
  have habs : |x - y| ≤ nToReal (if Nat.ble d1.2 d2.2 then d2.2 else d1.2) := by
    split_ifs with h
    · have hle : nToReal d1.2 ≤ nToReal d2.2 := nToReal_mono (nat_le_of_ble_true h)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hle : nToReal d2.2 ≤ nToReal d1.2 := nToReal_mono (le_of_lt (nat_lt_of_ble_false h))
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc (x - y) ^ 2 = |x - y| ^ 2 := (sq_abs _).symm
    _ ≤ (nToReal (if Nat.ble d1.2 d2.2 then d2.2 else d1.2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = nToReal _ * nToReal _ := sq _
    _ ≤ _ := mul_le_nToReal_shC _ _

private lemma nSq_self_sound (q : Nat) : (nSq ⟨q, q⟩).contains ((nToReal q) ^ 2) :=
  nSq_sound (a := ⟨q, q⟩) (x := nToReal q) ⟨le_rfl, le_rfl⟩

private lemma forceN_eq (a : NIv) (f : NIv → α) : forceN a f = f a := by cases a; rfl

private lemma fpUpper40_core_sound {q0 kLo kHi m : Nat} {k : ℝ}
    (hm : m ≤ 18) (hkHi18 : kHi ≤ 2 ^ 18) (hk : kIvContains kLo kHi k)
    (hq0_pos : 0 < q0) (hq0_lt : q0 < 274877906944) :
    0 < nToReal q0 ∧ nToReal q0 < 1 ∧
    FkStereo7 k (fpCP (nToReal q0)) ≤ nToReal (fpUpper40Core q0 kLo kHi m) := by
  have hq_pos : 0 < nToReal q0 := by rw [← nToReal_zero]; exact nToReal_lt_mono hq0_pos
  have hq_lt_qtr : nToReal q0 < 1 / 4 := by
    have h1 := nToReal_lt_mono hq0_lt
    have h2 : nToReal 274877906944 = 1 / 4 := by unfold nToReal; norm_num
    linarith
  have hq_lt1 : nToReal q0 < 1 := by linarith
  refine ⟨hq_pos, hq_lt1, ?_⟩
  rw [FkStereo7_fpCP_eq hq_pos hq_lt1]
  unfold fpUpper40Core fpEnergyFormula
  simp only [forceN_eq]
  set q2 := nSq ⟨q0, q0⟩
  set oneMq2 : NIv := ⟨Nat.sub S40 q2.hi, Nat.sub S40 q2.lo⟩
  set i1mq2 := nInv oneMq2
  set i2mq2 := nDiv2 i1mq2
  set i1pq := nInv ⟨Nat.add S40 q0, Nat.add S40 q0⟩
  set t1 := nPowK i1mq2 kLo kHi m
  set t2 := nPowK i2mq2 kLo kHi m
  set t3 := nPowK i1pq kLo kHi m
  have hq2 : q2.contains ((nToReal q0) ^ 2) := nSq_self_sound q0
  have hq2_hi_lt : q2.hi < S40 := by
    have hsh : ((shC (Nat.mul q0 q0) : Nat) : ℝ) < ((Nat.mul q0 q0 : Nat) : ℝ) / (2 : ℝ) ^ 40 + 1 := by
      unfold shC S40M1; rw [nat_shr_eq]
      have hdiv : ((Nat.mul q0 q0 + 1099511627775) / 2 ^ 40 : Nat) * 2 ^ 40 ≤ Nat.mul q0 q0 + 1099511627775 :=
        Nat.div_mul_le_self _ _
      have hdivR : (((Nat.mul q0 q0 + 1099511627775) / 2 ^ 40 : Nat) : ℝ) * (2 : ℝ) ^ 40 ≤
          ((Nat.mul q0 q0 : Nat) : ℝ) + (1099511627775 : ℝ) := by exact_mod_cast hdiv
      have hlt1 : (1099511627775 : ℝ) < (2 : ℝ) ^ 40 := by norm_num
      have hmul : (((Nat.mul q0 q0 + 1099511627775) / 2 ^ 40 : Nat) : ℝ) * (2 : ℝ) ^ 40 <
          (((Nat.mul q0 q0 : Nat) : ℝ) / (2 : ℝ) ^ 40 + 1) * (2 : ℝ) ^ 40 := by
        rw [add_mul, div_mul_cancel₀ _ (ne_of_gt s40_pos), one_mul]; linarith
      exact lt_of_mul_lt_mul_right hmul (le_of_lt s40_pos)
    have hq2_real : nToReal q2.hi < 1 := by
      have h1 : nToReal q2.hi < (nToReal q0) ^ 2 + 1 / (2 : ℝ) ^ 40 := by
        unfold q2 nSq nToReal; dsimp only
        have hdiv := div_lt_div_of_pos_right hsh s40_pos
        rw [add_div, div_div] at hdiv
        have heq : ((Nat.mul q0 q0 : Nat) : ℝ) / ((2 : ℝ) ^ 40 * (2 : ℝ) ^ 40) = ((q0 : ℝ) / (2 : ℝ) ^ 40) ^ 2 := by
          change ((q0 * q0 : Nat) : ℝ) / _ = _; push_cast; ring
        rwa [heq] at hdiv
      have h2 : (nToReal q0) ^ 2 < 1 / 16 := by nlinarith [hq_pos, hq_lt_qtr]
      have h3 : (1 : ℝ) / (2 : ℝ) ^ 40 < 1 / 16 := by norm_num
      linarith
    have hltR : (q2.hi : ℝ) < (S40 : ℝ) := by
      rw [← nToReal_S40] at hq2_real
      exact (div_lt_div_iff_of_pos_right s40_pos).mp hq2_real
    exact_mod_cast hltR
  have h1mq2_lo_pos : 0 < oneMq2.lo := by
    change 0 < S40 - q2.hi; omega
  have h1mq2_c : oneMq2.contains (1 - (nToReal q0) ^ 2) := by
    have hlo_le : q2.lo ≤ q2.hi := by
      have : nToReal q2.lo ≤ nToReal q2.hi := le_trans hq2.1 hq2.2
      have : (q2.lo : ℝ) ≤ (q2.hi : ℝ) := (div_le_div_iff_of_pos_right s40_pos).mp this
      exact_mod_cast this
    constructor
    · change nToReal (S40 - q2.hi) ≤ 1 - (nToReal q0) ^ 2
      unfold nToReal; rw [Nat.cast_sub (le_of_lt hq2_hi_lt), s40_cast, sub_div, div_self (ne_of_gt s40_pos)]
      have := hq2.2; unfold nToReal at this; linarith
    · change 1 - (nToReal q0) ^ 2 ≤ nToReal (S40 - q2.lo)
      unfold nToReal; rw [Nat.cast_sub (le_trans hlo_le (le_of_lt hq2_hi_lt)), s40_cast, sub_div, div_self (ne_of_gt s40_pos)]
      have := hq2.1; unfold nToReal at this; linarith
  have hi1mq2 : i1mq2.contains (1 / (1 - (nToReal q0) ^ 2)) := nInv_sound h1mq2_lo_pos h1mq2_c
  have hi2mq2 : i2mq2.contains (1 / (2 * (1 - (nToReal q0) ^ 2))) := by
    have h := nDiv2_sound hi1mq2
    have hdiv : 1 / (1 - (nToReal q0) ^ 2) / 2 = 1 / (2 * (1 - (nToReal q0) ^ 2)) := by rw [div_div]; ring
    rwa [hdiv] at h
  have h1pq_pos : 0 < Nat.add S40 q0 := by change 0 < S40 + q0; unfold S40; omega
  have h1pq_eq : nToReal (Nat.add S40 q0) = 1 + nToReal q0 := by rw [nToReal_add, nToReal_S40]
  have hi1pq : i1pq.contains (1 / (1 + nToReal q0)) :=
    nInv_sound h1pq_pos ⟨le_of_eq h1pq_eq, le_of_eq h1pq_eq.symm⟩
  have h1mq2_pos : 0 < 1 - (nToReal q0) ^ 2 := by nlinarith
  have h1pq_rpos : 0 < 1 + nToReal q0 := by linarith
  have ht1 := nPowK_sound hm hkHi18 (by positivity) hi1mq2 hk
  have ht2 := nPowK_sound hm hkHi18 (by positivity) hi2mq2 hk
  have ht3 := nPowK_sound hm hkHi18 (by positivity) hi1pq hk
  rw [nToReal_add, nToReal_add, nToReal_mul_nat, nToReal_mul_nat, nToReal_mul_nat]
  push_cast
  linarith [ht1.2, ht2.2, ht3.2]

/-- Soundness of `fpUpper40`: for every continuous `k ∈ [7 + kLo/2^18, 7 + kHi/2^18] ⊆ [15/2 + 25/1024, 8]`,
    there exists a feasible Square Pyramid height `q ∈ (0, 1)` with `FkStereo7 k (fpCP q) ≤ nToReal (fpUpper40 kLo kHi m)`. -/
theorem fpUpper40_sound {kLo kHi m : Nat} {k : ℝ}
    (hm : m ≤ 18) (hkLo : K_BASE_18 ≤ kLo) (hkHi : kHi ≤ K_MAX_18)
    (hk : kIvContains kLo kHi k) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ FkStereo7 k (fpCP q) ≤ nToReal (fpUpper40 kLo kHi m) := by
  have hkLe : kLo ≤ kHi := by
    have h : (kLo : ℝ) / (2 : ℝ) ^ 18 ≤ (kHi : ℝ) / (2 : ℝ) ^ 18 := by linarith [hk.1, hk.2]
    have h2 : (kLo : ℝ) ≤ (kHi : ℝ) := (div_le_div_iff_of_pos_right (by positivity)).mp h
    exact_mod_cast h2
  have hkHi18 : kHi ≤ 2 ^ 18 := by unfold K_MAX_18 at hkHi; omega
  set kMid := Nat.shiftRight (Nat.add kLo kHi) 1
  have hkMid_lo : K_BASE_18 ≤ kMid := by
    unfold kMid; rw [nat_shr_eq, pow_one]; change K_BASE_18 ≤ (kLo + kHi) / 2; omega
  have hkMid_hi : kMid ≤ K_MAX_18 := by
    unfold kMid; rw [nat_shr_eq, pow_one]; change (kLo + kHi) / 2 ≤ K_MAX_18; omega
  have hq0_pos : 0 < Nat.sub 152938495000 (Nat.mul (Nat.sub kMid K_BASE_18) 35071) := by
    have h1 : 137472 ≤ kMid := hkMid_lo
    have h2 : kMid ≤ 262144 := hkMid_hi
    change 0 < 152938495000 - (kMid - 137472) * 35071; omega
  have hq0_lt : Nat.sub 152938495000 (Nat.mul (Nat.sub kMid K_BASE_18) 35071) < 274877906944 := by
    change 152938495000 - (kMid - K_BASE_18) * 35071 < 274877906944; omega
  unfold fpUpper40; dsimp only
  exact ⟨_, fpUpper40_core_sound hm hkHi18 hk hq0_pos hq0_lt⟩

/-- Soundness of `checkNatCont`: if `checkNatCont B kLo kHi m = true`, then EVERY non-colliding `(k, v)` in
    `[7 + kLo/2^18, 7 + kHi/2^18] × B` has `FkStereo7 k (fpCP q) < FkStereo7 k v` for some `q ∈ (0, 1)`! -/
theorem checkNatCont_sound {B : Box40} {kLo kHi m : Nat} {k : ℝ} {v : Fin 7 → ℝ}
    (hm : m ≤ 18) (hkLo : K_BASE_18 ≤ kLo) (hkHi : kHi ≤ K_MAX_18)
    (hk : kIvContains kLo kHi k) (hv : B.contains v) (hnc : NonColliding7 v)
    (hchk : checkNatCont B kLo kHi m = true) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ FkStereo7 k (fpCP q) < FkStereo7 k v := by
  have hkHi18 : kHi ≤ 2 ^ 18 := by unfold K_MAX_18 at hkHi; omega
  obtain ⟨q, hq0, hq1, hfp⟩ := fpUpper40_sound hm hkLo hkHi hk
  refine ⟨q, hq0, hq1, ?_⟩
  unfold checkNatCont at hchk; dsimp only at hchk
  have hzero : (⟨false, 0, false, 0⟩ : ZIv).contains 0 := by simp [ZIv.contains, zToReal, nToReal_zero]
  set z0 : ZIv := ⟨false, 0, false, 0⟩
  set q0 := Nat.add S40 (sqLoZ B.b0)
  set q1 := Nat.add S40 (Nat.add (sqLoZ B.b1) (sqLoZ B.b2))
  set q2 := Nat.add S40 (Nat.add (sqLoZ B.b3) (sqLoZ B.b4))
  set q3 := Nat.add S40 (Nat.add (sqLoZ B.b5) (sqLoZ B.b6))
  set d01 := Nat.add (diffSqHiZ B.b0 B.b1) (diffSqHiZ z0 B.b2)
  set d02 := Nat.add (diffSqHiZ B.b0 B.b3) (diffSqHiZ z0 B.b4)
  set d03 := Nat.add (diffSqHiZ B.b0 B.b5) (diffSqHiZ z0 B.b6)
  set d12 := Nat.add (diffSqHiZ B.b1 B.b3) (diffSqHiZ B.b2 B.b4)
  set d13 := Nat.add (diffSqHiZ B.b1 B.b5) (diffSqHiZ B.b2 B.b6)
  set d23 := Nat.add (diffSqHiZ B.b3 B.b5) (diffSqHiZ B.b4 B.b6)
  by_cases hdz : (Nat.beq d01 0 || Nat.beq d02 0 || Nat.beq d03 0 ||
      Nat.beq d12 0 || Nat.beq d13 0 || Nat.beq d23 0) = true
  · rw [ite_eq_left hdz] at hchk; cases hchk
  · rw [ite_eq_right hdz] at hchk
    simp only [Bool.or_eq_true, not_or, Nat.beq_eq] at hdz
    have hd01_pos : 0 < d01 := Nat.pos_of_ne_zero hdz.1.1.1.1.1
    have hd02_pos : 0 < d02 := Nat.pos_of_ne_zero hdz.1.1.1.1.2
    have hd03_pos : 0 < d03 := Nat.pos_of_ne_zero hdz.1.1.1.2
    have hd12_pos : 0 < d12 := Nat.pos_of_ne_zero hdz.1.1.2
    have hd13_pos : 0 < d13 := Nat.pos_of_ne_zero hdz.1.2
    have hd23_pos : 0 < d23 := Nat.pos_of_ne_zero hdz.2
    have hq0_le : nToReal q0 ≤ qPt (v 0) 0 := by
      unfold q0 qPt; rw [nToReal_add, nToReal_S40]; linarith [sqLoZ_sound hv.1]
    have hq1_le : nToReal q1 ≤ qPt (v 1) (v 2) := by
      unfold q1 qPt; rw [nToReal_add, nToReal_S40, nToReal_add]; linarith [sqLoZ_sound hv.2.1, sqLoZ_sound hv.2.2.1]
    have hq2_le : nToReal q2 ≤ qPt (v 3) (v 4) := by
      unfold q2 qPt; rw [nToReal_add, nToReal_S40, nToReal_add]; linarith [sqLoZ_sound hv.2.2.2.1, sqLoZ_sound hv.2.2.2.2.1]
    have hq3_le : nToReal q3 ≤ qPt (v 5) (v 6) := by
      unfold q3 qPt; rw [nToReal_add, nToReal_S40, nToReal_add]; linarith [sqLoZ_sound hv.2.2.2.2.2.1, sqLoZ_sound hv.2.2.2.2.2.2]
    have hd01_ge : d2Pt (v 0) 0 (v 1) (v 2) ≤ nToReal d01 := by
      unfold d01 d2Pt; rw [nToReal_add]; linarith [diffSqHiZ_sound hv.1 hv.2.1, diffSqHiZ_sound hzero hv.2.2.1]
    have hd02_ge : d2Pt (v 0) 0 (v 3) (v 4) ≤ nToReal d02 := by
      unfold d02 d2Pt; rw [nToReal_add]; linarith [diffSqHiZ_sound hv.1 hv.2.2.2.1, diffSqHiZ_sound hzero hv.2.2.2.2.1]
    have hd03_ge : d2Pt (v 0) 0 (v 5) (v 6) ≤ nToReal d03 := by
      unfold d03 d2Pt; rw [nToReal_add]; linarith [diffSqHiZ_sound hv.1 hv.2.2.2.2.2.1, diffSqHiZ_sound hzero hv.2.2.2.2.2.2]
    have hd12_ge : d2Pt (v 1) (v 2) (v 3) (v 4) ≤ nToReal d12 := by
      unfold d12 d2Pt; rw [nToReal_add]; linarith [diffSqHiZ_sound hv.2.1 hv.2.2.2.1, diffSqHiZ_sound hv.2.2.1 hv.2.2.2.2.1]
    have hd13_ge : d2Pt (v 1) (v 2) (v 5) (v 6) ≤ nToReal d13 := by
      unfold d13 d2Pt; rw [nToReal_add]; linarith [diffSqHiZ_sound hv.2.1 hv.2.2.2.2.2.1, diffSqHiZ_sound hv.2.2.1 hv.2.2.2.2.2.2]
    have hd23_ge : d2Pt (v 3) (v 4) (v 5) (v 6) ≤ nToReal d23 := by
      unfold d23 d2Pt; rw [nToReal_add]; linarith [diffSqHiZ_sound hv.2.2.2.1 hv.2.2.2.2.2.1, diffSqHiZ_sound hv.2.2.2.2.1 hv.2.2.2.2.2.2]
    have half_le (a : Nat) {x : ℝ} (ha : nToReal a ≤ x) : nToReal (Nat.shiftRight a 1) ≤ x / 2 := by
      have h1 := (nDiv2_sound (a := ⟨a, a⟩) (x := nToReal a) ⟨le_rfl, le_rfl⟩).1
      dsimp only [nDiv2] at h1; linarith
    have rPair_lo (qa qb d : Nat) {xqa xqb xd : ℝ}
        (hd : 0 < d) (hqa : nToReal qa ≤ xqa) (hqb : nToReal qb ≤ xqb) (hxd : xd ≤ nToReal d) (hxd_pos : 0 < xd) :
        nToReal (Nat.div (Nat.mul (Nat.shiftRight qa 1) qb) d) ≤ (xqa * xqb) / (2 * xd) := by
      have hdiv : (Nat.div (Nat.mul (Nat.shiftRight qa 1) qb) d : Nat) * d ≤ Nat.mul (Nat.shiftRight qa 1) qb :=
        Nat.div_mul_le_self _ _
      have hdivR : ((Nat.div (Nat.mul (Nat.shiftRight qa 1) qb) d : Nat) : ℝ) * (d : ℝ) ≤
          ((Nat.shiftRight qa 1 : Nat) : ℝ) * (qb : ℝ) := by exact_mod_cast hdiv
      have hdR : (0 : ℝ) < nToReal d := by rw [← nToReal_zero]; exact nToReal_lt_mono hd
      have hq1_le' : nToReal (Nat.shiftRight qa 1) ≤ xqa / 2 := half_le qa hqa
      have hstep1 : nToReal (Nat.div (Nat.mul (Nat.shiftRight qa 1) qb) d) * nToReal d ≤
          nToReal (Nat.shiftRight qa 1) * nToReal qb := by
        unfold nToReal; rw [div_mul_div_comm, div_mul_div_comm]
        exact div_le_div_of_nonneg_right hdivR (by positivity)
      have hstep2 : nToReal (Nat.div (Nat.mul (Nat.shiftRight qa 1) qb) d) * nToReal d ≤ (xqa / 2) * xqb :=
        le_trans hstep1 (mul_le_mul hq1_le' hqb (nToReal_nonneg _) (by linarith [nToReal_nonneg qa]))
      have hle : nToReal (Nat.div (Nat.mul (Nat.shiftRight qa 1) qb) d) ≤ (xqa / 2) * xqb / nToReal d :=
        (le_div_iff₀ hdR).mpr hstep2
      have hpos_num : 0 ≤ (xqa / 2) * xqb := by
        have : 0 ≤ xqa := le_trans (nToReal_nonneg _) hqa
        have : 0 ≤ xqb := le_trans (nToReal_nonneg _) hqb
        positivity
      have hmon : (xqa / 2) * xqb / nToReal d ≤ (xqa / 2) * xqb / xd :=
        div_le_div_of_nonneg_left hpos_num hxd_pos hxd
      calc _ ≤ (xqa / 2) * xqb / xd := le_trans hle hmon
        _ = (xqa * xqb) / (2 * xd) := by ring
    have pLo_sound (r : Nat) {x : ℝ} (hxpos : 0 < x) (hr : nToReal r ≤ x) :
        nToReal (pow7PlusLo r (if Nat.ble r S40 then
          Nat.shiftRight (Nat.add kHi (Nat.sub (Nat.shiftLeft 1 (Nat.sub 18 m)) 1)) (Nat.sub 18 m)
          else Nat.shiftRight kLo (Nat.sub 18 m)) m) ≤ x ^ k := by
      have hceil : ∃ M : Nat, x ≤ nToReal M := by
        obtain ⟨N, hN⟩ := exists_nat_gt (x * (2 : ℝ) ^ 40)
        refine ⟨N, ?_⟩; unfold nToReal; rw [le_div_iff₀ s40_pos]; exact le_of_lt hN
      obtain ⟨M, hM⟩ := hceil
      exact (nPowK_sound (a := ⟨r, M⟩) hm hkHi18 hxpos ⟨hr, hM⟩ hk).1
    have hq0p : 0 < qPt (v 0) 0 / 2 := by unfold qPt; positivity
    have hq1p : 0 < qPt (v 1) (v 2) / 2 := by unfold qPt; positivity
    have hq2p : 0 < qPt (v 3) (v 4) / 2 := by unfold qPt; positivity
    have hq3p : 0 < qPt (v 5) (v 6) / 2 := by unfold qPt; positivity
    have hr01p : 0 < rPair (v 0) 0 (v 1) (v 2) := by unfold rPair qPt; have := hnc.1; dsimp [px7, py7] at this; positivity
    have hr02p : 0 < rPair (v 0) 0 (v 3) (v 4) := by unfold rPair qPt; have := hnc.2.1; dsimp [px7, py7] at this; positivity
    have hr03p : 0 < rPair (v 0) 0 (v 5) (v 6) := by unfold rPair qPt; have := hnc.2.2.1; dsimp [px7, py7] at this; positivity
    have hr12p : 0 < rPair (v 1) (v 2) (v 3) (v 4) := by unfold rPair qPt; have := hnc.2.2.2.1; dsimp [px7, py7] at this; positivity
    have hr13p : 0 < rPair (v 1) (v 2) (v 5) (v 6) := by unfold rPair qPt; have := hnc.2.2.2.2.1; dsimp [px7, py7] at this; positivity
    have hr23p : 0 < rPair (v 3) (v 4) (v 5) (v 6) := by unfold rPair qPt; have := hnc.2.2.2.2.2; dsimp [px7, py7] at this; positivity
    have ht0 := pLo_sound _ hq0p (half_le q0 hq0_le)
    have ht1 := pLo_sound _ hq1p (half_le q1 hq1_le)
    have ht2 := pLo_sound _ hq2p (half_le q2 hq2_le)
    have ht3 := pLo_sound _ hq3p (half_le q3 hq3_le)
    have ht01 := pLo_sound _ hr01p (rPair_lo q0 q1 d01 hd01_pos hq0_le hq1_le hd01_ge (by simpa [px7, py7] using hnc.1))
    have ht02 := pLo_sound _ hr02p (rPair_lo q0 q2 d02 hd02_pos hq0_le hq2_le hd02_ge (by simpa [px7, py7] using hnc.2.1))
    have ht03 := pLo_sound _ hr03p (rPair_lo q0 q3 d03 hd03_pos hq0_le hq3_le hd03_ge (by simpa [px7, py7] using hnc.2.2.1))
    have ht12 := pLo_sound _ hr12p (rPair_lo q1 q2 d12 hd12_pos hq1_le hq2_le hd12_ge (by simpa [px7, py7] using hnc.2.2.2.1))
    have ht13 := pLo_sound _ hr13p (rPair_lo q1 q3 d13 hd13_pos hq1_le hq3_le hd13_ge (by simpa [px7, py7] using hnc.2.2.2.2.1))
    have ht23 := pLo_sound _ hr23p (rPair_lo q2 q3 d23 hd23_pos hq2_le hq3_le hd23_ge (by simpa [px7, py7] using hnc.2.2.2.2.2))
    have hble := nat_le_of_ble_true hchk
    have hltNat : fpUpper40 kLo kHi m <
        Nat.add (Nat.add (Nat.add (pow7PlusLo (Nat.shiftRight q0 1) (if Nat.ble (Nat.shiftRight q0 1) S40 then
          Nat.shiftRight (Nat.add kHi (Nat.sub (Nat.shiftLeft 1 (Nat.sub 18 m)) 1)) (Nat.sub 18 m) else Nat.shiftRight kLo (Nat.sub 18 m)) m)
          (pow7PlusLo (Nat.shiftRight q1 1) (if Nat.ble (Nat.shiftRight q1 1) S40 then
          Nat.shiftRight (Nat.add kHi (Nat.sub (Nat.shiftLeft 1 (Nat.sub 18 m)) 1)) (Nat.sub 18 m) else Nat.shiftRight kLo (Nat.sub 18 m)) m))
          (Nat.add (pow7PlusLo (Nat.shiftRight q2 1) (if Nat.ble (Nat.shiftRight q2 1) S40 then
          Nat.shiftRight (Nat.add kHi (Nat.sub (Nat.shiftLeft 1 (Nat.sub 18 m)) 1)) (Nat.sub 18 m) else Nat.shiftRight kLo (Nat.sub 18 m)) m)
          (pow7PlusLo (Nat.shiftRight q3 1) (if Nat.ble (Nat.shiftRight q3 1) S40 then
          Nat.shiftRight (Nat.add kHi (Nat.sub (Nat.shiftLeft 1 (Nat.sub 18 m)) 1)) (Nat.sub 18 m) else Nat.shiftRight kLo (Nat.sub 18 m)) m)))
        (Nat.add (Nat.add (Nat.add (pow7PlusLo (Nat.div (Nat.mul (Nat.shiftRight q0 1) q1) d01) (if Nat.ble (Nat.div (Nat.mul (Nat.shiftRight q0 1) q1) d01) S40 then
          Nat.shiftRight (Nat.add kHi (Nat.sub (Nat.shiftLeft 1 (Nat.sub 18 m)) 1)) (Nat.sub 18 m) else Nat.shiftRight kLo (Nat.sub 18 m)) m)
          (pow7PlusLo (Nat.div (Nat.mul (Nat.shiftRight q0 1) q2) d02) (if Nat.ble (Nat.div (Nat.mul (Nat.shiftRight q0 1) q2) d02) S40 then
          Nat.shiftRight (Nat.add kHi (Nat.sub (Nat.shiftLeft 1 (Nat.sub 18 m)) 1)) (Nat.sub 18 m) else Nat.shiftRight kLo (Nat.sub 18 m)) m))
          (Nat.add (pow7PlusLo (Nat.div (Nat.mul (Nat.shiftRight q0 1) q3) d03) (if Nat.ble (Nat.div (Nat.mul (Nat.shiftRight q0 1) q3) d03) S40 then
          Nat.shiftRight (Nat.add kHi (Nat.sub (Nat.shiftLeft 1 (Nat.sub 18 m)) 1)) (Nat.sub 18 m) else Nat.shiftRight kLo (Nat.sub 18 m)) m)
          (pow7PlusLo (Nat.div (Nat.mul (Nat.shiftRight q1 1) q2) d12) (if Nat.ble (Nat.div (Nat.mul (Nat.shiftRight q1 1) q2) d12) S40 then
          Nat.shiftRight (Nat.add kHi (Nat.sub (Nat.shiftLeft 1 (Nat.sub 18 m)) 1)) (Nat.sub 18 m) else Nat.shiftRight kLo (Nat.sub 18 m)) m)))
          (Nat.add (pow7PlusLo (Nat.div (Nat.mul (Nat.shiftRight q1 1) q3) d13) (if Nat.ble (Nat.div (Nat.mul (Nat.shiftRight q1 1) q3) d13) S40 then
          Nat.shiftRight (Nat.add kHi (Nat.sub (Nat.shiftLeft 1 (Nat.sub 18 m)) 1)) (Nat.sub 18 m) else Nat.shiftRight kLo (Nat.sub 18 m)) m)
          (pow7PlusLo (Nat.div (Nat.mul (Nat.shiftRight q2 1) q3) d23) (if Nat.ble (Nat.div (Nat.mul (Nat.shiftRight q2 1) q3) d23) S40 then
          Nat.shiftRight (Nat.add kHi (Nat.sub (Nat.shiftLeft 1 (Nat.sub 18 m)) 1)) (Nat.sub 18 m) else Nat.shiftRight kLo (Nat.sub 18 m)) m))) := by
      exact Nat.lt_of_succ_le hble
    have hltReal := nToReal_lt_mono hltNat
    simp only [nToReal_add] at hltReal
    have hsum : nToReal (fpUpper40 kLo kHi m) < FkStereo7 k v := by
      unfold FkStereo7; dsimp only [px7, py7]; linarith
    exact lt_of_le_of_lt hfp hsum

private lemma zPos_sound {b : Bool} {m : Nat} (h : zPos b m = true) : 0 < zToReal b m := by
  unfold zPos at h
  cases b
  · have hne : m ≠ 0 := by intro h0; subst h0; simp at h
    simp only [zToReal, Bool.false_eq_true, ↓reduceIte]
    rw [← nToReal_zero]; exact nToReal_lt_mono (Nat.pos_of_ne_zero hne)
  · simp at h

private lemma zNegB_sound {b : Bool} {m : Nat} (h : zNegB b m = true) : zToReal b m < 0 := by
  unfold zNegB at h
  cases b
  · simp at h
  · have hne : m ≠ 0 := by intro h0; subst h0; simp at h
    simp only [zToReal, ↓reduceIte]
    have hpos : 0 < nToReal m := by rw [← nToReal_zero]; exact nToReal_lt_mono (Nat.pos_of_ne_zero hne)
    linarith

private lemma evalPairCont_sound {kLo kHi m : Nat} {k : ℝ}
    {kIv hq : NIv} {lq xi yi xj yj p : ZIv} {isY : Bool}
    {rxi ryi rxj ryj : ℝ}
    (hm : m ≤ 18) (hkHi : kHi ≤ 2 ^ 18) (hk : kIvContains kLo kHi k)
    (hkIv : kIv.contains k) (hhq : hq.contains (qPt rxi ryi / 2))
    (hlq : lq.contains (2 * (if isY then ryi else rxi) / qPt rxi ryi))
    (hxi : xi.contains rxi) (hyi : yi.contains ryi)
    (hxj : xj.contains rxj) (hyj : yj.contains ryj)
    (hp : evalPairCont kLo kHi m kIv hq lq xi yi isY xj yj = some p) :
    p.contains (k * (rPair rxi ryi rxj ryj) ^ k *
      (2 * (if isY then ryi else rxi) / qPt rxi ryi - 2 * (if isY then ryi - ryj else rxi - rxj) / d2Pt rxi ryi rxj ryj)) := by
  unfold evalPairCont at hp; dsimp only [forceN, forceZ] at hp
  set dx := zSubIv xi xj; set dy := zSubIv yi yj
  set d2 := nAdd (zSqToN dx) (zSqToN dy)
  by_cases hd0 : Nat.beq d2.lo 0 = true
  · rw [ite_eq_left hd0] at hp; cases hp
  · rw [ite_eq_right hd0] at hp; injection hp with hp'; subst hp'
    have h1c : (⟨S40, S40⟩ : NIv).contains 1 := by simp [NIv.contains, nToReal_S40]
    have hd2_lo : 0 < d2.lo := Nat.pos_of_ne_zero (by simpa using hd0)
    have hdx : dx.contains (rxi - rxj) := zSubIv_sound hxi hxj
    have hdy : dy.contains (ryi - ryj) := zSubIv_sound hyi hyj
    have hd2c : d2.contains (d2Pt rxi ryi rxj ryj) := nAdd_sound (zSqToN_sound hdx) (zSqToN_sound hdy)
    have hd2_pos : 0 < d2Pt rxi ryi rxj ryj :=
      lt_of_lt_of_le (by rw [← nToReal_zero]; exact nToReal_lt_mono hd2_lo) hd2c.1
    have hqj : (nAdd ⟨S40, S40⟩ (nAdd (zSqToN xj) (zSqToN yj))).contains (qPt rxj ryj) := by
      have h := nAdd_sound h1c (nAdd_sound (zSqToN_sound hxj) (zSqToN_sound hyj))
      unfold qPt; convert h using 1; ring
    have hid2 : (nInv d2).contains (1 / d2Pt rxi ryi rxj ryj) := nInv_sound hd2_lo hd2c
    have hr : (nMul (nMul hq (nAdd ⟨S40, S40⟩ (nAdd (zSqToN xj) (zSqToN yj)))) (nInv d2)).contains (rPair rxi ryi rxj ryj) := by
      have h := nMul_sound (nMul_sound hhq hqj) hid2
      unfold rPair; convert h using 1; ring
    have hT : (nPowK _ kLo kHi m).contains ((rPair rxi ryi rxj ryj) ^ k) :=
      nPowK_sound hm hkHi (by unfold rPair qPt; positivity) hr hk
    have hdc : (if isY then dy else dx).contains (if isY then ryi - ryj else rxi - rxj) := by
      cases isY <;> simpa
    have hsub : (nMulZ (nScale 2 (nInv d2)) (if isY then dy else dx)).contains
        (2 * (if isY then ryi - ryj else rxi - rxj) / d2Pt rxi ryi rxj ryj) := by
      have h := nMulZ_sound (nScale_sound 2 hid2) hdc
      convert h using 1; push_cast; ring
    exact nMulZ_sound (nMul_sound hkIv hT) (zSubIv_sound hlq hsub)

private lemma evalPt_grad_sound {kLo kHi m : Nat} {k : ℝ}
    {xi yi xA yA xB yB xC yC : ZIv} {isY : Bool}
    {rxi ryi rxA ryA rxB ryB rxC ryC : ℝ}
    (hm : m ≤ 18) (hkHi : kHi ≤ 2 ^ 18) (hk : kIvContains kLo kHi k)
    (hxi : xi.contains rxi) (hyi : yi.contains ryi)
    (hxA : xA.contains rxA) (hyA : yA.contains ryA)
    (hxB : xB.contains rxB) (hyB : yB.contains ryB)
    (hxC : xC.contains rxC) (hyC : yC.contains ryC)
    (hchk : evalPtCont kLo kHi m xi yi isY xA yA xB yB xC yC = true) :
    let rc := if isY then ryi else rxi
    let qi := qPt rxi ryi
    let term (rx ry : ℝ) : ℝ :=
      let dc := if isY then ryi - ry else rxi - rx
      k * (rPair rxi ryi rx ry) ^ k * (2 * rc / qi - 2 * dc / d2Pt rxi ryi rx ry)
    (2 * k * (qi / 2) ^ k / qi * rc) + term rxA ryA + term rxB ryB + term rxC ryC ≠ 0 := by
  unfold evalPtCont at hchk
  dsimp only [forceN, forceZ] at hchk
  set kIv := kToNIv kLo kHi
  set qi := nAdd ⟨S40, S40⟩ (nAdd (zSqToN xi) (zSqToN yi))
  set iq := nInv qi
  set hq := nDiv2 qi
  set coordIv := if isY then yi else xi
  set lq := nMulZ (nScale 2 iq) coordIv
  set Ti := nPowK hq kLo kHi m
  set gSelf := nMulZ (nMul (nScale 2 kIv) (nMul Ti iq)) coordIv
  have h1c : (⟨S40, S40⟩ : NIv).contains 1 := by simp [NIv.contains, nToReal_S40]
  have hkIv : kIv.contains k := kToNIv_sound hk
  have hqi : qi.contains (qPt rxi ryi) := by
    have h := nAdd_sound h1c (nAdd_sound (zSqToN_sound hxi) (zSqToN_sound hyi))
    unfold qPt; convert h using 1; ring
  have hqi_lo : 0 < qi.lo := by change 0 < S40 + _; unfold S40; omega
  have hiq : iq.contains (1 / qPt rxi ryi) := nInv_sound hqi_lo hqi
  have hhq : hq.contains (qPt rxi ryi / 2) := nDiv2_sound hqi
  have hcoord : coordIv.contains (if isY then ryi else rxi) := by cases isY <;> simpa
  have hlq : lq.contains (2 * (if isY then ryi else rxi) / qPt rxi ryi) := by
    have h := nMulZ_sound (nScale_sound 2 hiq) hcoord
    convert h using 1; push_cast; ring
  have hTi : Ti.contains ((qPt rxi ryi / 2) ^ k) :=
    nPowK_sound hm hkHi (by unfold qPt; positivity) hhq hk
  have hgSelf : gSelf.contains (2 * k * (qPt rxi ryi / 2) ^ k / qPt rxi ryi * (if isY then ryi else rxi)) := by
    have h := nMulZ_sound (nMul_sound (nScale_sound 2 hkIv) (nMul_sound hTi hiq)) hcoord
    convert h using 1; push_cast; ring
  cases hA : evalPairCont kLo kHi m kIv hq lq xi yi isY xA yA with
  | none => rw [hA] at hchk; cases hchk
  | some pA =>
  cases hB : evalPairCont kLo kHi m kIv hq lq xi yi isY xB yB with
  | none => rw [hA, hB] at hchk; cases hchk
  | some pB =>
  cases hC : evalPairCont kLo kHi m kIv hq lq xi yi isY xC yC with
  | none => rw [hA, hB, hC] at hchk; cases hchk
  | some pC =>
  rw [hA, hB, hC] at hchk; dsimp only at hchk
  have hpA := evalPairCont_sound hm hkHi hk hkIv hhq hlq hxi hyi hxA hyA hA
  have hpB := evalPairCont_sound hm hkHi hk hkIv hhq hlq hxi hyi hxB hyB hB
  have hpC := evalPairCont_sound hm hkHi hk hkIv hhq hlq hxi hyi hxC hyC hC
  have hacc := zAddIv_sound (zAddIv_sound hgSelf hpA) (zAddIv_sound hpB hpC)
  have hval : (2 * k * (qPt rxi ryi / 2) ^ k / qPt rxi ryi * (if isY then ryi else rxi)) +
      (k * (rPair rxi ryi rxA ryA) ^ k * (2 * (if isY then ryi else rxi) / qPt rxi ryi - 2 * (if isY then ryi - ryA else rxi - rxA) / d2Pt rxi ryi rxA ryA)) +
      (k * (rPair rxi ryi rxB ryB) ^ k * (2 * (if isY then ryi else rxi) / qPt rxi ryi - 2 * (if isY then ryi - ryB else rxi - rxB) / d2Pt rxi ryi rxB ryB)) +
      (k * (rPair rxi ryi rxC ryC) ^ k * (2 * (if isY then ryi else rxi) / qPt rxi ryi - 2 * (if isY then ryi - ryC else rxi - rxC) / d2Pt rxi ryi rxC ryC)) =
      (2 * k * (qPt rxi ryi / 2) ^ k / qPt rxi ryi * (if isY then ryi else rxi) +
        k * (rPair rxi ryi rxA ryA) ^ k * (2 * (if isY then ryi else rxi) / qPt rxi ryi - 2 * (if isY then ryi - ryA else rxi - rxA) / d2Pt rxi ryi rxA ryA)) +
      (k * (rPair rxi ryi rxB ryB) ^ k * (2 * (if isY then ryi else rxi) / qPt rxi ryi - 2 * (if isY then ryi - ryB else rxi - rxB) / d2Pt rxi ryi rxB ryB) +
        k * (rPair rxi ryi rxC ryC) ^ k * (2 * (if isY then ryi else rxi) / qPt rxi ryi - 2 * (if isY then ryi - ryC else rxi - rxC) / d2Pt rxi ryi rxC ryC)) := by ring
  dsimp only
  rw [hval]
  rcases Bool.or_eq_true _ _ |>.mp hchk with hpos | hneg
  · exact ne_of_gt (lt_of_lt_of_le (zPos_sound hpos) hacc.1)
  · exact ne_of_lt (lt_of_le_of_lt hacc.2 (zNegB_sound hneg))

private lemma rPair_symm (x1 y1 x2 y2 : ℝ) : rPair x1 y1 x2 y2 = rPair x2 y2 x1 y1 := by
  unfold rPair d2Pt; ring

private lemma d2Pt_symm (x1 y1 x2 y2 : ℝ) : d2Pt x1 y1 x2 y2 = d2Pt x2 y2 x1 y1 := by
  unfold d2Pt; ring

/-- Soundness of `checkGrad1Cont`: if `checkGrad1Cont B kLo kHi coord m = true`, then EVERY `(k, v)` in
    `[7 + kLo/2^18, 7 + kHi/2^18] × B` has `gradFk_7 k v ⟨coord, _⟩ ≠ 0` (cannot be a local minimum)! -/
theorem checkGrad1Cont_sound {B : Box40} {kLo kHi coord m : Nat} {k : ℝ} {v : Fin 7 → ℝ}
    (hm : m ≤ 18) (hkHi : kHi ≤ K_MAX_18)
    (hk : kIvContains kLo kHi k) (hv : B.contains v)
    (hchk : checkGrad1Cont B kLo kHi coord m = true) :
    ∃ idx : Fin 7, gradFk_7 k v idx ≠ 0 := by
  have hkHi18 : kHi ≤ 2 ^ 18 := by unfold K_MAX_18 at hkHi; omega
  have hzero : (⟨false, 0, false, 0⟩ : ZIv).contains 0 := by simp [ZIv.contains, zToReal, nToReal_zero]
  match coord with
  | 0 =>
    refine ⟨0, ?_⟩
    have hne := evalPt_grad_sound (isY := false) hm hkHi18 hk hv.1 hzero hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1 hv.2.2.2.2.2.1 hv.2.2.2.2.2.2 (by exact hchk)
    convert hne using 1
    dsimp only [gradFk_7, singleGrad7, pairGrad7, ixIdx, iyIdx, px7, py7, pDpsi, lqGx, lqGy]
    simp only [Fin.isValue, Fin.reduceEq, Option.some.injEq, reduceCtorEq, ite_true, ite_false, add_zero, zero_add]
  | 1 =>
    refine ⟨1, ?_⟩
    have hne := evalPt_grad_sound (isY := false) hm hkHi18 hk hv.2.1 hv.2.2.1 hv.1 hzero hv.2.2.2.1 hv.2.2.2.2.1 hv.2.2.2.2.2.1 hv.2.2.2.2.2.2 (by exact hchk)
    convert hne using 1
    dsimp only [gradFk_7, singleGrad7, pairGrad7, ixIdx, iyIdx, px7, py7, pDpsi, lqGx, lqGy]
    simp only [Fin.isValue, Fin.reduceEq, Option.some.injEq, reduceCtorEq, ite_true, ite_false, add_zero, zero_add]
    rw [rPair_symm (v 1) (v 2) (v 0) 0, d2Pt_symm (v 1) (v 2) (v 0) 0]; ring
  | 2 =>
    refine ⟨2, ?_⟩
    have hne := evalPt_grad_sound (isY := true) hm hkHi18 hk hv.2.1 hv.2.2.1 hv.1 hzero hv.2.2.2.1 hv.2.2.2.2.1 hv.2.2.2.2.2.1 hv.2.2.2.2.2.2 (by exact hchk)
    convert hne using 1
    dsimp only [gradFk_7, singleGrad7, pairGrad7, ixIdx, iyIdx, px7, py7, pDpsi, lqGx, lqGy]
    simp only [Fin.isValue, Fin.reduceEq, Option.some.injEq, reduceCtorEq, ite_true, ite_false, add_zero, zero_add]
    rw [rPair_symm (v 1) (v 2) (v 0) 0, d2Pt_symm (v 1) (v 2) (v 0) 0]; ring
  | 3 =>
    refine ⟨3, ?_⟩
    have hne := evalPt_grad_sound (isY := false) hm hkHi18 hk hv.2.2.2.1 hv.2.2.2.2.1 hv.1 hzero hv.2.1 hv.2.2.1 hv.2.2.2.2.2.1 hv.2.2.2.2.2.2 (by exact hchk)
    convert hne using 1
    dsimp only [gradFk_7, singleGrad7, pairGrad7, ixIdx, iyIdx, px7, py7, pDpsi, lqGx, lqGy]
    simp only [Fin.isValue, Fin.reduceEq, Option.some.injEq, reduceCtorEq, ite_true, ite_false, add_zero, zero_add]
    rw [rPair_symm (v 3) (v 4) (v 0) 0, d2Pt_symm (v 3) (v 4) (v 0) 0,
        rPair_symm (v 3) (v 4) (v 1) (v 2), d2Pt_symm (v 3) (v 4) (v 1) (v 2)]; ring
  | 4 =>
    refine ⟨4, ?_⟩
    have hne := evalPt_grad_sound (isY := true) hm hkHi18 hk hv.2.2.2.1 hv.2.2.2.2.1 hv.1 hzero hv.2.1 hv.2.2.1 hv.2.2.2.2.2.1 hv.2.2.2.2.2.2 (by exact hchk)
    convert hne using 1
    dsimp only [gradFk_7, singleGrad7, pairGrad7, ixIdx, iyIdx, px7, py7, pDpsi, lqGx, lqGy]
    simp only [Fin.isValue, Fin.reduceEq, Option.some.injEq, reduceCtorEq, ite_true, ite_false, add_zero, zero_add]
    rw [rPair_symm (v 3) (v 4) (v 0) 0, d2Pt_symm (v 3) (v 4) (v 0) 0,
        rPair_symm (v 3) (v 4) (v 1) (v 2), d2Pt_symm (v 3) (v 4) (v 1) (v 2)]; ring
  | 5 =>
    refine ⟨5, ?_⟩
    have hne := evalPt_grad_sound (isY := false) hm hkHi18 hk hv.2.2.2.2.2.1 hv.2.2.2.2.2.2 hv.1 hzero hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1 (by exact hchk)
    convert hne using 1
    dsimp only [gradFk_7, singleGrad7, pairGrad7, ixIdx, iyIdx, px7, py7, pDpsi, lqGx, lqGy]
    simp only [Fin.isValue, Fin.reduceEq, Option.some.injEq, reduceCtorEq, ite_true, ite_false, add_zero, zero_add]
    rw [rPair_symm (v 5) (v 6) (v 0) 0, d2Pt_symm (v 5) (v 6) (v 0) 0,
        rPair_symm (v 5) (v 6) (v 1) (v 2), d2Pt_symm (v 5) (v 6) (v 1) (v 2),
        rPair_symm (v 5) (v 6) (v 3) (v 4), d2Pt_symm (v 5) (v 6) (v 3) (v 4)]; ring
  | 6 =>
    refine ⟨6, ?_⟩
    have hne := evalPt_grad_sound (isY := true) hm hkHi18 hk hv.2.2.2.2.2.1 hv.2.2.2.2.2.2 hv.1 hzero hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1 (by exact hchk)
    convert hne using 1
    dsimp only [gradFk_7, singleGrad7, pairGrad7, ixIdx, iyIdx, px7, py7, pDpsi, lqGx, lqGy]
    simp only [Fin.isValue, Fin.reduceEq, Option.some.injEq, reduceCtorEq, ite_true, ite_false, add_zero, zero_add]
    rw [rPair_symm (v 5) (v 6) (v 0) 0, d2Pt_symm (v 5) (v 6) (v 0) 0,
        rPair_symm (v 5) (v 6) (v 1) (v 2), d2Pt_symm (v 5) (v 6) (v 1) (v 2),
        rPair_symm (v 5) (v 6) (v 3) (v 4), d2Pt_symm (v 5) (v 6) (v 3) (v 4)]; ring
  | _ + 7 => unfold checkGrad1Cont at hchk; dsimp only [forceN] at hchk; cases hchk

/-! ## Section 5: End-to-End Real-Valued Elimination of All 32 Continuous-`s` Outer Leaves -/

/-- **End-to-End Real-Valued Soundness of `BenchOuter32` across ALL `s ∈ [15 + 25/512, 16]`:**
    For EVERY one of the 32 real outer leaves `e ∈ BenchOuter32.all32Boxes`, EVERY continuous real
    `s ∈ [15 + 25/512, 16]` (`k = s / 2`), and EVERY non-colliding configuration `v ∈ e.box`,
    either `v` is strictly beaten by a Square Pyramid `fpCP q` (`q ∈ (0, 1)`) OR `gradFk_7 (s/2) v ≠ 0`! -/
theorem bench32_all_continuous_s_eliminated :
    ∀ e ∈ RieszContinuousS.BenchOuter32.all32Boxes,
      ∀ s : ℝ, (15 : ℝ) + 25 / 512 ≤ s → s ≤ 16 →
      ∀ v : Fin 7 → ℝ, e.2.2.contains v → NonColliding7 v →
        (∃ q : ℝ, 0 < q ∧ q < 1 ∧ FkStereo7 (s / 2) (fpCP q) < FkStereo7 (s / 2) v) ∨
        (∃ idx : Fin 7, gradFk_7 (s / 2) v idx ≠ 0) := by
  intro e he s hsLo hsHi v hv hnc
  have hk : kIvContains K_BASE_18 K_MAX_18 (s / 2) := by
    unfold kIvContains K_BASE_18 K_MAX_18; constructor <;> linarith
  have h1 : RieszContinuousS.BenchOuter32.checkOne 0 e = true :=
    List.all_eq_true.mp RieszContinuousS.BenchOuter32.bench32_m0_zero_sqrt e he
  unfold RieszContinuousS.BenchOuter32.checkOne at h1
  cases he1 : e.1
  · simp only [he1, Bool.false_eq_true, ↓reduceIte] at h1
    exact Or.inr (checkGrad1Cont_sound (by norm_num) le_rfl hk hv h1)
  · simp only [he1, ↓reduceIte] at h1
    exact Or.inl (checkNatCont_sound (by norm_num) le_rfl le_rfl hk hv hnc h1)

end RieszContinuousS.FastSoundCont
