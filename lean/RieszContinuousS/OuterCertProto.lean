import RieszContinuousS.ContinuousEnergy
import RieszContinuousS.KernelRfl

/-!
# RieszContinuousS.OuterCertProto

**Pure-Kernel Continuous-`s` Outer-Box Certificate Soundness & Benchmark (`0 sorry`, `0 native_decide`).**

Provides:
1. `FkStereo7_fpCP_eq`: exact closed-form energy of the Square Pyramid `fpCP q` for ANY `q ∈ (0, 1)`
   and ANY real `k`:
   `FkStereo7 k (fpCP q) = 4 * (1 / (1 - q^2))^k + 2 * (1 / (2*(1 - q^2)))^k + 4 * (1 / (1 + q))^k`.
2. `fkStereo7_iv` + `fkStereo7_iv_sound`: rigorous `fRpowSharp`-based lower/upper enclosure of
   `FkStereo7 k v` across any continuous 8D box `(k, v) ∈ kIv × B`.
3. `gradFk_iv` + `gradFk_iv_sound`: rigorous `fRpowSharp`-based coordinate gradient enclosure
   (touching ONLY the 4 terms incident to coordinate `m`!).
4. `checkOuterLeaf` + `outerLeaf_sound`: proves that every certified outer leaf (`NAT` or `GRD`)
   eliminates every `(k, v) ∈ kIv × B` (either strictly beaten by a feasible Square Pyramid `fpCP q0`,
   or non-stationary `gradFk_7 k v m ≠ 0`).
5. Pure-kernel `#kernel_rfl` verification of `32` real continuous-`s` outer leaves (`16 NAT + 16 GRD`),
   each covering the **entire** continuous real interval `s ∈ [15 + 25/512, 16]` in a single leaf,
   providing an exact measured throughput baseline for full 8D `CertTree` Lean replay.
-/

namespace RieszContinuousS.OuterCertProto

open RieszContinuousS.RigorousExpLog
open RieszContinuousS.ContinuousEnergy

/-! ## Section 1: Exact Closed-Form Square Pyramid Energy `FkStereo7 k (fpCP q)` -/

noncomputable def fpEnergyFormula (k q : ℝ) : ℝ :=
  4 * (1 / (1 - q ^ 2)) ^ k + 2 * (1 / (2 * (1 - q ^ 2))) ^ k + 4 * (1 / (1 + q)) ^ k

theorem FkStereo7_fpCP_eq {k q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    FkStereo7 k (fpCP q) = fpEnergyFormula k q := by
  have h1mq_pos : 0 < 1 - q := by linarith
  have h1pq_pos : 0 < 1 + q := by linarith
  have h1mq2_pos : 0 < 1 - q ^ 2 := by nlinarith
  have h1pq2_pos : 0 < 1 + q ^ 2 := by positivity
  set s := Real.sqrt (1 - q ^ 2)
  set t := Real.sqrt (1 + q ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1mq2_pos
  have ht_pos : 0 < t := Real.sqrt_pos.mpr h1pq2_pos
  have hs_sq : s ^ 2 = 1 - q ^ 2 := Real.sq_sqrt (le_of_lt h1mq2_pos)
  have ht_sq : t ^ 2 = 1 + q ^ 2 := Real.sq_sqrt (le_of_lt h1pq2_pos)
  have hs4 : s ^ 4 = (1 - q ^ 2) ^ 2 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs_sq]
  have ht4 : t ^ 4 = (1 + q ^ 2) ^ 2 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht_sq]
  have hs : s ≠ 0 := ne_of_gt hs_pos
  have ht : t ≠ 0 := ne_of_gt ht_pos
  have h1pq : 1 + q ≠ 0 := ne_of_gt h1pq_pos
  have h1mq2 : 1 - q ^ 2 ≠ 0 := ne_of_gt h1mq2_pos
  have hq0' : qPt (t / s) 0 = 2 / (1 - q ^ 2) := by
    unfold qPt; field_simp [hs, h1mq2]; ring_nf; simp only [hs_sq, ht_sq]; ring
  have hq1' : qPt (-s / t) (-2 * q / (s * t)) = 2 / (1 - q ^ 2) := by
    unfold qPt; field_simp [hs, ht, h1mq2]; ring_nf; simp only [hs4, ht4, hs_sq, ht_sq]; ring
  have hq2' : qPt (q ^ 2 / (s * t)) (-q / (s * t)) = 1 / (1 - q ^ 2) := by
    unfold qPt; field_simp [hs, ht, h1mq2]; ring_nf; simp only [hs4, ht4, hs_sq, ht_sq]; ring
  have hq3' : qPt (-q * s / (t * (1 + q))) (s / (t * (1 + q))) = 2 / (1 + q) := by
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
  have hr_n0 : qPt (t / s) 0 / 2 = 1 / (1 - q ^ 2) := by rw [hq0']; ring
  have hr_n1 : qPt (-s / t) (-2 * q / (s * t)) / 2 = 1 / (1 - q ^ 2) := by rw [hq1']; ring
  have hr_n2 : qPt (q ^ 2 / (s * t)) (-q / (s * t)) / 2 = 1 / (2 * (1 - q ^ 2)) := by rw [hq2']; field_simp [h1mq2]
  have hr_n3 : qPt (-q * s / (t * (1 + q))) (s / (t * (1 + q))) / 2 = 1 / (1 + q) := by rw [hq3']; field_simp [h1pq]
  have hr_01 : rPair (t / s) 0 (-s / t) (-2 * q / (s * t)) = 1 / (2 * (1 - q ^ 2)) := by
    unfold rPair; rw [hq0', hq1', hd01]; field_simp [h1mq2]; ring
  have hr_02 : rPair (t / s) 0 (q ^ 2 / (s * t)) (-q / (s * t)) = 1 / (1 - q ^ 2) := by
    unfold rPair; rw [hq0', hq2', hd02]; field_simp [h1mq2]
  have hr_03 : rPair (t / s) 0 (-q * s / (t * (1 + q))) (s / (t * (1 + q))) = 1 / (1 + q) := by
    unfold rPair; rw [hq0', hq3', hd03]; field_simp [h1pq, h1mq2]
  have hr_12 : rPair (-s / t) (-2 * q / (s * t)) (q ^ 2 / (s * t)) (-q / (s * t)) = 1 / (1 - q ^ 2) := by
    unfold rPair; rw [hq1', hq2', hd12]; field_simp [h1mq2]
  have hr_13 : rPair (-s / t) (-2 * q / (s * t)) (-q * s / (t * (1 + q))) (s / (t * (1 + q))) = 1 / (1 + q) := by
    unfold rPair; rw [hq1', hq3', hd13]; field_simp [h1pq, h1mq2]
  have hr_23 : rPair (q ^ 2 / (s * t)) (-q / (s * t)) (-q * s / (t * (1 + q))) (s / (t * (1 + q))) = 1 / (1 + q) := by
    unfold rPair; rw [hq2', hq3', hd23]; field_simp [h1pq, h1mq2]
  have hs_def : Real.sqrt (1 - q ^ 2) = s := rfl
  have ht_def : Real.sqrt (1 + q ^ 2) = t := rfl
  unfold FkStereo7 fpEnergyFormula
  simp only [px7, py7, fpCP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    hs_def, ht_def, hr_n0, hr_n1, hr_n2, hr_n3, hr_01, hr_02, hr_03, hr_12, hr_13, hr_23]
  ring

/-! ## Section 2: Certified Interval Reference Upper Bound & Natural Energy Lower Bound -/

def fpEnergyUpper_iv (kIv : FInt) (q0 : Int) : Option FInt :=
  if !(decide (0 < q0 ∧ q0 < FScale)) then none
  else
    let qIv : FInt := (q0, q0)
    let oneSubQ2 := fSub fOne (fSq qIv)
    if oneSubQ2.1 ≤ 0 then none
    else
      let i1mq2 := fInvPos oneSubQ2
      let i1pq := fInvPos (fAdd fOne qIv)
      match fRpowSharp i1mq2 kIv, fRpowSharp (fDiv2 i1mq2) kIv, fRpowSharp i1pq kIv with
      | some a, some b, some c =>
        some (fAdd (fAdd (fScaleInt 4 a) (fScaleInt 2 b)) (fScaleInt 4 c))
      | _, _, _ => none

lemma fpEnergyUpper_iv_sound {kIv : FInt} {q0 : Int} {r : FInt} {k : ℝ}
    (hk : kIv.contains k) (heq : fpEnergyUpper_iv kIv q0 = some r) :
    0 < fToReal q0 ∧ fToReal q0 < 1 ∧ r.contains (FkStereo7 k (fpCP (fToReal q0))) := by
  unfold fpEnergyUpper_iv at heq; dsimp only at heq
  by_cases hq : 0 < q0 ∧ q0 < FScale
  · simp only [decide_eq_true hq, Bool.not_true, Bool.false_eq_true, ite_false] at heq
    set oneSubQ2 := fSub fOne (fSq (q0, q0))
    by_cases h1m : oneSubQ2.1 ≤ 0
    · rw [if_pos h1m] at heq; cases heq
    · rw [if_neg h1m] at heq
      have h1m_pos : 0 < oneSubQ2.1 := not_le.mp h1m
      have hq0_pos : 0 < fToReal q0 := fToReal_pos_of_pos hq.1
      have hq0_lt1 : fToReal q0 < 1 := by
        have : fToReal q0 < fToReal FScale := by
          unfold fToReal; exact div_lt_div_of_pos_right (by exact_mod_cast hq.2) fScale_pos
        rwa [fToReal_one] at this
      have hqC : FInt.contains (q0, q0) (fToReal q0) := fConst_sound q0
      have h1pq_pos : 0 < (fAdd fOne (q0, q0)).1 := by
        show 0 < FScale + q0; unfold FScale; omega
      have h1mq2C : oneSubQ2.contains (1 - (fToReal q0) ^ 2) :=
        fSub_sound fOne_sound (fSq_sound hqC)
      have hi1mq2 : (fInvPos oneSubQ2).contains (1 / (1 - (fToReal q0) ^ 2)) := by
        rw [one_div]; exact fInvPos_sound h1m_pos h1mq2C
      have hi2mq2 : (fDiv2 (fInvPos oneSubQ2)).contains (1 / (2 * (1 - (fToReal q0) ^ 2))) := by
        have h1mq2_ne : 1 - (fToReal q0) ^ 2 ≠ 0 := by nlinarith
        convert fDiv2_sound hi1mq2 using 1; field_simp [h1mq2_ne]
      have hi1pq : (fInvPos (fAdd fOne (q0, q0))).contains (1 / (1 + fToReal q0)) := by
        rw [one_div]; exact fInvPos_sound h1pq_pos (fAdd_sound fOne_sound hqC)
      cases ha : fRpowSharp (fInvPos oneSubQ2) kIv with
      | none => rw [ha] at heq; cases heq
      | some a =>
        rw [ha] at heq
        cases hb : fRpowSharp (fDiv2 (fInvPos oneSubQ2)) kIv with
        | none => rw [hb] at heq; cases heq
        | some b =>
          rw [hb] at heq
          cases hc : fRpowSharp (fInvPos (fAdd fOne (q0, q0))) kIv with
          | none => rw [hc] at heq; cases heq
          | some c =>
            rw [hc] at heq; cases heq
            refine ⟨hq0_pos, hq0_lt1, ?_⟩
            rw [FkStereo7_fpCP_eq hq0_pos hq0_lt1]; unfold fpEnergyFormula
            have hA := fRpowSharp_sound ha hi1mq2 hk
            have hB := fRpowSharp_sound hb hi2mq2 hk
            have hC := fRpowSharp_sound hc hi1pq hk
            convert fAdd_sound (fAdd_sound (fScaleInt_sound 4 hA) (fScaleInt_sound 2 hB))
              (fScaleInt_sound 4 hC) using 1
  · simp only [decide_eq_false hq, Bool.not_false, ite_true] at heq; cases heq

def fPairTerm (kIv : FInt) (B : Box7) (i j : Fin 4) : Option FInt :=
  let x1 := pxIv B i; let y1 := pyIv B i; let x2 := pxIv B j; let y2 := pyIv B j
  let d2 := fD2Pt x1 y1 x2 y2
  if d2.1 ≤ 0 then none
  else
    let r := fMul (fMul (fDiv2 (fQPt x1 y1)) (fQPt x2 y2)) (fInvPos d2)
    fRpowSharp r kIv

lemma fPairTerm_sound {kIv : FInt} {B : Box7} {i j : Fin 4} {r : FInt} {k : ℝ} {v : Fin 7 → ℝ}
    (hk : kIv.contains k) (hv : BoxContains B v) (heq : fPairTerm kIv B i j = some r) :
    r.contains ((rPair (px7 v i) (py7 v i) (px7 v j) (py7 v j)) ^ k) := by
  unfold fPairTerm at heq; dsimp only at heq
  set x1 := pxIv B i; set y1 := pyIv B i; set x2 := pxIv B j; set y2 := pyIv B j
  set d2 := fD2Pt x1 y1 x2 y2
  by_cases hd0 : d2.1 ≤ 0
  · rw [if_pos hd0] at heq; cases heq
  · rw [if_neg hd0] at heq
    have hdpos : 0 < d2.1 := not_le.mp hd0
    have hq1 := fQPt_sound (pxIv_sound hv i) (pyIv_sound hv i)
    have hq2 := fQPt_sound (pxIv_sound hv j) (pyIv_sound hv j)
    have hid2 := fInvPos_sound hdpos (fD2Pt_sound (pxIv_sound hv i) (pyIv_sound hv i) (pxIv_sound hv j) (pyIv_sound hv j))
    have hrc : (fMul (fMul (fDiv2 (fQPt x1 y1)) (fQPt x2 y2)) (fInvPos d2)).contains
        (rPair (px7 v i) (py7 v i) (px7 v j) (py7 v j)) := by
      have h := fMul_sound (fMul_sound (fDiv2_sound hq1) hq2) hid2
      unfold rPair; convert h using 1; ring
    exact fRpowSharp_sound heq hrc hk

def fkStereo7_iv (kIv : FInt) (B : Box7) : Option FInt := do
  let n0 ← fRpowSharp (fDiv2 (fQPt (pxIv B 0) (pyIv B 0))) kIv
  let n1 ← fRpowSharp (fDiv2 (fQPt (pxIv B 1) (pyIv B 1))) kIv
  let n2 ← fRpowSharp (fDiv2 (fQPt (pxIv B 2) (pyIv B 2))) kIv
  let n3 ← fRpowSharp (fDiv2 (fQPt (pxIv B 3) (pyIv B 3))) kIv
  let p01 ← fPairTerm kIv B 0 1
  let p02 ← fPairTerm kIv B 0 2
  let p03 ← fPairTerm kIv B 0 3
  let p12 ← fPairTerm kIv B 1 2
  let p13 ← fPairTerm kIv B 1 3
  let p23 ← fPairTerm kIv B 2 3
  return fAdd (fAdd (fAdd (fAdd (fAdd (fAdd (fAdd (fAdd (fAdd n0 n1) n2) n3) p01) p02) p03) p12) p13) p23

lemma fkStereo7_iv_sound {kIv : FInt} {B : Box7} {r : FInt} {k : ℝ} {v : Fin 7 → ℝ}
    (hk : kIv.contains k) (hv : BoxContains B v) (heq : fkStereo7_iv kIv B = some r) :
    r.contains (FkStereo7 k v) := by
  unfold fkStereo7_iv at heq
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at heq
  rcases heq with ⟨n0, hn0, n1, hn1, n2, hn2, n3, hn3, p01, hp01, p02, hp02, p03, hp03, p12, hp12, p13, hp13, p23, hp23, rfl⟩
  have hN : ∀ i : Fin 4, ∀ t : FInt,
      fRpowSharp (fDiv2 (fQPt (pxIv B i) (pyIv B i))) kIv = some t →
      t.contains ((qPt (px7 v i) (py7 v i) / 2) ^ k) := fun i t ht =>
    fRpowSharp_sound ht (fDiv2_sound (fQPt_sound (pxIv_sound hv i) (pyIv_sound hv i))) hk
  unfold FkStereo7
  exact fAdd_sound (fAdd_sound (fAdd_sound (fAdd_sound (fAdd_sound (fAdd_sound (fAdd_sound
    (fAdd_sound (fAdd_sound (hN 0 n0 hn0) (hN 1 n1 hn1)) (hN 2 n2 hn2)) (hN 3 n3 hn3))
    (fPairTerm_sound hk hv hp01)) (fPairTerm_sound hk hv hp02))
    (fPairTerm_sound hk hv hp03)) (fPairTerm_sound hk hv hp12))
    (fPairTerm_sound hk hv hp13)) (fPairTerm_sound hk hv hp23)

/-! ## Section 3: Sparse Coordinate-Gradient Interval Enclosure (`4` `fRpowSharp` calls per leaf!) -/

def singleGrad7_iv (kIv : FInt) (B : Box7) (i : Fin 4) (m : Fin 7) : Option FInt :=
  if m != ixIdx i && some m != iyIdx i then some fZero
  else
    let x := pxIv B i; let y := pyIv B i
    let q := fQPt x y
    match fRpowSharp (fDiv2 q) kIv with
    | none => none
    | some T =>
      let c1 := fMul (fScaleInt 2 kIv) (fMul T (fInvPos q))
      some (fAdd (if m = ixIdx i then fMul c1 x else fZero)
                 (if some m = iyIdx i then fMul c1 y else fZero))

lemma singleGrad7_iv_sound {kIv : FInt} {B : Box7} {i : Fin 4} {m : Fin 7} {r : FInt}
    {k : ℝ} {v : Fin 7 → ℝ}
    (hk : kIv.contains k) (hv : BoxContains B v) (heq : singleGrad7_iv kIv B i m = some r) :
    r.contains (singleGrad7 k v i m) := by
  unfold singleGrad7_iv at heq; dsimp only at heq
  by_cases hskip : (m != ixIdx i && some m != iyIdx i) = true
  · rw [if_pos hskip] at heq; cases heq
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hskip
    unfold singleGrad7; dsimp only; rw [if_neg hskip.1, if_neg hskip.2, add_zero]; exact fZero_sound
  · rw [if_neg hskip] at heq
    cases hr : fRpowSharp (fDiv2 (fQPt (pxIv B i) (pyIv B i))) kIv with
    | none => rw [hr] at heq; cases heq
    | some T =>
      rw [hr] at heq; cases heq
      have hx := pxIv_sound hv i; have hy := pyIv_sound hv i
      have hq := fQPt_sound hx hy
      have hinv := fInvPos_sound (fQPt_pos (pxIv B i) (pyIv B i)) hq
      have hT := fRpowSharp_sound hr (fDiv2_sound hq) hk
      have hc1 : (fMul (fScaleInt 2 kIv) (fMul T (fInvPos (fQPt (pxIv B i) (pyIv B i))))).contains
          (2 * k * (qPt (px7 v i) (py7 v i) / 2) ^ k / qPt (px7 v i) (py7 v i)) := by
        have h := fMul_sound (fScaleInt_sound 2 hk) (fMul_sound hT hinv)
        convert h using 1; push_cast; ring
      unfold singleGrad7
      refine fAdd_sound ?_ ?_
      · split_ifs
        · exact fMul_sound hc1 hx
        · exact fZero_sound
      · split_ifs
        · exact fMul_sound hc1 hy
        · exact fZero_sound

def pairGrad7_iv (kIv : FInt) (B : Box7) (i j : Fin 4) (m : Fin 7) : Option FInt :=
  if m != ixIdx i && some m != iyIdx i && m != ixIdx j && some m != iyIdx j then some fZero
  else
    let x1 := pxIv B i; let y1 := pyIv B i; let x2 := pxIv B j; let y2 := pyIv B j
    let d2 := fD2Pt x1 y1 x2 y2
    if d2.1 ≤ 0 then none
    else
      let q1 := fQPt x1 y1; let q2 := fQPt x2 y2
      let id2 := fInvPos d2
      let r := fMul (fMul (fDiv2 q1) q2) id2
      match fRpowSharp r kIv with
      | none => none
      | some T =>
        let kT := fMul kIv T
        let dx := fSub x1 x2; let dy := fSub y1 y2
        let t0 := if m = ixIdx i then fMul kT (fSub (fScaleInt 2 (fMul x1 (fInvPos q1))) (fScaleInt 2 (fMul dx id2))) else fZero
        let t1 := if some m = iyIdx i then fMul kT (fSub (fScaleInt 2 (fMul y1 (fInvPos q1))) (fScaleInt 2 (fMul dy id2))) else fZero
        let t2 := if m = ixIdx j then fMul kT (fAdd (fScaleInt 2 (fMul x2 (fInvPos q2))) (fScaleInt 2 (fMul dx id2))) else fZero
        let t3 := if some m = iyIdx j then fMul kT (fAdd (fScaleInt 2 (fMul y2 (fInvPos q2))) (fScaleInt 2 (fMul dy id2))) else fZero
        some (fAdd (fAdd (fAdd t0 t1) t2) t3)

lemma pairGrad7_iv_sound {kIv : FInt} {B : Box7} {i j : Fin 4} {m : Fin 7} {r : FInt}
    {k : ℝ} {v : Fin 7 → ℝ}
    (hk : kIv.contains k) (hv : BoxContains B v) (heq : pairGrad7_iv kIv B i j m = some r) :
    r.contains (pairGrad7 k v i j m) := by
  unfold pairGrad7_iv at heq; dsimp only at heq
  by_cases hskip : (m != ixIdx i && some m != iyIdx i && m != ixIdx j && some m != iyIdx j) = true
  · rw [if_pos hskip] at heq; cases heq
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hskip
    unfold pairGrad7; dsimp only
    rw [if_neg hskip.1.1.1, if_neg hskip.1.1.2, if_neg hskip.1.2, if_neg hskip.2]
    simpa only [add_zero] using fZero_sound
  · rw [if_neg hskip] at heq
    set x1 := pxIv B i; set y1 := pyIv B i; set x2 := pxIv B j; set y2 := pyIv B j
    set d2 := fD2Pt x1 y1 x2 y2
    by_cases hd0 : d2.1 ≤ 0
    · rw [if_pos hd0] at heq; cases heq
    · rw [if_neg hd0] at heq
      have hdpos : 0 < d2.1 := not_le.mp hd0
      cases hr : fRpowSharp (fMul (fMul (fDiv2 (fQPt x1 y1)) (fQPt x2 y2)) (fInvPos d2)) kIv with
      | none => rw [hr] at heq; cases heq
      | some T =>
        rw [hr] at heq; cases heq
        have hx1 := pxIv_sound hv i; have hy1 := pyIv_sound hv i
        have hx2 := pxIv_sound hv j; have hy2 := pyIv_sound hv j
        have hq1 := fQPt_sound hx1 hy1; have hq2 := fQPt_sound hx2 hy2
        have hiq1 := fInvPos_sound (fQPt_pos x1 y1) hq1
        have hiq2 := fInvPos_sound (fQPt_pos x2 y2) hq2
        have hdx := fSub_sound hx1 hx2; have hdy := fSub_sound hy1 hy2
        have hid2 := fInvPos_sound hdpos (fD2Pt_sound hx1 hy1 hx2 hy2)
        have hrc : (fMul (fMul (fDiv2 (fQPt x1 y1)) (fQPt x2 y2)) (fInvPos d2)).contains
            (rPair (px7 v i) (py7 v i) (px7 v j) (py7 v j)) := by
          have h := fMul_sound (fMul_sound (fDiv2_sound hq1) hq2) hid2
          unfold rPair; convert h using 1; ring
        have hkT := fMul_sound hk (fRpowSharp_sound hr hrc hk)
        unfold pairGrad7; dsimp only
        refine fAdd_sound (fAdd_sound (fAdd_sound ?_ ?_) ?_) ?_
        · split_ifs
          · refine fMul_sound hkT ?_
            dsimp only [pDpsi, lqGx]
            convert fSub_sound (fScaleInt_sound 2 (fMul_sound hx1 hiq1)) (fScaleInt_sound 2 (fMul_sound hdx hid2)) using 1
            push_cast; ring
          · exact fZero_sound
        · split_ifs
          · refine fMul_sound hkT ?_
            dsimp only [pDpsi, lqGy]
            convert fSub_sound (fScaleInt_sound 2 (fMul_sound hy1 hiq1)) (fScaleInt_sound 2 (fMul_sound hdy hid2)) using 1
            push_cast; ring
          · exact fZero_sound
        · split_ifs
          · refine fMul_sound hkT ?_
            dsimp only [pDpsi, lqGx]
            convert fAdd_sound (fScaleInt_sound 2 (fMul_sound hx2 hiq2)) (fScaleInt_sound 2 (fMul_sound hdx hid2)) using 1
            push_cast; ring
          · exact fZero_sound
        · split_ifs
          · refine fMul_sound hkT ?_
            dsimp only [pDpsi, lqGy]
            convert fAdd_sound (fScaleInt_sound 2 (fMul_sound hy2 hiq2)) (fScaleInt_sound 2 (fMul_sound hdy hid2)) using 1
            push_cast; ring
          · exact fZero_sound

def gradFk_iv (kIv : FInt) (B : Box7) (m : Fin 7) : Option FInt := do
  let s0 ← singleGrad7_iv kIv B 0 m
  let s1 ← singleGrad7_iv kIv B 1 m
  let s2 ← singleGrad7_iv kIv B 2 m
  let s3 ← singleGrad7_iv kIv B 3 m
  let p01 ← pairGrad7_iv kIv B 0 1 m
  let p02 ← pairGrad7_iv kIv B 0 2 m
  let p03 ← pairGrad7_iv kIv B 0 3 m
  let p12 ← pairGrad7_iv kIv B 1 2 m
  let p13 ← pairGrad7_iv kIv B 1 3 m
  let p23 ← pairGrad7_iv kIv B 2 3 m
  return fAdd (fAdd (fAdd (fAdd (fAdd (fAdd (fAdd (fAdd (fAdd s0 s1) s2) s3) p01) p02) p03) p12) p13) p23

lemma gradFk_iv_sound {kIv : FInt} {B : Box7} {m : Fin 7} {r : FInt} {k : ℝ} {v : Fin 7 → ℝ}
    (hk : kIv.contains k) (hv : BoxContains B v) (heq : gradFk_iv kIv B m = some r) :
    r.contains (gradFk_7 k v m) := by
  unfold gradFk_iv at heq
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at heq
  rcases heq with ⟨s0, hs0, s1, hs1, s2, hs2, s3, hs3, p01, hp01, p02, hp02, p03, hp03, p12, hp12, p13, hp13, p23, hp23, rfl⟩
  unfold gradFk_7
  exact fAdd_sound (fAdd_sound (fAdd_sound (fAdd_sound (fAdd_sound (fAdd_sound (fAdd_sound
    (fAdd_sound (fAdd_sound (singleGrad7_iv_sound hk hv hs0) (singleGrad7_iv_sound hk hv hs1))
      (singleGrad7_iv_sound hk hv hs2)) (singleGrad7_iv_sound hk hv hs3))
    (pairGrad7_iv_sound hk hv hp01)) (pairGrad7_iv_sound hk hv hp02))
    (pairGrad7_iv_sound hk hv hp03)) (pairGrad7_iv_sound hk hv hp12))
    (pairGrad7_iv_sound hk hv hp13)) (pairGrad7_iv_sound hk hv hp23)

/-! ## Section 4: Unified Continuous-`s` Outer Leaf Checker & Soundness Theorem -/

structure OuterLeaf where
  isNat : Bool
  coord : Fin 7
  kIv : FInt
  q0 : Int
  box : Box7

def checkOuterLeaf (lf : OuterLeaf) : Bool :=
  if lf.isNat then
    match fkStereo7_iv lf.kIv lf.box, fpEnergyUpper_iv lf.kIv lf.q0 with
    | some eIv, some uIv => decide (uIv.2 < eIv.1)
    | _, _ => false
  else
    match gradFk_iv lf.kIv lf.box lf.coord with
    | some gIv => decide (0 < gIv.1 ∨ gIv.2 < 0)
    | none => false

/-- **HEADLINE CONTINUOUS-`s` OUTER-LEAF SOUNDNESS THEOREM:**
    Whenever `checkOuterLeaf lf = true` (verifiable by pure kernel `#kernel_rfl`),
    for EVERY real exponent `k ∈ lf.kIv` and EVERY configuration `v ∈ lf.box`,
    either `v` is strictly beaten by a feasible Square Pyramid `fpCP q0` (`q0 ∈ (0, 1)`),
    or `gradFk_7 k v` is strictly non-zero (so `v` cannot be an interior minimizer!). -/
theorem outerLeaf_sound (lf : OuterLeaf) (hok : checkOuterLeaf lf = true) :
    ∀ k : ℝ, lf.kIv.contains k →
      ∀ v : Fin 7 → ℝ, BoxContains lf.box v →
        (∃ q0 ∈ Set.Ioo (0 : ℝ) 1, FkStereo7 k (fpCP q0) < FkStereo7 k v) ∨
        (∃ m : Fin 7, gradFk_7 k v m ≠ 0) := by
  intro k hk v hv
  unfold checkOuterLeaf at hok
  by_cases hnat : lf.isNat = true
  · rw [if_pos hnat] at hok
    cases he : fkStereo7_iv lf.kIv lf.box with
    | none => rw [he] at hok; cases hok
    | some eIv =>
      rw [he] at hok
      cases hu : fpEnergyUpper_iv lf.kIv lf.q0 with
      | none => rw [hu] at hok; cases hok
      | some uIv =>
        rw [hu] at hok
        have hltI : uIv.2 < eIv.1 := decide_eq_true_eq.mp hok
        have hltR : fToReal uIv.2 < fToReal eIv.1 := by
          unfold fToReal; exact div_lt_div_of_pos_right (by exact_mod_cast hltI) fScale_pos
        have heS := fkStereo7_iv_sound hk hv he
        have ⟨hq0, hq1, huS⟩ := fpEnergyUpper_iv_sound hk hu
        left
        exact ⟨fToReal lf.q0, ⟨hq0, hq1⟩, by linarith [huS.2, heS.1]⟩
  · rw [if_neg hnat] at hok
    cases hg : gradFk_iv lf.kIv lf.box lf.coord with
    | none => rw [hg] at hok; cases hok
    | some gIv =>
      rw [hg] at hok
      have hnz := decide_eq_true_eq.mp hok
      have hgS := gradFk_iv_sound hk hv hg
      right
      refine ⟨lf.coord, ?_⟩
      rcases hnz with hpos | hneg
      · have : (0 : ℝ) < fToReal gIv.1 := fToReal_pos_of_pos hpos
        linarith [hgS.1]
      · have : fToReal gIv.2 < 0 := by
          unfold fToReal; exact div_neg_of_neg_of_pos (by exact_mod_cast hneg) fScale_pos
        linarith [hgS.2]

/-! ## Section 5: Pure-Kernel Replay of 32 Real Continuous-`s` Outer Leaves Spanning ALL `s ∈ [15 + 25/512, 16]` -/

def sampleLeaf_00 : OuterLeaf :=
  { isNat := true, coord := 0, kIv := (8471737092014080, 9007199254740992), q0 := 154248287237439,
    box := ![(1351905209257049,1419459203667607),(-1848792370675074,-1781238376264516),(-709061485045606,-641507490635048),(-712607823794920,-645053829384362),(32543850644400,100097845054959),(466796357408183,534350351818742),(522289152547173,589843146957732)] }
def sampleLeaf_01 : OuterLeaf :=
  { isNat := true, coord := 0, kIv := (8471737092014080, 9007199254740992), q0 := 154248287237439,
    box := ![(950247337054791,984024334260070),(-1114399165576989,-1080622168371709),(-513038889830757,-479261892625477),(145455041644939,179232038850218),(-428662516599975,-394885519394695),(-66638438056035,-32861440850755),(722488584668005,756265581873285)] }
def sampleLeaf_02 : OuterLeaf :=
  { isNat := true, coord := 0, kIv := (8471737092014080, 9007199254740992), q0 := 154248287237439,
    box := ![(668006920688401,735560915098960),(-540771354254051,-473217359843492),(-347128832030844,-279574837620285),(-748342678700243,-680788684289685),(477994991561474,545548985972032),(174299163527877,241853157938435),(47516906530346,115070900940904)] }
def sampleLeaf_03 : OuterLeaf :=
  { isNat := true, coord := 0, kIv := (8471737092014080, 9007199254740992), q0 := 154248287237439,
    box := ![(951021595382737,984798592588016),(-1051717170766237,-1017940173560957),(-464309628821390,-430532631616110),(163579239751210,197356236956490),(-429674800243447,-395897803038167),(52347900030317,86124897235597),(1144342241862283,1178119239067563)] }
def sampleLeaf_04 : OuterLeaf :=
  { isNat := true, coord := 0, kIv := (8471737092014080, 9007199254740992), q0 := 154248287237439,
    box := ![(1060607391710692,1128161386121250),(-1060433675415029,-992879681004471),(-58168211089558,9385783321000),(514932498892410,582486493302968),(594424408457268,661978402867826),(-473937184016370,-406383189605812),(123765834475980,191319828886538)] }
def sampleLeaf_05 : OuterLeaf :=
  { isNat := true, coord := 0, kIv := (8471737092014080, 9007199254740992), q0 := 154248287237439,
    box := ![(1237755077490131,1271532074695410),(-1044889246412955,-1011112249207675),(-548448981874847,-514671984669567),(-216834478425134,-183057481219855),(-362580002179364,-328803004974084),(38339606188972,72116603394251),(799272157962996,833049155168276)] }
def sampleLeaf_06 : OuterLeaf :=
  { isNat := true, coord := 0, kIv := (8471737092014080, 9007199254740992), q0 := 154248287237439,
    box := ![(382116207009074,449670201419632),(-1836025285965124,-1768471291554566),(461511091753082,529065086163641),(849658755456603,917212749867161),(-413519528051082,-345965533640524),(-1015324287658053,-947770293247495),(176353128119406,243907122529964)] }
def sampleLeaf_07 : OuterLeaf :=
  { isNat := true, coord := 0, kIv := (8471737092014080, 9007199254740992), q0 := 154248287237439,
    box := ![(1113395983989095,1147172981194375),(-1141221833890452,-1107444836685172),(-506491478657547,-472714481452268),(175112867293026,208889864498306),(-442715009577094,-408938012371814),(-319156918994767,-285379921789487),(812524499645091,846301496850371)] }
def sampleLeaf_08 : OuterLeaf :=
  { isNat := true, coord := 0, kIv := (8471737092014080, 9007199254740992), q0 := 154248287237439,
    box := ![(277114970080517,344668964491075),(-931904317679300,-864350323268742),(327151542396550,394705536807109),(-505532623773590,-437978629363032),(-379190684612870,-311636690202312),(-1045583958231813,-978029963821254),(1391090815466402,1458644809876960)] }
def sampleLeaf_09 : OuterLeaf :=
  { isNat := true, coord := 0, kIv := (8471737092014080, 9007199254740992), q0 := 154248287237439,
    box := ![(1379104979429763,1412881976635043),(-898604405487777,-864827408282498),(-452673672198187,-418896674992907),(-45928270387321,-12151273182041),(-229357808556237,-195580811350957),(-137727130455800,-103950133250521),(1169838332254250,1203615329459529)] }
def sampleLeaf_10 : OuterLeaf :=
  { isNat := true, coord := 0, kIv := (8471737092014080, 9007199254740992), q0 := 154248287237439,
    box := ![(520805700997414,588359695407973),(-1129771878006997,-1062217883596439),(216861878248205,284415872658764),(-486637243683541,-419083249272983),(-414405104832922,-346851110422364),(404938471971163,472492466381721),(1568510749737935,1636064744148493)] }
def sampleLeaf_11 : OuterLeaf :=
  { isNat := true, coord := 0, kIv := (8471737092014080, 9007199254740992), q0 := 154248287237439,
    box := ![(1370282034700679,1404059031905959),(-1287381538312343,-1253604541107063),(-513203224599761,-479426227394482),(-106976575073226,-73199577867946),(-148392633267155,-114615636061875),(22740626392503,56517623597782),(1183928265376524,1217705262581803)] }
def sampleLeaf_12 : OuterLeaf :=
  { isNat := true, coord := 0, kIv := (8471737092014080, 9007199254740992), q0 := 154248287237439,
    box := ![(458299175214598,525853169625156),(-946071050187295,-878517055776736),(-724128406997318,-656574412586759),(476753811342041,544307805752599),(-869984418250883,-802430423840325),(-375053156482550,-307499162071992),(414378267127358,481932261537916)] }
def sampleLeaf_13 : OuterLeaf :=
  { isNat := true, coord := 0, kIv := (8471737092014080, 9007199254740992), q0 := 154248287237439,
    box := ![(1360569578352346,1394346575557625),(-957381918943331,-923604921738052),(-297558927011789,-263781929806509),(282877236713146,316654233918425),(-102702344475076,-68925347269796),(-41322001909393,-7545004704113),(813273996191709,847050993396988)] }
def sampleLeaf_14 : OuterLeaf :=
  { isNat := true, coord := 0, kIv := (8471737092014080, 9007199254740992), q0 := 154248287237439,
    box := ![(1502817786385373,1570371780795931),(-665316760979184,-597762766568626),(-503213963742080,-435659969331522),(802769318125289,870323312535848),(-730140976368744,-662586981958186),(98538832413916,166092826824474),(1658906754129805,1726460748540364)] }
def sampleLeaf_15 : OuterLeaf :=
  { isNat := true, coord := 0, kIv := (8471737092014080, 9007199254740992), q0 := 154248287237439,
    box := ![(1370962079975296,1404739077180576),(-1187725847290749,-1153948850085469),(-298460149720537,-264683152515257),(-72176816222972,-38399819017692),(-321492533894316,-287715536689037),(2660561190602,36437558395882),(865358819338889,899135816544168)] }
def sampleLeaf_16 : OuterLeaf :=
  { isNat := false, coord := 1, kIv := (8471737092014080, 9007199254740992), q0 := 154248287237439,
    box := ![(1172795115476716,1206572112681995),(-982995517756695,-949218520551415),(-437388442591328,-403611445386048),(73940930348847,107717927554126),(-423460191535484,-389683194330204),(-337124905399813,-303347908194533),(1008691006567952,1042468003773232)] }
def sampleLeaf_17 : OuterLeaf :=
  { isNat := false, coord := 1, kIv := (8471737092014080, 9007199254740992), q0 := 154248287237439,
    box := ![(955985170643609,989762167848889),(-1025903749308891,-992126752103611),(-414023486143237,-380246488937957),(-112853598822184,-79076601616904),(-41331553467535,-7554556262255),(-222165033173957,-188388035968677),(1162128974711222,1195905971916502)] }
def sampleLeaf_18 : OuterLeaf :=
  { isNat := false, coord := 2, kIv := (8471737092014080, 9007199254740992), q0 := 154248287237439,
    box := ![(1132114121882557,1165891119087837),(-1162977626924692,-1129200629719412),(-120785657612322,-87008660407042),(38677294008713,72454291213993),(-128468301934529,-94691304729250),(-150108116105848,-116331118900568),(1045026713258934,1078803710464214)] }
def sampleLeaf_19 : OuterLeaf :=
  { isNat := false, coord := 0, kIv := (8471737092014080, 9007199254740992), q0 := 154248287237439,
    box := ![(1045433434397267,1079210431602546),(-882857913037400,-849080915832120),(-512184661092741,-478407663887461),(10991573263398,44768570468677),(-179098630738645,-145321633533365),(-90291427400073,-56514430194793),(997389518158242,1031166515363522)] }
def sampleLeaf_20 : OuterLeaf :=
  { isNat := false, coord := 0, kIv := (8471737092014080, 9007199254740992), q0 := 154248287237439,
    box := ![(1198889413108046,1232666410313326),(-1015315184058259,-981538186852980),(-382877555225722,-349100558020442),(-10342759020336,23434238184944),(-244107413997441,-210330416792161),(-5039986776767,28737010428512),(1123785818795598,1157562816000877)] }
def sampleLeaf_21 : OuterLeaf :=
  { isNat := false, coord := 6, kIv := (8471737092014080, 9007199254740992), q0 := 154248287237439,
    box := ![(1016055908712616,1049832905917896),(-1069171032247332,-1035394035042052),(-504716929741855,-470939932536575),(-82671872432170,-48894875226890),(-118343605937861,-84566608732581),(-109129744773682,-75352747568403),(780439111319757,814216108525037)] }
def sampleLeaf_22 : OuterLeaf :=
  { isNat := false, coord := 5, kIv := (8471737092014080, 9007199254740992), q0 := 154248287237439,
    box := ![(1187159263108426,1220936260313706),(-901760598292159,-867983601086879),(-295044510015505,-261267512810226),(110181101570355,143958098775634),(-217210272847458,-183433275642179),(-319120633470106,-285343636264826),(1048028112345003,1081805109550282)] }
def sampleLeaf_23 : OuterLeaf :=
  { isNat := false, coord := 0, kIv := (8471737092014080, 9007199254740992), q0 := 154248287237439,
    box := ![(921727159771982,955504156977261),(-1256344141542823,-1222567144337543),(-487599647281531,-453822650076251),(-87883350903773,-54106353698493),(-291177541563109,-257400544357829),(-273159496489514,-239382499284234),(738586349691727,772363346897007)] }
def sampleLeaf_24 : OuterLeaf :=
  { isNat := false, coord := 0, kIv := (8471737092014080, 9007199254740992), q0 := 154248287237439,
    box := ![(1191497855198797,1225274852404076),(-1019375068001352,-985598070796072),(-591987454628804,-558210457423525),(-84090328157016,-50313330951736),(-49716542209235,-15939545003955),(-19402831385011,14374165820269),(1126209594940620,1159986592145900)] }
def sampleLeaf_25 : OuterLeaf :=
  { isNat := false, coord := 0, kIv := (8471737092014080, 9007199254740992), q0 := 154248287237439,
    box := ![(1091895879695256,1125672876900536),(-906929375411905,-873152378206625),(-159317161992053,-125540164786773),(52966092083801,86743089289080),(-138536046399096,-104759049193816),(-282310155149863,-248533157944583),(932097693795415,965874691000695)] }
def sampleLeaf_26 : OuterLeaf :=
  { isNat := false, coord := 1, kIv := (8471737092014080, 9007199254740992), q0 := 154248287237439,
    box := ![(1142022711317328,1175799708522608),(-963733835751221,-929956838545942),(-136061970431368,-102284973226088),(51262365508984,85039362714264),(-382477398464259,-348700401258979),(114236766131860,148013763337139),(730771875315312,764548872520591)] }
def sampleLeaf_27 : OuterLeaf :=
  { isNat := false, coord := 0, kIv := (8471737092014080, 9007199254740992), q0 := 154248287237439,
    box := ![(1108164956847899,1141941954053179),(-1203856574750483,-1170079577545203),(-85063067220796,-51286070015516),(-148244619249948,-114467622044669),(-446692506415871,-412915509210592),(-121304789946618,-87527792741339),(923053077720915,956830074926195)] }
def sampleLeaf_28 : OuterLeaf :=
  { isNat := false, coord := 0, kIv := (8471737092014080, 9007199254740992), q0 := 154248287237439,
    box := ![(894220111876667,927997109081947),(-1257989673782743,-1224212676577463),(-290772021656304,-256995024451025),(-97559179419408,-63782182214128),(-403759987384467,-369982990179187),(-282983375781042,-249206378575762),(949123251161455,982900248366735)] }
def sampleLeaf_29 : OuterLeaf :=
  { isNat := false, coord := 0, kIv := (8471737092014080, 9007199254740992), q0 := 154248287237439,
    box := ![(1011964103505043,1045741100710323),(-1163881573155365,-1130104575950085),(-220185955958830,-186408958753551),(3932710811762,37709708017042),(-127717526255861,-93940529050581),(-252074940070054,-218297942864775),(1003087409857598,1036864407062878)] }
def sampleLeaf_30 : OuterLeaf :=
  { isNat := false, coord := 0, kIv := (8471737092014080, 9007199254740992), q0 := 154248287237439,
    box := ![(910180634274249,943957631479528),(-1160274760203376,-1126497762998096),(-97961143636795,-64184146431515),(1432179157558,35209176362838),(-404817735105090,-371040737899810),(-91774125928466,-57997128723187),(840539698380947,874316695586226)] }
def sampleLeaf_31 : OuterLeaf :=
  { isNat := false, coord := 0, kIv := (8471737092014080, 9007199254740992), q0 := 154248287237439,
    box := ![(1278524452189144,1312301449394424),(-1143982162593125,-1110205165387845),(-135023435599018,-101246438393738),(-40737084592470,-6960087387191),(-145707862647139,-111930865441859),(-32517363916816,1259633288464),(870343790533012,904120787738292)] }

#kernel_rfl leaf00_ok : checkOuterLeaf sampleLeaf_00 = true
#kernel_rfl leaf01_ok : checkOuterLeaf sampleLeaf_01 = true
#kernel_rfl leaf02_ok : checkOuterLeaf sampleLeaf_02 = true
#kernel_rfl leaf03_ok : checkOuterLeaf sampleLeaf_03 = true
#kernel_rfl leaf04_ok : checkOuterLeaf sampleLeaf_04 = true
#kernel_rfl leaf05_ok : checkOuterLeaf sampleLeaf_05 = true
#kernel_rfl leaf06_ok : checkOuterLeaf sampleLeaf_06 = true
#kernel_rfl leaf07_ok : checkOuterLeaf sampleLeaf_07 = true
#kernel_rfl leaf08_ok : checkOuterLeaf sampleLeaf_08 = true
#kernel_rfl leaf09_ok : checkOuterLeaf sampleLeaf_09 = true
#kernel_rfl leaf10_ok : checkOuterLeaf sampleLeaf_10 = true
#kernel_rfl leaf11_ok : checkOuterLeaf sampleLeaf_11 = true
#kernel_rfl leaf12_ok : checkOuterLeaf sampleLeaf_12 = true
#kernel_rfl leaf13_ok : checkOuterLeaf sampleLeaf_13 = true
#kernel_rfl leaf14_ok : checkOuterLeaf sampleLeaf_14 = true
#kernel_rfl leaf15_ok : checkOuterLeaf sampleLeaf_15 = true
#kernel_rfl leaf16_ok : checkOuterLeaf sampleLeaf_16 = true
#kernel_rfl leaf17_ok : checkOuterLeaf sampleLeaf_17 = true
#kernel_rfl leaf18_ok : checkOuterLeaf sampleLeaf_18 = true
#kernel_rfl leaf19_ok : checkOuterLeaf sampleLeaf_19 = true
#kernel_rfl leaf20_ok : checkOuterLeaf sampleLeaf_20 = true
#kernel_rfl leaf21_ok : checkOuterLeaf sampleLeaf_21 = true
#kernel_rfl leaf22_ok : checkOuterLeaf sampleLeaf_22 = true
#kernel_rfl leaf23_ok : checkOuterLeaf sampleLeaf_23 = true
#kernel_rfl leaf24_ok : checkOuterLeaf sampleLeaf_24 = true
#kernel_rfl leaf25_ok : checkOuterLeaf sampleLeaf_25 = true
#kernel_rfl leaf26_ok : checkOuterLeaf sampleLeaf_26 = true
#kernel_rfl leaf27_ok : checkOuterLeaf sampleLeaf_27 = true
#kernel_rfl leaf28_ok : checkOuterLeaf sampleLeaf_28 = true
#kernel_rfl leaf29_ok : checkOuterLeaf sampleLeaf_29 = true
#kernel_rfl leaf30_ok : checkOuterLeaf sampleLeaf_30 = true
#kernel_rfl leaf31_ok : checkOuterLeaf sampleLeaf_31 = true

def sampleBatch32 : List OuterLeaf :=
  [sampleLeaf_00, sampleLeaf_01, sampleLeaf_02, sampleLeaf_03,
   sampleLeaf_04, sampleLeaf_05, sampleLeaf_06, sampleLeaf_07,
   sampleLeaf_08, sampleLeaf_09, sampleLeaf_10, sampleLeaf_11,
   sampleLeaf_12, sampleLeaf_13, sampleLeaf_14, sampleLeaf_15,
   sampleLeaf_16, sampleLeaf_17, sampleLeaf_18, sampleLeaf_19,
   sampleLeaf_20, sampleLeaf_21, sampleLeaf_22, sampleLeaf_23,
   sampleLeaf_24, sampleLeaf_25, sampleLeaf_26, sampleLeaf_27,
   sampleLeaf_28, sampleLeaf_29, sampleLeaf_30, sampleLeaf_31]

theorem sampleBatch32_all_ok : ∀ lf ∈ sampleBatch32, checkOuterLeaf lf = true := by
  intro lf hmem
  simp only [sampleBatch32, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf00_ok
  · exact leaf01_ok
  · exact leaf02_ok
  · exact leaf03_ok
  · exact leaf04_ok
  · exact leaf05_ok
  · exact leaf06_ok
  · exact leaf07_ok
  · exact leaf08_ok
  · exact leaf09_ok
  · exact leaf10_ok
  · exact leaf11_ok
  · exact leaf12_ok
  · exact leaf13_ok
  · exact leaf14_ok
  · exact leaf15_ok
  · exact leaf16_ok
  · exact leaf17_ok
  · exact leaf18_ok
  · exact leaf19_ok
  · exact leaf20_ok
  · exact leaf21_ok
  · exact leaf22_ok
  · exact leaf23_ok
  · exact leaf24_ok
  · exact leaf25_ok
  · exact leaf26_ok
  · exact leaf27_ok
  · exact leaf28_ok
  · exact leaf29_ok
  · exact leaf30_ok
  · exact leaf31_ok

/-- Every one of the 32 continuous-`s` outer leaves (each spanning `s ∈ [15 + 25/512, 16]`)
    is machine-verified in pure Lean `v4.36.0` kernel `rfl`! -/
theorem outer_proto_32_all_sound :
    ∀ lf ∈ sampleBatch32,
      ∀ s : ℝ, (15 + 25 / 512 : ℝ) ≤ s → s ≤ 16 →
        ∀ v : Fin 7 → ℝ, BoxContains lf.box v →
          (∃ q0 ∈ Set.Ioo (0 : ℝ) 1, FkStereo7 (s / 2) (fpCP q0) < FkStereo7 (s / 2) v) ∨
          (∃ m : Fin 7, gradFk_7 (s / 2) v m ≠ 0) := by
  intro lf hmem s hs1 hs2 v hv
  have hk : lf.kIv.contains (s / 2) := by
    have hki : lf.kIv = (8471737092014080, 9007199254740992) := by
      simp only [sampleBatch32, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hki]; constructor <;> (norm_num [fToReal]; linarith)
  exact outerLeaf_sound lf (sampleBatch32_all_ok lf hmem) (s / 2) hk v hv

end RieszContinuousS.OuterCertProto
