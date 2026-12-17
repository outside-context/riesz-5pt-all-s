/-!
# RieszContinuousS.FastOpsCont

**Zero-Mathlib, 100% Pure-`Nat` Kernel-Fast `2^-40` Continuous-Exponent Outer Verifier**
(`0 sorry`, `0 native_decide`, zero `Mathlib` imports in shards, zero `exp`/`log` Taylor series!).

Key kernel optimizations over fixed-point `Int`-based `fRpowSharp` (`0.367 leaves/sec/core`):
1. **Unconditional GMP-native Newton `sqrt40Lo`/`sqrt40Hi`:** Uses ONLY Lean 4's native C++ GMP
   primitives (`Nat.add`, `Nat.mul`, `Nat.div`, `Nat.shiftLeft`, `Nat.shiftRight`, `Nat.ble`) —
   avoiding `Nat.sqrt` (which lacks a kernel C++ fast-path) and certifying `L^2 ≤ X < U^2`
   unconditionally via `L = min(y, X/y)` and `U = max(y, X/y + 1)` with zero `Option` overhead.
2. **Adaptive Multi-Tier Dyadic Power `nPowK`:** For `k ∈ [7 + kLo/2^18, 7 + kHi/2^18] ⊆ [7, 8]`:
   - `prec = 0`: `[7, 8]` integer sandwich (`r^7` vs `r^8`) — **ZERO square roots!**
   - `prec = 1`: `[7.5, 8]` half-integer sandwich (`r^7√r` vs `r^8`) — **1 Newton sqrt!**
   - `prec = m` (`m ∈ 2..18`): exact outward `m`-bit dyadic power via `m` Newton sqrts.
3. **Zero-Taylor 14-Sqrt Logarithm `nLog14`** (for `k`-centered `PGCF` only):
   `2^14 (1 - 1/s_14) ≤ ln r ≤ 2^14 (s_14 - 1)` where `s_14 = r^(1/2^14)`.
-/

namespace RieszContinuousS.FastOpsCont

def S40   : Nat := 1099511627776
def S40M1 : Nat := 1099511627775
def S80   : Nat := 1208925819614629174706176
def S80M1 : Nat := 1208925819614629174706175

def K_BASE_18 : Nat := 137472   -- 7 + 537/1024 = 7 + 137472/2^18 (exact Schwartz endpoint 15+25/512)
def K_MAX_18  : Nat := 262144   -- 8 = 7 + 262144/2^18
def K_TILE_W  : Nat := 487      -- 256 * 487 = 124672 = 262144 - 137472 (exact match to TubeShard0..31!)

def RMAX_40   : Nat := 1340029796352  -- 1248/1024 * 2^40 = 1.21875 * 2^40
def XMAX_40   : Nat := 220117073920   -- 205/1024 * 2^40 = 0.2001953125 * 2^40

structure Z where
  neg : Bool
  mag : Nat
  deriving BEq, Repr

structure ZIv where
  ln : Bool
  lm : Nat
  hn : Bool
  hm : Nat
  deriving BEq, Repr

structure NIv where
  lo : Nat
  hi : Nat
  deriving BEq, Repr

structure Box40 where
  b0 : ZIv
  b1 : ZIv
  b2 : ZIv
  b3 : ZIv
  b4 : ZIv
  b5 : ZIv
  b6 : ZIv
  deriving BEq, Repr

@[inline] def shF (p : Nat) : Nat := Nat.shiftRight p 40
@[inline] def shC (p : Nat) : Nat := Nat.shiftRight (Nat.add p S40M1) 40

@[inline] def forceN (n : NIv) (k : NIv → α) : α :=
  match n with | ⟨lo, hi⟩ => k ⟨lo, hi⟩

@[inline] def forceZ (z : ZIv) (k : ZIv → α) : α :=
  match z with | ⟨ln, lm, hn, hm⟩ => k ⟨ln, lm, hn, hm⟩

/-! ## Pure-`Nat` Signed Integer & Interval Operations -/

@[inline] def zLe (an : Bool) (am : Nat) (bn : Bool) (bm : Nat) : Bool :=
  match an, bn with
  | true, false  => true
  | false, true  => Nat.beq am 0 && Nat.beq bm 0
  | false, false => Nat.ble am bm
  | true, true   => Nat.ble bm am

@[inline] def zLt (an : Bool) (am : Nat) (bn : Bool) (bm : Nat) : Bool :=
  !(zLe bn bm an am)

@[inline] def zPos (an : Bool) (am : Nat) : Bool := !an && !(Nat.beq am 0)
@[inline] def zNegB (an : Bool) (am : Nat) : Bool := an && !(Nat.beq am 0)

@[inline] def zAdd (an : Bool) (am : Nat) (bn : Bool) (bm : Nat) : Bool × Nat :=
  match an, bn with
  | false, false => (false, Nat.add am bm)
  | true, true   => (true, Nat.add am bm)
  | false, true  => if Nat.ble bm am then (false, Nat.sub am bm) else (true, Nat.sub bm am)
  | true, false  => if Nat.ble am bm then (false, Nat.sub bm am) else (true, Nat.sub am bm)

@[inline] def zMax (an : Bool) (am : Nat) (bn : Bool) (bm : Nat) : Bool × Nat :=
  if zLe an am bn bm then (bn, bm) else (an, am)

@[inline] def zMin (an : Bool) (am : Nat) (bn : Bool) (bm : Nat) : Bool × Nat :=
  if zLe an am bn bm then (an, am) else (bn, bm)

@[inline] def zMid (an : Bool) (am : Nat) (bn : Bool) (bm : Nat) : Bool × Nat :=
  match an, bn with
  | false, false => (false, Nat.shiftRight (Nat.add am bm) 1)
  | true, true   => (true, Nat.shiftRight (Nat.add (Nat.add am bm) 1) 1)
  | true, false  =>
    if Nat.ble am bm then (false, Nat.shiftRight (Nat.sub bm am) 1)
    else (true, Nat.shiftRight (Nat.add (Nat.sub am bm) 1) 1)
  | false, true  =>
    if Nat.ble bm am then (false, Nat.shiftRight (Nat.sub am bm) 1)
    else (true, Nat.shiftRight (Nat.add (Nat.sub bm am) 1) 1)

@[inline] def nAdd (a b : NIv) : NIv := ⟨Nat.add a.lo b.lo, Nat.add a.hi b.hi⟩
@[inline] def nScale (k : Nat) (a : NIv) : NIv := ⟨Nat.mul k a.lo, Nat.mul k a.hi⟩
@[inline] def nMul (a b : NIv) : NIv := ⟨shF (Nat.mul a.lo b.lo), shC (Nat.mul a.hi b.hi)⟩
@[inline] def nSq (a : NIv) : NIv := ⟨shF (Nat.mul a.lo a.lo), shC (Nat.mul a.hi a.hi)⟩
@[inline] def nDiv2 (a : NIv) : NIv := ⟨Nat.shiftRight a.lo 1, Nat.shiftRight (Nat.add a.hi 1) 1⟩
@[inline] def nInv (a : NIv) : NIv :=
  if Nat.beq a.lo 0 then ⟨0, 0⟩
  else ⟨Nat.div S80 a.hi, Nat.div (Nat.add S80M1 a.lo) a.lo⟩
@[inline] def nWid (a : NIv) : Nat := Nat.sub a.hi a.lo
@[inline] def nToZ (a : NIv) : ZIv := ⟨false, a.lo, false, a.hi⟩

@[inline] def zAddIv (a b : ZIv) : ZIv :=
  match zAdd a.ln a.lm b.ln b.lm, zAdd a.hn a.hm b.hn b.hm with
  | (ln, lm), (hn, hm) => ⟨ln, lm, hn, hm⟩

@[inline] def zSubIv (a b : ZIv) : ZIv :=
  match zAdd a.ln a.lm (!b.hn) b.hm, zAdd a.hn a.hm (!b.ln) b.lm with
  | (ln, lm), (hn, hm) => ⟨ln, lm, hn, hm⟩

@[inline] def zNegIv (a : ZIv) : ZIv := ⟨!a.hn, a.hm, !a.ln, a.lm⟩
@[inline] def zScalePos (k : Nat) (a : ZIv) : ZIv := ⟨a.ln, Nat.mul k a.lm, a.hn, Nat.mul k a.hm⟩

@[inline] def zScaleSigned (kn : Bool) (km : Nat) (a : ZIv) : ZIv :=
  if kn then ⟨!a.hn, Nat.mul km a.hm, !a.ln, Nat.mul km a.lm⟩
  else ⟨a.ln, Nat.mul km a.lm, a.hn, Nat.mul km a.hm⟩

@[inline] def zWid (a : ZIv) : Nat :=
  match a.ln, a.hn with
  | false, false => Nat.sub a.hm a.lm
  | true, true   => Nat.sub a.lm a.hm
  | true, false  => Nat.add a.lm a.hm
  | false, true  => 0

@[inline] def zSqToN (a : ZIv) : NIv :=
  match a.ln, a.hn with
  | false, false => nSq ⟨a.lm, a.hm⟩
  | true, true   => nSq ⟨a.hm, a.lm⟩
  | _, _         =>
    let m := if Nat.ble a.lm a.hm then a.hm else a.lm
    ⟨0, shC (Nat.mul m m)⟩

@[inline] def nMulZ (p : NIv) (z : ZIv) : ZIv :=
  let (ln, lm) :=
    if z.ln then
      if Nat.beq z.lm 0 then (false, 0)
      else (true, shC (Nat.mul p.hi z.lm))
    else (false, shF (Nat.mul p.lo z.lm))
  let (hn, hm) :=
    if z.hn then
      if Nat.beq z.hm 0 then (false, 0)
      else (true, shF (Nat.mul p.lo z.hm))
    else (false, shC (Nat.mul p.hi z.hm))
  ⟨ln, lm, hn, hm⟩

@[inline] def zMulIv (a b : ZIv) : ZIv :=
  match a.ln, a.hn, b.ln, b.hn with
  | false, false, false, false => ⟨false, shF (Nat.mul a.lm b.lm), false, shC (Nat.mul a.hm b.hm)⟩
  | true, true, true, true     => ⟨false, shF (Nat.mul a.hm b.hm), false, shC (Nat.mul a.lm b.lm)⟩
  | false, false, true, true   => ⟨true, shC (Nat.mul a.hm b.lm), true, shF (Nat.mul a.lm b.hm)⟩
  | true, true, false, false   => ⟨true, shC (Nat.mul a.lm b.hm), true, shF (Nat.mul a.hm b.lm)⟩
  | false, false, true, false  => ⟨true, shC (Nat.mul a.hm b.lm), false, shC (Nat.mul a.hm b.hm)⟩
  | true, true, true, false    => ⟨true, shC (Nat.mul a.lm b.hm), false, shC (Nat.mul a.lm b.lm)⟩
  | true, false, false, false  => ⟨true, shC (Nat.mul a.lm b.hm), false, shC (Nat.mul a.hm b.hm)⟩
  | true, false, true, true    => ⟨true, shC (Nat.mul a.hm b.lm), false, shC (Nat.mul a.lm b.lm)⟩
  | true, false, true, false   =>
    let n1 := Nat.mul a.lm b.hm; let n2 := Nat.mul a.hm b.lm
    let p1 := Nat.mul a.lm b.lm; let p2 := Nat.mul a.hm b.hm
    ⟨true, shC (if Nat.ble n1 n2 then n2 else n1), false, shC (if Nat.ble p1 p2 then p2 else p1)⟩
  | _, _, _, _ => ⟨false, 0, false, 0⟩

/-! ## GMP-Native Newton Square Root & Adaptive Multi-Tier Dyadic Power `nPowK` -/

/-- Unconditional lower bound `L ≤ √(x · 2^40)` via 3 Newton steps + `min(y, X/y)`. -/
@[inline] def sqrt40Lo (x : Nat) : Nat :=
  if Nat.beq x 0 then 0
  else
    let X := Nat.shiftLeft x 40
    let y0 := Nat.add (Nat.shiftRight (Nat.add x S40) 1) 1
    let y1 := Nat.shiftRight (Nat.add y0 (Nat.div X y0)) 1
    let y2 := Nat.shiftRight (Nat.add y1 (Nat.div X y1)) 1
    let y3 := Nat.shiftRight (Nat.add y2 (Nat.div X y2)) 1
    let q := Nat.div X y3
    if Nat.ble y3 q then y3 else q

/-- Unconditional upper bound `√(x · 2^40) < U` via 3 Newton steps + `max(y, X/y + 1)`. -/
@[inline] def sqrt40Hi (x : Nat) : Nat :=
  if Nat.beq x 0 then 0
  else
    let X := Nat.shiftLeft x 40
    let y0 := Nat.add (Nat.shiftRight (Nat.add x S40) 1) 1
    let y1 := Nat.shiftRight (Nat.add y0 (Nat.div X y0)) 1
    let y2 := Nat.shiftRight (Nat.add y1 (Nat.div X y1)) 1
    let y3 := Nat.shiftRight (Nat.add y2 (Nat.div X y2)) 1
    let q1 := Nat.add (Nat.div X y3) 1
    if Nat.ble y3 q1 then q1 else y3

/-- Fast 1-step Newton sqrt for iterates already close to `1` (still 100% unconditionally sound!). -/
@[inline] def sqrt40Near1Lo (x : Nat) : Nat :=
  if Nat.beq x 0 then 0
  else
    let X := Nat.shiftLeft x 40
    let y0 := Nat.add (Nat.shiftRight (Nat.add x S40) 1) 1
    let y1 := Nat.shiftRight (Nat.add y0 (Nat.div X y0)) 1
    let q := Nat.div X y1
    if Nat.ble y1 q then y1 else q

@[inline] def sqrt40Near1Hi (x : Nat) : Nat :=
  if Nat.beq x 0 then 0
  else
    let X := Nat.shiftLeft x 40
    let y0 := Nat.add (Nat.shiftRight (Nat.add x S40) 1) 1
    let y1 := Nat.shiftRight (Nat.add y0 (Nat.div X y0)) 1
    let q1 := Nat.add (Nat.div X y1) 1
    if Nat.ble y1 q1 then q1 else y1

def sqrtChainLo : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | m + 1, f, s, acc =>
    let s' := sqrt40Near1Lo s
    let acc' := if Nat.beq (Nat.land (Nat.shiftRight f m) 1) 1 then shF (Nat.mul acc s') else acc
    sqrtChainLo m f s' acc'

def sqrtChainHi : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | m + 1, f, s, acc =>
    let s' := sqrt40Near1Hi s
    let acc' := if Nat.beq (Nat.land (Nat.shiftRight f m) 1) 1 then shC (Nat.mul acc s') else acc
    sqrtChainHi m f s' acc'

@[inline] def pow7PlusLo (x f m : Nat) : Nat :=
  let x2 := shF (Nat.mul x x)
  let x4 := shF (Nat.mul x2 x2)
  if Nat.beq f (Nat.shiftLeft 1 m) then shF (Nat.mul x4 x4)
  else
    let x7 := shF (Nat.mul (shF (Nat.mul x4 x2)) x)
    match m with
    | 0 => x7
    | m' + 1 =>
      let s1 := sqrt40Lo x
      let acc1 := if Nat.beq (Nat.land (Nat.shiftRight f m') 1) 1 then shF (Nat.mul x7 s1) else x7
      sqrtChainLo m' f s1 acc1

@[inline] def pow7PlusHi (x f m : Nat) : Nat :=
  let x2 := shC (Nat.mul x x)
  let x4 := shC (Nat.mul x2 x2)
  if Nat.beq f (Nat.shiftLeft 1 m) then shC (Nat.mul x4 x4)
  else
    let x7 := shC (Nat.mul (shC (Nat.mul x4 x2)) x)
    match m with
    | 0 => x7
    | m' + 1 =>
      let s1 := sqrt40Hi x
      let acc1 := if Nat.beq (Nat.land (Nat.shiftRight f m') 1) 1 then shC (Nat.mul x7 s1) else x7
      sqrtChainHi m' f s1 acc1

/-- Adaptive sharp outward-rounded `a ^ [7 + kLo/2^18, 7 + kHi/2^18]` at `m`-bit dyadic precision!
    - `m = 0`: `[7, 8]` zero-sqrt integer sandwich
    - `m = 1`: `[7.5, 8]` 1-sqrt half-integer sandwich
    - `m = 2..18`: `m`-bit dyadic enclosure via `m` Newton sqrts -/
@[inline] def nPowK (a : NIv) (kLo kHi m : Nat) : NIv :=
  let shift := Nat.sub 18 m
  let flo := Nat.shiftRight kLo shift
  let fhi := Nat.shiftRight (Nat.add kHi (Nat.sub (Nat.shiftLeft 1 shift) 1)) shift
  let fLoUse := if Nat.ble a.lo S40 then fhi else flo
  let fHiUse := if Nat.ble S40 a.hi then fhi else flo
  ⟨pow7PlusLo a.lo fLoUse m, pow7PlusHi a.hi fHiUse m⟩

@[inline] def kToNIv (kLo kHi : Nat) : NIv :=
  ⟨Nat.add (Nat.mul 7 S40) (Nat.shiftLeft kLo 22),
   Nat.add (Nat.mul 7 S40) (Nat.shiftLeft kHi 22)⟩

@[inline] def fpUpper40Core (q0 kLo kHi m : Nat) : Nat :=
  forceN (nSq ⟨q0, q0⟩) fun q2 =>
  let oneMq2 : NIv := ⟨Nat.sub S40 q2.hi, Nat.sub S40 q2.lo⟩
  forceN (nInv oneMq2) fun i1mq2 =>
  forceN (nDiv2 i1mq2) fun i2mq2 =>
  forceN (nInv ⟨Nat.add S40 q0, Nat.add S40 q0⟩) fun i1pq =>
  let t1 := nPowK i1mq2 kLo kHi m
  let t2 := nPowK i2mq2 kLo kHi m
  let t3 := nPowK i1pq kLo kHi m
  Nat.add (Nat.add (Nat.mul 4 t1.hi) (Nat.mul 2 t2.hi)) (Nat.mul 4 t3.hi)

/-- Certified upper bound on `F_k(FP(q0))` for ALL `k ∈ [7 + kLo/2^18, 7 + kHi/2^18]`
    using the exact linear trial curve `q0(k_mid)` (`|q0 - q*(k)| < 4e-5`). -/
def fpUpper40 (kLo kHi m : Nat) : Nat :=
  let kMid := Nat.shiftRight (Nat.add kLo kHi) 1
  let q0 := Nat.sub 152938495000 (Nat.mul (Nat.sub kMid K_BASE_18) 35071)
  fpUpper40Core q0 kLo kHi m

/-! ## Continuous-`s` Outer Leaf Checkers (`checkNatCont`, `checkGrad1Cont`) -/

@[inline] def sqLoZ (a : ZIv) : Nat :=
  match a.ln, a.hn with
  | false, false => shF (Nat.mul a.lm a.lm)
  | true, true   => shF (Nat.mul a.hm a.hm)
  | _, _         => 0

@[inline] def diffSqHiZ (a b : ZIv) : Nat :=
  let (_, d1m) := zAdd a.ln a.lm (!b.hn) b.hm
  let (_, d2m) := zAdd a.hn a.hm (!b.ln) b.lm
  let m := if Nat.ble d1m d2m then d2m else d1m
  shC (Nat.mul m m)

/-- Continuous-`s` `NAT` lower-bound checker using adaptive `m`-bit `nPowK`! -/
def checkNatCont (B : Box40) (kLo kHi m : Nat) : Bool :=
  let z0 : ZIv := ⟨false, 0, false, 0⟩
  let q0 := Nat.add S40 (sqLoZ B.b0)
  let q1 := Nat.add S40 (Nat.add (sqLoZ B.b1) (sqLoZ B.b2))
  let q2 := Nat.add S40 (Nat.add (sqLoZ B.b3) (sqLoZ B.b4))
  let q3 := Nat.add S40 (Nat.add (sqLoZ B.b5) (sqLoZ B.b6))
  let d01 := Nat.add (diffSqHiZ B.b0 B.b1) (diffSqHiZ z0 B.b2)
  let d02 := Nat.add (diffSqHiZ B.b0 B.b3) (diffSqHiZ z0 B.b4)
  let d03 := Nat.add (diffSqHiZ B.b0 B.b5) (diffSqHiZ z0 B.b6)
  let d12 := Nat.add (diffSqHiZ B.b1 B.b3) (diffSqHiZ B.b2 B.b4)
  let d13 := Nat.add (diffSqHiZ B.b1 B.b5) (diffSqHiZ B.b2 B.b6)
  let d23 := Nat.add (diffSqHiZ B.b3 B.b5) (diffSqHiZ B.b4 B.b6)
  if Nat.beq d01 0 || Nat.beq d02 0 || Nat.beq d03 0 ||
     Nat.beq d12 0 || Nat.beq d13 0 || Nat.beq d23 0 then false
  else
    let shift := Nat.sub 18 m
    let flo := Nat.shiftRight kLo shift
    let fhi := Nat.shiftRight (Nat.add kHi (Nat.sub (Nat.shiftLeft 1 shift) 1)) shift
    let pLo (r : Nat) : Nat :=
      let fUse := if Nat.ble r S40 then fhi else flo
      pow7PlusLo r fUse m
    let r01 := Nat.div (Nat.mul (Nat.shiftRight q0 1) q1) d01
    let r02 := Nat.div (Nat.mul (Nat.shiftRight q0 1) q2) d02
    let r03 := Nat.div (Nat.mul (Nat.shiftRight q0 1) q3) d03
    let r12 := Nat.div (Nat.mul (Nat.shiftRight q1 1) q2) d12
    let r13 := Nat.div (Nat.mul (Nat.shiftRight q1 1) q3) d13
    let r23 := Nat.div (Nat.mul (Nat.shiftRight q2 1) q3) d23
    let tot :=
      Nat.add (Nat.add (Nat.add (pLo (Nat.shiftRight q0 1)) (pLo (Nat.shiftRight q1 1)))
                       (Nat.add (pLo (Nat.shiftRight q2 1)) (pLo (Nat.shiftRight q3 1))))
        (Nat.add (Nat.add (Nat.add (pLo r01) (pLo r02)) (Nat.add (pLo r03) (pLo r12)))
                 (Nat.add (pLo r13) (pLo r23)))
    Nat.ble (Nat.add (fpUpper40 kLo kHi m) 1) tot

@[inline] def evalPairCont (kLo kHi m : Nat) (kIv hq : NIv) (lq : ZIv)
    (xi yi : ZIv) (isY : Bool) (xj yj : ZIv) : Option ZIv :=
  forceZ (zSubIv xi xj) fun dx =>
  forceZ (zSubIv yi yj) fun dy =>
  forceN (nAdd (zSqToN dx) (zSqToN dy)) fun d2 =>
  if Nat.beq d2.lo 0 then none
  else
    forceN (nAdd ⟨S40, S40⟩ (nAdd (zSqToN xj) (zSqToN yj))) fun qj =>
    forceN (nInv d2) fun id2 =>
    forceN (nPowK (nMul (nMul hq qj) id2) kLo kHi m) fun T =>
    let dc := if isY then dy else dx
    let psi := zSubIv lq (nMulZ (nScale 2 id2) dc)
    some (nMulZ (nMul kIv T) psi)

@[inline] def evalPtCont (kLo kHi m : Nat) (xi yi : ZIv) (isY : Bool) (xA yA xB yB xC yC : ZIv) : Bool :=
  forceN (kToNIv kLo kHi) fun kIv =>
  forceN (nAdd ⟨S40, S40⟩ (nAdd (zSqToN xi) (zSqToN yi))) fun qi =>
  forceN (nInv qi) fun iq =>
  forceN (nDiv2 qi) fun hq =>
  let coordIv := if isY then yi else xi
  forceZ (nMulZ (nScale 2 iq) coordIv) fun lq =>
  forceN (nPowK hq kLo kHi m) fun Ti =>
  let gSelf := nMulZ (nMul (nScale 2 kIv) (nMul Ti iq)) coordIv
  match evalPairCont kLo kHi m kIv hq lq xi yi isY xA yA,
        evalPairCont kLo kHi m kIv hq lq xi yi isY xB yB,
        evalPairCont kLo kHi m kIv hq lq xi yi isY xC yC with
  | some pA, some pB, some pC =>
    let acc := zAddIv (zAddIv gSelf pA) (zAddIv pB pC)
    zPos acc.ln acc.lm || zNegB acc.hn acc.hm
  | _, _, _ => false

/-- Continuous-`s` sparse single-coordinate `GRAD` checker (4 terms only!) with adaptive `m`-bit `nPowK`! -/
def checkGrad1Cont (B : Box40) (kLo kHi coord m : Nat) : Bool :=
  let z0 : ZIv := ⟨false, 0, false, 0⟩
  match coord with
  | 0 => evalPtCont kLo kHi m B.b0 z0 false B.b1 B.b2 B.b3 B.b4 B.b5 B.b6
  | 1 => evalPtCont kLo kHi m B.b1 B.b2 false B.b0 z0 B.b3 B.b4 B.b5 B.b6
  | 2 => evalPtCont kLo kHi m B.b1 B.b2 true  B.b0 z0 B.b3 B.b4 B.b5 B.b6
  | 3 => evalPtCont kLo kHi m B.b3 B.b4 false B.b0 z0 B.b1 B.b2 B.b5 B.b6
  | 4 => evalPtCont kLo kHi m B.b3 B.b4 true  B.b0 z0 B.b1 B.b2 B.b5 B.b6
  | 5 => evalPtCont kLo kHi m B.b5 B.b6 false B.b0 z0 B.b1 B.b2 B.b3 B.b4
  | 6 => evalPtCont kLo kHi m B.b5 B.b6 true  B.b0 z0 B.b1 B.b2 B.b3 B.b4
  | _ => false

end RieszContinuousS.FastOpsCont
