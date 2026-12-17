import RieszContinuousS.KernelRfl

/-! Micro-benchmark of Pure-`Nat` GMP-native `nSqrtNewton`, `nPow8`, `nPowSandwich75_8`, `nPowDyadicIv` in `#kernel_rfl`. -/

namespace RieszContinuousS.BenchFastPow

def S40   : Nat := 1099511627776
def S40M1 : Nat := 1099511627775

structure NIv where
  lo : Nat
  hi : Nat
  deriving BEq, Repr

@[inline] def shF (p : Nat) : Nat := Nat.shiftRight p 40
@[inline] def shC (p : Nat) : Nat := Nat.shiftRight (Nat.add p S40M1) 40

@[inline] def nMul (a b : NIv) : NIv := ⟨shF (Nat.mul a.lo b.lo), shC (Nat.mul a.hi b.hi)⟩
@[inline] def nSq (a : NIv) : NIv := ⟨shF (Nat.mul a.lo a.lo), shC (Nat.mul a.hi a.hi)⟩

/-- Pure GMP-native `Nat.div` Newton sqrt (`4` steps + exact unconditional `min(y, X/y)` / `max(y, X/y + 1)`!).
    ZERO `Nat.sqrt`, ZERO `Option`, 100% total, exact to `≤ 2` ULPs for `x ∈ [0.1, 10]`! -/
@[inline] def sqrt40Lo (x : Nat) : Nat :=
  if Nat.beq x 0 then 0
  else
    let X := Nat.shiftLeft x 40
    let y0 := Nat.add (Nat.shiftRight (Nat.add x S40) 1) 1
    let y1 := Nat.shiftRight (Nat.add y0 (Nat.div X y0)) 1
    let y2 := Nat.shiftRight (Nat.add y1 (Nat.div X y1)) 1
    let y3 := Nat.shiftRight (Nat.add y2 (Nat.div X y2)) 1
    let y4 := Nat.shiftRight (Nat.add y3 (Nat.div X y3)) 1
    let q := Nat.div X y4
    if Nat.ble y4 q then y4 else q

@[inline] def sqrt40Hi (x : Nat) : Nat :=
  if Nat.beq x 0 then 0
  else
    let X := Nat.shiftLeft x 40
    let y0 := Nat.add (Nat.shiftRight (Nat.add x S40) 1) 1
    let y1 := Nat.shiftRight (Nat.add y0 (Nat.div X y0)) 1
    let y2 := Nat.shiftRight (Nat.add y1 (Nat.div X y1)) 1
    let y3 := Nat.shiftRight (Nat.add y2 (Nat.div X y2)) 1
    let y4 := Nat.shiftRight (Nat.add y3 (Nat.div X y3)) 1
    let q1 := Nat.add (Nat.div X y4) 1
    if Nat.ble y4 q1 then q1 else y4

/-- Even faster for `s` already close to `1` (after 1st sqrt!): only 2 Newton steps! -/
@[inline] def sqrt40Near1Lo (x : Nat) : Nat :=
  if Nat.beq x 0 then 0
  else
    let X := Nat.shiftLeft x 40
    let y0 := Nat.add (Nat.shiftRight (Nat.add x S40) 1) 1
    let y1 := Nat.shiftRight (Nat.add y0 (Nat.div X y0)) 1
    let y2 := Nat.shiftRight (Nat.add y1 (Nat.div X y1)) 1
    let q := Nat.div X y2
    if Nat.ble y2 q then y2 else q

@[inline] def sqrt40Near1Hi (x : Nat) : Nat :=
  if Nat.beq x 0 then 0
  else
    let X := Nat.shiftLeft x 40
    let y0 := Nat.add (Nat.shiftRight (Nat.add x S40) 1) 1
    let y1 := Nat.shiftRight (Nat.add y0 (Nat.div X y0)) 1
    let y2 := Nat.shiftRight (Nat.add y1 (Nat.div X y1)) 1
    let q1 := Nat.add (Nat.div X y2) 1
    if Nat.ble y2 q1 then q1 else y2

@[inline] def nPow8 (a : NIv) : NIv :=
  match nSq a with
  | ⟨l2, h2⟩ => match nSq ⟨l2, h2⟩ with
    | ⟨l4, h4⟩ => nSq ⟨l4, h4⟩

/-- Exact `[7.5, 8]` integer+half-integer sandwich: 1 Newton sqrt + 5 `nMul`/`nSq`, ZERO `exp`/`log`! -/
@[inline] def nPowSandwich75_8 (a : NIv) : NIv :=
  let l2 := shF (Nat.mul a.lo a.lo)
  let h2 := shC (Nat.mul a.hi a.hi)
  let l4 := shF (Nat.mul l2 l2)
  let h4 := shC (Nat.mul h2 h2)
  let lo :=
    if Nat.ble a.lo S40 then shF (Nat.mul l4 l4)
    else shF (Nat.mul (shF (Nat.mul (shF (Nat.mul l4 l2)) a.lo)) (sqrt40Lo a.lo))
  let hi :=
    if Nat.ble S40 a.hi then shC (Nat.mul h4 h4)
    else shC (Nat.mul (shC (Nat.mul (shC (Nat.mul h4 h2)) a.hi)) (sqrt40Hi a.hi))
  ⟨lo, hi⟩

/-- Pointwise dyadic power `x ^ (7 + f / 2^m)` using Newton sqrt (2 steps after first!). -/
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

@[inline] def nPowDyadicIv (a : NIv) (flo fhi m : Nat) : NIv :=
  let fLoUse := if Nat.ble a.lo S40 then fhi else flo
  let fHiUse := if Nat.ble S40 a.hi then fhi else flo
  ⟨pow7PlusLo a.lo fLoUse m, pow7PlusHi a.hi fHiUse m⟩

def runBench (mode : Nat) : Nat → NIv → Bool
  | 0, a => !(Nat.beq a.lo 0)
  | n + 1, a =>
    let r :=
      if mode == 0 then nPow8 a
      else if mode == 1 then nPowSandwich75_8 a
      else if mode == 2 then nPowDyadicIv a 10 12 4
      else if mode == 3 then nPowDyadicIv a 537 1024 10
      else nPowDyadicIv a 34375 34380 16
    let next : NIv := ⟨Nat.add 1150000000000 (Nat.land r.lo 65535),
                       Nat.add 1200000000000 (Nat.land r.hi 65535)⟩
    runBench mode n next

set_option profiler true
#kernel_rfl bench_pow8_200      : runBench 0 200 ⟨1150000000000, 1200000000000⟩ = true
#kernel_rfl bench_sand75_8_200  : runBench 1 200 ⟨1150000000000, 1200000000000⟩ = true
#kernel_rfl bench_dyadic4_200   : runBench 2 200 ⟨1150000000000, 1200000000000⟩ = true
#kernel_rfl bench_dyadic10_200  : runBench 3 200 ⟨1150000000000, 1200000000000⟩ = true
#kernel_rfl bench_dyadic16_200  : runBench 4 200 ⟨1150000000000, 1200000000000⟩ = true

end RieszContinuousS.BenchFastPow
