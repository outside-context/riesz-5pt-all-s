import Lean
import RieszContinuousS.RigorousExpLog
import RieszContinuousS.ContinuousEnergy
import RieszContinuousS.TubeCert15To16
import RieszContinuousS.OuterCertProto
import RieszContinuousS.FastSoundCont
import RieszContinuousS.HalfLine40Scalar
import RieszContinuousS.HalfLine40Geom
import RieszContinuousS.HalfLine40

/-!
# RieszContinuousS.Audit

Compile-time axiom and soundness audit for the `RieszContinuousS` Lean `v4.36.0` package.
Fails compilation if any audited theorem uses an axiom outside
`{propext, Classical.choice, Quot.sound}` — strictly forbidding `sorryAx`, `Lean.ofReduceBool`,
`Lean.trustCompiler`, or any custom axiom.
-/

open Lean in
#eval show MetaM Unit from do
  let allowed : Std.HashSet Name :=
    Std.HashSet.ofList [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Name := [
    -- Core transcendental enclosures & 256-tile inner tube [15 + 25/512, 16]
    ``RieszContinuousS.RigorousExpLog.fSqrt_sound,
    ``RieszContinuousS.RigorousExpLog.fExp_sound,
    ``RieszContinuousS.RigorousExpLog.fLogPos_sound,
    ``RieszContinuousS.RigorousExpLog.fRpowSharp_sound,
    ``RieszContinuousS.ContinuousEnergy.exists_unique_qStar,
    ``RieszContinuousS.ContinuousEnergy.gradFk_7_fpCP_zero,
    ``RieszContinuousS.ContinuousEnergy.hessFk_W_sound,
    ``RieszContinuousS.ContinuousEnergy.riesz_continuous_s_tube_tile_unique,
    ``RieszContinuousS.TubeShard0.tile_000_ok,
    ``RieszContinuousS.TubeShard31.tile_255_ok,
    ``RieszContinuousS.TubeCert15To16.riesz_continuous_s_15_25_512_to_16_inner_tube_ball_unique,
    ``RieszContinuousS.TubeCert15To16.riesz_continuous_s_15_25_512_to_16_inner_tube_unique,
    ``RieszContinuousS.TubeCert15To16.nonColliding7_lift7ToSphere_onSphere_and_pairwise_ne,
    ``RieszContinuousS.TubeCert15To16.fpCP_lifted_congruent_squarePyramid,
    ``RieszContinuousS.OuterCertProto.FkStereo7_fpCP_eq,
    ``RieszContinuousS.OuterCertProto.outerLeaf_sound,
    ``RieszContinuousS.OuterCertProto.leaf00_ok,
    ``RieszContinuousS.OuterCertProto.leaf31_ok,
    ``RieszContinuousS.OuterCertProto.outer_proto_32_all_sound,
    -- Adaptive m-bit pure-Nat continuous-s outer engine soundness (542x speedup)
    ``RieszContinuousS.FastSoundCont.checkNatCont_sound,
    ``RieszContinuousS.FastSoundCont.checkGrad1Cont_sound,
    ``RieszContinuousS.FastSoundCont.bench32_all_continuous_s_eliminated,
    -- Pure-kernel unbounded half-line [40, ∞) optimality, uniqueness, and unscaled/O(3) bridge
    ``RieszContinuousS.HalfLine40Scalar.Uk_strictAnti,
    ``RieszContinuousS.HalfLine40Scalar.Mk_unique_min,
    ``RieszContinuousS.HalfLine40Geom.squarePyramid_onSphere,
    ``RieszContinuousS.HalfLine40Geom.squarePyramid_pairwise_ne,
    ``RieszContinuousS.HalfLine40Geom.min_pair_t_lt_016,
    ``RieszContinuousS.HalfLine40Geom.largest_gap_sin_d_lt_020,
    ``RieszContinuousS.HalfLine40.halfline_40_master,
    ``RieszContinuousS.HalfLine40.riesz_S2_halfline_40_to_infty_optimal,
    ``RieszContinuousS.HalfLine40.riesz_S2_halfline_40_to_infty_unique,
    ``RieszContinuousS.HalfLine40.FkSphere_eq_two_rpow_mul_rieszEnergy,
    ``RieszContinuousS.HalfLine40.isOrtho3_add,
    ``RieszContinuousS.HalfLine40.isOrtho3_smul,
    ``RieszContinuousS.HalfLine40.isOrtho3_has_inverse,
    ``RieszContinuousS.HalfLine40.isOrtho3_bijective,
    ``RieszContinuousS.HalfLine40.riesz_S2_halfline_40_to_infty_unscaled_optimal,
    ``RieszContinuousS.HalfLine40.riesz_S2_halfline_40_to_infty_unscaled_unique
  ]
  for decl in targets do
    let axs ← collectAxioms decl
    for ax in axs do
      if !allowed.contains ax then
        throwError "AUDIT FAILURE: {decl} depends on disallowed axiom {ax}!"
    IO.println s!"AUDIT PASS: {decl} -> {axs.toList}"
  IO.println s!"ALL {targets.length} HEADLINE THEOREMS PASSED STANDARD-AXIOM KERNEL AUDIT!"

#print axioms RieszContinuousS.TubeCert15To16.riesz_continuous_s_15_25_512_to_16_inner_tube_ball_unique
#print axioms RieszContinuousS.TubeCert15To16.riesz_continuous_s_15_25_512_to_16_inner_tube_unique
#print axioms RieszContinuousS.TubeCert15To16.nonColliding7_lift7ToSphere_onSphere_and_pairwise_ne
#print axioms RieszContinuousS.TubeCert15To16.fpCP_lifted_congruent_squarePyramid
#print axioms RieszContinuousS.FastSoundCont.checkNatCont_sound
#print axioms RieszContinuousS.FastSoundCont.checkGrad1Cont_sound
#print axioms RieszContinuousS.FastSoundCont.bench32_all_continuous_s_eliminated
#print axioms RieszContinuousS.HalfLine40Scalar.Uk_strictAnti
#print axioms RieszContinuousS.HalfLine40Scalar.Mk_unique_min
#print axioms RieszContinuousS.HalfLine40Geom.largest_gap_sin_d_lt_020
#print axioms RieszContinuousS.HalfLine40.riesz_S2_halfline_40_to_infty_optimal
#print axioms RieszContinuousS.HalfLine40.riesz_S2_halfline_40_to_infty_unique
#print axioms RieszContinuousS.HalfLine40.isOrtho3_bijective
#print axioms RieszContinuousS.HalfLine40.riesz_S2_halfline_40_to_infty_unscaled_optimal
#print axioms RieszContinuousS.HalfLine40.riesz_S2_halfline_40_to_infty_unscaled_unique
