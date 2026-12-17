import RieszContinuousS.TubeShard0
import RieszContinuousS.TubeShard1
import RieszContinuousS.TubeShard2
import RieszContinuousS.TubeShard3
import RieszContinuousS.TubeShard4
import RieszContinuousS.TubeShard5
import RieszContinuousS.TubeShard6
import RieszContinuousS.TubeShard7
import RieszContinuousS.TubeShard8
import RieszContinuousS.TubeShard9
import RieszContinuousS.TubeShard10
import RieszContinuousS.TubeShard11
import RieszContinuousS.TubeShard12
import RieszContinuousS.TubeShard13
import RieszContinuousS.TubeShard14
import RieszContinuousS.TubeShard15
import RieszContinuousS.TubeShard16
import RieszContinuousS.TubeShard17
import RieszContinuousS.TubeShard18
import RieszContinuousS.TubeShard19
import RieszContinuousS.TubeShard20
import RieszContinuousS.TubeShard21
import RieszContinuousS.TubeShard22
import RieszContinuousS.TubeShard23
import RieszContinuousS.TubeShard24
import RieszContinuousS.TubeShard25
import RieszContinuousS.TubeShard26
import RieszContinuousS.TubeShard27
import RieszContinuousS.TubeShard28
import RieszContinuousS.TubeShard29
import RieszContinuousS.TubeShard30
import RieszContinuousS.TubeShard31
import RieszContinuousS.HalfLine40Geom

/-!
# RieszContinuousS.TubeCert15To16

Kernel-checked Lean `v4.36.0` proof of the continuous-exponent inner-basin tube uniqueness
theorem across the entire unbroken real interval `s ∈ [15 + 25/512, 16]` across 256 contiguous
certified tiles (`32` shards × `8` tiles), using strictly `[propext, Classical.choice, Quot.sound]`.

Exposes BOTH:
1. `riesz_continuous_s_15_25_512_to_16_inner_tube_unique`: boxwise uniqueness on each certified tile, AND
2. `riesz_continuous_s_15_25_512_to_16_inner_tube_ball_unique`: **explicit uniform positive-radius
   neighborhood uniqueness** (`ε = 2⁻¹⁶` in every coordinate) together with explicit `NonColliding7 v`
   throughout the ball around `fpCP (qStar (s / 2))` for every real `s ∈ [15 + 25/512, 16]`.
-/

namespace RieszContinuousS.TubeCert15To16

open RieszContinuousS.RigorousExpLog
open RieszContinuousS.ContinuousEnergy

/-- Certified interior margin check: every coordinate of `fpCP_iv tile.qIv` lies strictly inside
    `tile.box` with margin at least `margin` in `2⁻⁵⁰` fixed-point units (`2³⁴ = 2⁻¹⁶ · 2⁵⁰`). -/
def checkTileMargin (margin : Int) (tile : TubeTileData) : Bool :=
  let c := fpCP_iv tile.qIv
  all7 fun m => decide ((tile.box m).1 + margin ≤ (c m).1 ∧ (c m).2 + margin ≤ (tile.box m).2)

/-- All 256 contiguous certified inner-basin tiles spanning `s ∈ [15 + 25/512, 16]`. -/
private def shardTiles0 : List TubeTileData := [RieszContinuousS.TubeShard0.tile_000, RieszContinuousS.TubeShard0.tile_001, RieszContinuousS.TubeShard0.tile_002, RieszContinuousS.TubeShard0.tile_003, RieszContinuousS.TubeShard0.tile_004, RieszContinuousS.TubeShard0.tile_005, RieszContinuousS.TubeShard0.tile_006, RieszContinuousS.TubeShard0.tile_007]
private lemma shardTiles0_ok : List.Forall (fun t => checkTubeTile t = true) shardTiles0 := And.intro RieszContinuousS.TubeShard0.tile_000_ok (And.intro RieszContinuousS.TubeShard0.tile_001_ok (And.intro RieszContinuousS.TubeShard0.tile_002_ok (And.intro RieszContinuousS.TubeShard0.tile_003_ok (And.intro RieszContinuousS.TubeShard0.tile_004_ok (And.intro RieszContinuousS.TubeShard0.tile_005_ok (And.intro RieszContinuousS.TubeShard0.tile_006_ok (RieszContinuousS.TubeShard0.tile_007_ok)))))))
private def shardTiles1 : List TubeTileData := [RieszContinuousS.TubeShard1.tile_008, RieszContinuousS.TubeShard1.tile_009, RieszContinuousS.TubeShard1.tile_010, RieszContinuousS.TubeShard1.tile_011, RieszContinuousS.TubeShard1.tile_012, RieszContinuousS.TubeShard1.tile_013, RieszContinuousS.TubeShard1.tile_014, RieszContinuousS.TubeShard1.tile_015]
private lemma shardTiles1_ok : List.Forall (fun t => checkTubeTile t = true) shardTiles1 := And.intro RieszContinuousS.TubeShard1.tile_008_ok (And.intro RieszContinuousS.TubeShard1.tile_009_ok (And.intro RieszContinuousS.TubeShard1.tile_010_ok (And.intro RieszContinuousS.TubeShard1.tile_011_ok (And.intro RieszContinuousS.TubeShard1.tile_012_ok (And.intro RieszContinuousS.TubeShard1.tile_013_ok (And.intro RieszContinuousS.TubeShard1.tile_014_ok (RieszContinuousS.TubeShard1.tile_015_ok)))))))
private def shardTiles2 : List TubeTileData := [RieszContinuousS.TubeShard2.tile_016, RieszContinuousS.TubeShard2.tile_017, RieszContinuousS.TubeShard2.tile_018, RieszContinuousS.TubeShard2.tile_019, RieszContinuousS.TubeShard2.tile_020, RieszContinuousS.TubeShard2.tile_021, RieszContinuousS.TubeShard2.tile_022, RieszContinuousS.TubeShard2.tile_023]
private lemma shardTiles2_ok : List.Forall (fun t => checkTubeTile t = true) shardTiles2 := And.intro RieszContinuousS.TubeShard2.tile_016_ok (And.intro RieszContinuousS.TubeShard2.tile_017_ok (And.intro RieszContinuousS.TubeShard2.tile_018_ok (And.intro RieszContinuousS.TubeShard2.tile_019_ok (And.intro RieszContinuousS.TubeShard2.tile_020_ok (And.intro RieszContinuousS.TubeShard2.tile_021_ok (And.intro RieszContinuousS.TubeShard2.tile_022_ok (RieszContinuousS.TubeShard2.tile_023_ok)))))))
private def shardTiles3 : List TubeTileData := [RieszContinuousS.TubeShard3.tile_024, RieszContinuousS.TubeShard3.tile_025, RieszContinuousS.TubeShard3.tile_026, RieszContinuousS.TubeShard3.tile_027, RieszContinuousS.TubeShard3.tile_028, RieszContinuousS.TubeShard3.tile_029, RieszContinuousS.TubeShard3.tile_030, RieszContinuousS.TubeShard3.tile_031]
private lemma shardTiles3_ok : List.Forall (fun t => checkTubeTile t = true) shardTiles3 := And.intro RieszContinuousS.TubeShard3.tile_024_ok (And.intro RieszContinuousS.TubeShard3.tile_025_ok (And.intro RieszContinuousS.TubeShard3.tile_026_ok (And.intro RieszContinuousS.TubeShard3.tile_027_ok (And.intro RieszContinuousS.TubeShard3.tile_028_ok (And.intro RieszContinuousS.TubeShard3.tile_029_ok (And.intro RieszContinuousS.TubeShard3.tile_030_ok (RieszContinuousS.TubeShard3.tile_031_ok)))))))
private def shardTiles4 : List TubeTileData := [RieszContinuousS.TubeShard4.tile_032, RieszContinuousS.TubeShard4.tile_033, RieszContinuousS.TubeShard4.tile_034, RieszContinuousS.TubeShard4.tile_035, RieszContinuousS.TubeShard4.tile_036, RieszContinuousS.TubeShard4.tile_037, RieszContinuousS.TubeShard4.tile_038, RieszContinuousS.TubeShard4.tile_039]
private lemma shardTiles4_ok : List.Forall (fun t => checkTubeTile t = true) shardTiles4 := And.intro RieszContinuousS.TubeShard4.tile_032_ok (And.intro RieszContinuousS.TubeShard4.tile_033_ok (And.intro RieszContinuousS.TubeShard4.tile_034_ok (And.intro RieszContinuousS.TubeShard4.tile_035_ok (And.intro RieszContinuousS.TubeShard4.tile_036_ok (And.intro RieszContinuousS.TubeShard4.tile_037_ok (And.intro RieszContinuousS.TubeShard4.tile_038_ok (RieszContinuousS.TubeShard4.tile_039_ok)))))))
private def shardTiles5 : List TubeTileData := [RieszContinuousS.TubeShard5.tile_040, RieszContinuousS.TubeShard5.tile_041, RieszContinuousS.TubeShard5.tile_042, RieszContinuousS.TubeShard5.tile_043, RieszContinuousS.TubeShard5.tile_044, RieszContinuousS.TubeShard5.tile_045, RieszContinuousS.TubeShard5.tile_046, RieszContinuousS.TubeShard5.tile_047]
private lemma shardTiles5_ok : List.Forall (fun t => checkTubeTile t = true) shardTiles5 := And.intro RieszContinuousS.TubeShard5.tile_040_ok (And.intro RieszContinuousS.TubeShard5.tile_041_ok (And.intro RieszContinuousS.TubeShard5.tile_042_ok (And.intro RieszContinuousS.TubeShard5.tile_043_ok (And.intro RieszContinuousS.TubeShard5.tile_044_ok (And.intro RieszContinuousS.TubeShard5.tile_045_ok (And.intro RieszContinuousS.TubeShard5.tile_046_ok (RieszContinuousS.TubeShard5.tile_047_ok)))))))
private def shardTiles6 : List TubeTileData := [RieszContinuousS.TubeShard6.tile_048, RieszContinuousS.TubeShard6.tile_049, RieszContinuousS.TubeShard6.tile_050, RieszContinuousS.TubeShard6.tile_051, RieszContinuousS.TubeShard6.tile_052, RieszContinuousS.TubeShard6.tile_053, RieszContinuousS.TubeShard6.tile_054, RieszContinuousS.TubeShard6.tile_055]
private lemma shardTiles6_ok : List.Forall (fun t => checkTubeTile t = true) shardTiles6 := And.intro RieszContinuousS.TubeShard6.tile_048_ok (And.intro RieszContinuousS.TubeShard6.tile_049_ok (And.intro RieszContinuousS.TubeShard6.tile_050_ok (And.intro RieszContinuousS.TubeShard6.tile_051_ok (And.intro RieszContinuousS.TubeShard6.tile_052_ok (And.intro RieszContinuousS.TubeShard6.tile_053_ok (And.intro RieszContinuousS.TubeShard6.tile_054_ok (RieszContinuousS.TubeShard6.tile_055_ok)))))))
private def shardTiles7 : List TubeTileData := [RieszContinuousS.TubeShard7.tile_056, RieszContinuousS.TubeShard7.tile_057, RieszContinuousS.TubeShard7.tile_058, RieszContinuousS.TubeShard7.tile_059, RieszContinuousS.TubeShard7.tile_060, RieszContinuousS.TubeShard7.tile_061, RieszContinuousS.TubeShard7.tile_062, RieszContinuousS.TubeShard7.tile_063]
private lemma shardTiles7_ok : List.Forall (fun t => checkTubeTile t = true) shardTiles7 := And.intro RieszContinuousS.TubeShard7.tile_056_ok (And.intro RieszContinuousS.TubeShard7.tile_057_ok (And.intro RieszContinuousS.TubeShard7.tile_058_ok (And.intro RieszContinuousS.TubeShard7.tile_059_ok (And.intro RieszContinuousS.TubeShard7.tile_060_ok (And.intro RieszContinuousS.TubeShard7.tile_061_ok (And.intro RieszContinuousS.TubeShard7.tile_062_ok (RieszContinuousS.TubeShard7.tile_063_ok)))))))
private def shardTiles8 : List TubeTileData := [RieszContinuousS.TubeShard8.tile_064, RieszContinuousS.TubeShard8.tile_065, RieszContinuousS.TubeShard8.tile_066, RieszContinuousS.TubeShard8.tile_067, RieszContinuousS.TubeShard8.tile_068, RieszContinuousS.TubeShard8.tile_069, RieszContinuousS.TubeShard8.tile_070, RieszContinuousS.TubeShard8.tile_071]
private lemma shardTiles8_ok : List.Forall (fun t => checkTubeTile t = true) shardTiles8 := And.intro RieszContinuousS.TubeShard8.tile_064_ok (And.intro RieszContinuousS.TubeShard8.tile_065_ok (And.intro RieszContinuousS.TubeShard8.tile_066_ok (And.intro RieszContinuousS.TubeShard8.tile_067_ok (And.intro RieszContinuousS.TubeShard8.tile_068_ok (And.intro RieszContinuousS.TubeShard8.tile_069_ok (And.intro RieszContinuousS.TubeShard8.tile_070_ok (RieszContinuousS.TubeShard8.tile_071_ok)))))))
private def shardTiles9 : List TubeTileData := [RieszContinuousS.TubeShard9.tile_072, RieszContinuousS.TubeShard9.tile_073, RieszContinuousS.TubeShard9.tile_074, RieszContinuousS.TubeShard9.tile_075, RieszContinuousS.TubeShard9.tile_076, RieszContinuousS.TubeShard9.tile_077, RieszContinuousS.TubeShard9.tile_078, RieszContinuousS.TubeShard9.tile_079]
private lemma shardTiles9_ok : List.Forall (fun t => checkTubeTile t = true) shardTiles9 := And.intro RieszContinuousS.TubeShard9.tile_072_ok (And.intro RieszContinuousS.TubeShard9.tile_073_ok (And.intro RieszContinuousS.TubeShard9.tile_074_ok (And.intro RieszContinuousS.TubeShard9.tile_075_ok (And.intro RieszContinuousS.TubeShard9.tile_076_ok (And.intro RieszContinuousS.TubeShard9.tile_077_ok (And.intro RieszContinuousS.TubeShard9.tile_078_ok (RieszContinuousS.TubeShard9.tile_079_ok)))))))
private def shardTiles10 : List TubeTileData := [RieszContinuousS.TubeShard10.tile_080, RieszContinuousS.TubeShard10.tile_081, RieszContinuousS.TubeShard10.tile_082, RieszContinuousS.TubeShard10.tile_083, RieszContinuousS.TubeShard10.tile_084, RieszContinuousS.TubeShard10.tile_085, RieszContinuousS.TubeShard10.tile_086, RieszContinuousS.TubeShard10.tile_087]
private lemma shardTiles10_ok : List.Forall (fun t => checkTubeTile t = true) shardTiles10 := And.intro RieszContinuousS.TubeShard10.tile_080_ok (And.intro RieszContinuousS.TubeShard10.tile_081_ok (And.intro RieszContinuousS.TubeShard10.tile_082_ok (And.intro RieszContinuousS.TubeShard10.tile_083_ok (And.intro RieszContinuousS.TubeShard10.tile_084_ok (And.intro RieszContinuousS.TubeShard10.tile_085_ok (And.intro RieszContinuousS.TubeShard10.tile_086_ok (RieszContinuousS.TubeShard10.tile_087_ok)))))))
private def shardTiles11 : List TubeTileData := [RieszContinuousS.TubeShard11.tile_088, RieszContinuousS.TubeShard11.tile_089, RieszContinuousS.TubeShard11.tile_090, RieszContinuousS.TubeShard11.tile_091, RieszContinuousS.TubeShard11.tile_092, RieszContinuousS.TubeShard11.tile_093, RieszContinuousS.TubeShard11.tile_094, RieszContinuousS.TubeShard11.tile_095]
private lemma shardTiles11_ok : List.Forall (fun t => checkTubeTile t = true) shardTiles11 := And.intro RieszContinuousS.TubeShard11.tile_088_ok (And.intro RieszContinuousS.TubeShard11.tile_089_ok (And.intro RieszContinuousS.TubeShard11.tile_090_ok (And.intro RieszContinuousS.TubeShard11.tile_091_ok (And.intro RieszContinuousS.TubeShard11.tile_092_ok (And.intro RieszContinuousS.TubeShard11.tile_093_ok (And.intro RieszContinuousS.TubeShard11.tile_094_ok (RieszContinuousS.TubeShard11.tile_095_ok)))))))
private def shardTiles12 : List TubeTileData := [RieszContinuousS.TubeShard12.tile_096, RieszContinuousS.TubeShard12.tile_097, RieszContinuousS.TubeShard12.tile_098, RieszContinuousS.TubeShard12.tile_099, RieszContinuousS.TubeShard12.tile_100, RieszContinuousS.TubeShard12.tile_101, RieszContinuousS.TubeShard12.tile_102, RieszContinuousS.TubeShard12.tile_103]
private lemma shardTiles12_ok : List.Forall (fun t => checkTubeTile t = true) shardTiles12 := And.intro RieszContinuousS.TubeShard12.tile_096_ok (And.intro RieszContinuousS.TubeShard12.tile_097_ok (And.intro RieszContinuousS.TubeShard12.tile_098_ok (And.intro RieszContinuousS.TubeShard12.tile_099_ok (And.intro RieszContinuousS.TubeShard12.tile_100_ok (And.intro RieszContinuousS.TubeShard12.tile_101_ok (And.intro RieszContinuousS.TubeShard12.tile_102_ok (RieszContinuousS.TubeShard12.tile_103_ok)))))))
private def shardTiles13 : List TubeTileData := [RieszContinuousS.TubeShard13.tile_104, RieszContinuousS.TubeShard13.tile_105, RieszContinuousS.TubeShard13.tile_106, RieszContinuousS.TubeShard13.tile_107, RieszContinuousS.TubeShard13.tile_108, RieszContinuousS.TubeShard13.tile_109, RieszContinuousS.TubeShard13.tile_110, RieszContinuousS.TubeShard13.tile_111]
private lemma shardTiles13_ok : List.Forall (fun t => checkTubeTile t = true) shardTiles13 := And.intro RieszContinuousS.TubeShard13.tile_104_ok (And.intro RieszContinuousS.TubeShard13.tile_105_ok (And.intro RieszContinuousS.TubeShard13.tile_106_ok (And.intro RieszContinuousS.TubeShard13.tile_107_ok (And.intro RieszContinuousS.TubeShard13.tile_108_ok (And.intro RieszContinuousS.TubeShard13.tile_109_ok (And.intro RieszContinuousS.TubeShard13.tile_110_ok (RieszContinuousS.TubeShard13.tile_111_ok)))))))
private def shardTiles14 : List TubeTileData := [RieszContinuousS.TubeShard14.tile_112, RieszContinuousS.TubeShard14.tile_113, RieszContinuousS.TubeShard14.tile_114, RieszContinuousS.TubeShard14.tile_115, RieszContinuousS.TubeShard14.tile_116, RieszContinuousS.TubeShard14.tile_117, RieszContinuousS.TubeShard14.tile_118, RieszContinuousS.TubeShard14.tile_119]
private lemma shardTiles14_ok : List.Forall (fun t => checkTubeTile t = true) shardTiles14 := And.intro RieszContinuousS.TubeShard14.tile_112_ok (And.intro RieszContinuousS.TubeShard14.tile_113_ok (And.intro RieszContinuousS.TubeShard14.tile_114_ok (And.intro RieszContinuousS.TubeShard14.tile_115_ok (And.intro RieszContinuousS.TubeShard14.tile_116_ok (And.intro RieszContinuousS.TubeShard14.tile_117_ok (And.intro RieszContinuousS.TubeShard14.tile_118_ok (RieszContinuousS.TubeShard14.tile_119_ok)))))))
private def shardTiles15 : List TubeTileData := [RieszContinuousS.TubeShard15.tile_120, RieszContinuousS.TubeShard15.tile_121, RieszContinuousS.TubeShard15.tile_122, RieszContinuousS.TubeShard15.tile_123, RieszContinuousS.TubeShard15.tile_124, RieszContinuousS.TubeShard15.tile_125, RieszContinuousS.TubeShard15.tile_126, RieszContinuousS.TubeShard15.tile_127]
private lemma shardTiles15_ok : List.Forall (fun t => checkTubeTile t = true) shardTiles15 := And.intro RieszContinuousS.TubeShard15.tile_120_ok (And.intro RieszContinuousS.TubeShard15.tile_121_ok (And.intro RieszContinuousS.TubeShard15.tile_122_ok (And.intro RieszContinuousS.TubeShard15.tile_123_ok (And.intro RieszContinuousS.TubeShard15.tile_124_ok (And.intro RieszContinuousS.TubeShard15.tile_125_ok (And.intro RieszContinuousS.TubeShard15.tile_126_ok (RieszContinuousS.TubeShard15.tile_127_ok)))))))
private def shardTiles16 : List TubeTileData := [RieszContinuousS.TubeShard16.tile_128, RieszContinuousS.TubeShard16.tile_129, RieszContinuousS.TubeShard16.tile_130, RieszContinuousS.TubeShard16.tile_131, RieszContinuousS.TubeShard16.tile_132, RieszContinuousS.TubeShard16.tile_133, RieszContinuousS.TubeShard16.tile_134, RieszContinuousS.TubeShard16.tile_135]
private lemma shardTiles16_ok : List.Forall (fun t => checkTubeTile t = true) shardTiles16 := And.intro RieszContinuousS.TubeShard16.tile_128_ok (And.intro RieszContinuousS.TubeShard16.tile_129_ok (And.intro RieszContinuousS.TubeShard16.tile_130_ok (And.intro RieszContinuousS.TubeShard16.tile_131_ok (And.intro RieszContinuousS.TubeShard16.tile_132_ok (And.intro RieszContinuousS.TubeShard16.tile_133_ok (And.intro RieszContinuousS.TubeShard16.tile_134_ok (RieszContinuousS.TubeShard16.tile_135_ok)))))))
private def shardTiles17 : List TubeTileData := [RieszContinuousS.TubeShard17.tile_136, RieszContinuousS.TubeShard17.tile_137, RieszContinuousS.TubeShard17.tile_138, RieszContinuousS.TubeShard17.tile_139, RieszContinuousS.TubeShard17.tile_140, RieszContinuousS.TubeShard17.tile_141, RieszContinuousS.TubeShard17.tile_142, RieszContinuousS.TubeShard17.tile_143]
private lemma shardTiles17_ok : List.Forall (fun t => checkTubeTile t = true) shardTiles17 := And.intro RieszContinuousS.TubeShard17.tile_136_ok (And.intro RieszContinuousS.TubeShard17.tile_137_ok (And.intro RieszContinuousS.TubeShard17.tile_138_ok (And.intro RieszContinuousS.TubeShard17.tile_139_ok (And.intro RieszContinuousS.TubeShard17.tile_140_ok (And.intro RieszContinuousS.TubeShard17.tile_141_ok (And.intro RieszContinuousS.TubeShard17.tile_142_ok (RieszContinuousS.TubeShard17.tile_143_ok)))))))
private def shardTiles18 : List TubeTileData := [RieszContinuousS.TubeShard18.tile_144, RieszContinuousS.TubeShard18.tile_145, RieszContinuousS.TubeShard18.tile_146, RieszContinuousS.TubeShard18.tile_147, RieszContinuousS.TubeShard18.tile_148, RieszContinuousS.TubeShard18.tile_149, RieszContinuousS.TubeShard18.tile_150, RieszContinuousS.TubeShard18.tile_151]
private lemma shardTiles18_ok : List.Forall (fun t => checkTubeTile t = true) shardTiles18 := And.intro RieszContinuousS.TubeShard18.tile_144_ok (And.intro RieszContinuousS.TubeShard18.tile_145_ok (And.intro RieszContinuousS.TubeShard18.tile_146_ok (And.intro RieszContinuousS.TubeShard18.tile_147_ok (And.intro RieszContinuousS.TubeShard18.tile_148_ok (And.intro RieszContinuousS.TubeShard18.tile_149_ok (And.intro RieszContinuousS.TubeShard18.tile_150_ok (RieszContinuousS.TubeShard18.tile_151_ok)))))))
private def shardTiles19 : List TubeTileData := [RieszContinuousS.TubeShard19.tile_152, RieszContinuousS.TubeShard19.tile_153, RieszContinuousS.TubeShard19.tile_154, RieszContinuousS.TubeShard19.tile_155, RieszContinuousS.TubeShard19.tile_156, RieszContinuousS.TubeShard19.tile_157, RieszContinuousS.TubeShard19.tile_158, RieszContinuousS.TubeShard19.tile_159]
private lemma shardTiles19_ok : List.Forall (fun t => checkTubeTile t = true) shardTiles19 := And.intro RieszContinuousS.TubeShard19.tile_152_ok (And.intro RieszContinuousS.TubeShard19.tile_153_ok (And.intro RieszContinuousS.TubeShard19.tile_154_ok (And.intro RieszContinuousS.TubeShard19.tile_155_ok (And.intro RieszContinuousS.TubeShard19.tile_156_ok (And.intro RieszContinuousS.TubeShard19.tile_157_ok (And.intro RieszContinuousS.TubeShard19.tile_158_ok (RieszContinuousS.TubeShard19.tile_159_ok)))))))
private def shardTiles20 : List TubeTileData := [RieszContinuousS.TubeShard20.tile_160, RieszContinuousS.TubeShard20.tile_161, RieszContinuousS.TubeShard20.tile_162, RieszContinuousS.TubeShard20.tile_163, RieszContinuousS.TubeShard20.tile_164, RieszContinuousS.TubeShard20.tile_165, RieszContinuousS.TubeShard20.tile_166, RieszContinuousS.TubeShard20.tile_167]
private lemma shardTiles20_ok : List.Forall (fun t => checkTubeTile t = true) shardTiles20 := And.intro RieszContinuousS.TubeShard20.tile_160_ok (And.intro RieszContinuousS.TubeShard20.tile_161_ok (And.intro RieszContinuousS.TubeShard20.tile_162_ok (And.intro RieszContinuousS.TubeShard20.tile_163_ok (And.intro RieszContinuousS.TubeShard20.tile_164_ok (And.intro RieszContinuousS.TubeShard20.tile_165_ok (And.intro RieszContinuousS.TubeShard20.tile_166_ok (RieszContinuousS.TubeShard20.tile_167_ok)))))))
private def shardTiles21 : List TubeTileData := [RieszContinuousS.TubeShard21.tile_168, RieszContinuousS.TubeShard21.tile_169, RieszContinuousS.TubeShard21.tile_170, RieszContinuousS.TubeShard21.tile_171, RieszContinuousS.TubeShard21.tile_172, RieszContinuousS.TubeShard21.tile_173, RieszContinuousS.TubeShard21.tile_174, RieszContinuousS.TubeShard21.tile_175]
private lemma shardTiles21_ok : List.Forall (fun t => checkTubeTile t = true) shardTiles21 := And.intro RieszContinuousS.TubeShard21.tile_168_ok (And.intro RieszContinuousS.TubeShard21.tile_169_ok (And.intro RieszContinuousS.TubeShard21.tile_170_ok (And.intro RieszContinuousS.TubeShard21.tile_171_ok (And.intro RieszContinuousS.TubeShard21.tile_172_ok (And.intro RieszContinuousS.TubeShard21.tile_173_ok (And.intro RieszContinuousS.TubeShard21.tile_174_ok (RieszContinuousS.TubeShard21.tile_175_ok)))))))
private def shardTiles22 : List TubeTileData := [RieszContinuousS.TubeShard22.tile_176, RieszContinuousS.TubeShard22.tile_177, RieszContinuousS.TubeShard22.tile_178, RieszContinuousS.TubeShard22.tile_179, RieszContinuousS.TubeShard22.tile_180, RieszContinuousS.TubeShard22.tile_181, RieszContinuousS.TubeShard22.tile_182, RieszContinuousS.TubeShard22.tile_183]
private lemma shardTiles22_ok : List.Forall (fun t => checkTubeTile t = true) shardTiles22 := And.intro RieszContinuousS.TubeShard22.tile_176_ok (And.intro RieszContinuousS.TubeShard22.tile_177_ok (And.intro RieszContinuousS.TubeShard22.tile_178_ok (And.intro RieszContinuousS.TubeShard22.tile_179_ok (And.intro RieszContinuousS.TubeShard22.tile_180_ok (And.intro RieszContinuousS.TubeShard22.tile_181_ok (And.intro RieszContinuousS.TubeShard22.tile_182_ok (RieszContinuousS.TubeShard22.tile_183_ok)))))))
private def shardTiles23 : List TubeTileData := [RieszContinuousS.TubeShard23.tile_184, RieszContinuousS.TubeShard23.tile_185, RieszContinuousS.TubeShard23.tile_186, RieszContinuousS.TubeShard23.tile_187, RieszContinuousS.TubeShard23.tile_188, RieszContinuousS.TubeShard23.tile_189, RieszContinuousS.TubeShard23.tile_190, RieszContinuousS.TubeShard23.tile_191]
private lemma shardTiles23_ok : List.Forall (fun t => checkTubeTile t = true) shardTiles23 := And.intro RieszContinuousS.TubeShard23.tile_184_ok (And.intro RieszContinuousS.TubeShard23.tile_185_ok (And.intro RieszContinuousS.TubeShard23.tile_186_ok (And.intro RieszContinuousS.TubeShard23.tile_187_ok (And.intro RieszContinuousS.TubeShard23.tile_188_ok (And.intro RieszContinuousS.TubeShard23.tile_189_ok (And.intro RieszContinuousS.TubeShard23.tile_190_ok (RieszContinuousS.TubeShard23.tile_191_ok)))))))
private def shardTiles24 : List TubeTileData := [RieszContinuousS.TubeShard24.tile_192, RieszContinuousS.TubeShard24.tile_193, RieszContinuousS.TubeShard24.tile_194, RieszContinuousS.TubeShard24.tile_195, RieszContinuousS.TubeShard24.tile_196, RieszContinuousS.TubeShard24.tile_197, RieszContinuousS.TubeShard24.tile_198, RieszContinuousS.TubeShard24.tile_199]
private lemma shardTiles24_ok : List.Forall (fun t => checkTubeTile t = true) shardTiles24 := And.intro RieszContinuousS.TubeShard24.tile_192_ok (And.intro RieszContinuousS.TubeShard24.tile_193_ok (And.intro RieszContinuousS.TubeShard24.tile_194_ok (And.intro RieszContinuousS.TubeShard24.tile_195_ok (And.intro RieszContinuousS.TubeShard24.tile_196_ok (And.intro RieszContinuousS.TubeShard24.tile_197_ok (And.intro RieszContinuousS.TubeShard24.tile_198_ok (RieszContinuousS.TubeShard24.tile_199_ok)))))))
private def shardTiles25 : List TubeTileData := [RieszContinuousS.TubeShard25.tile_200, RieszContinuousS.TubeShard25.tile_201, RieszContinuousS.TubeShard25.tile_202, RieszContinuousS.TubeShard25.tile_203, RieszContinuousS.TubeShard25.tile_204, RieszContinuousS.TubeShard25.tile_205, RieszContinuousS.TubeShard25.tile_206, RieszContinuousS.TubeShard25.tile_207]
private lemma shardTiles25_ok : List.Forall (fun t => checkTubeTile t = true) shardTiles25 := And.intro RieszContinuousS.TubeShard25.tile_200_ok (And.intro RieszContinuousS.TubeShard25.tile_201_ok (And.intro RieszContinuousS.TubeShard25.tile_202_ok (And.intro RieszContinuousS.TubeShard25.tile_203_ok (And.intro RieszContinuousS.TubeShard25.tile_204_ok (And.intro RieszContinuousS.TubeShard25.tile_205_ok (And.intro RieszContinuousS.TubeShard25.tile_206_ok (RieszContinuousS.TubeShard25.tile_207_ok)))))))
private def shardTiles26 : List TubeTileData := [RieszContinuousS.TubeShard26.tile_208, RieszContinuousS.TubeShard26.tile_209, RieszContinuousS.TubeShard26.tile_210, RieszContinuousS.TubeShard26.tile_211, RieszContinuousS.TubeShard26.tile_212, RieszContinuousS.TubeShard26.tile_213, RieszContinuousS.TubeShard26.tile_214, RieszContinuousS.TubeShard26.tile_215]
private lemma shardTiles26_ok : List.Forall (fun t => checkTubeTile t = true) shardTiles26 := And.intro RieszContinuousS.TubeShard26.tile_208_ok (And.intro RieszContinuousS.TubeShard26.tile_209_ok (And.intro RieszContinuousS.TubeShard26.tile_210_ok (And.intro RieszContinuousS.TubeShard26.tile_211_ok (And.intro RieszContinuousS.TubeShard26.tile_212_ok (And.intro RieszContinuousS.TubeShard26.tile_213_ok (And.intro RieszContinuousS.TubeShard26.tile_214_ok (RieszContinuousS.TubeShard26.tile_215_ok)))))))
private def shardTiles27 : List TubeTileData := [RieszContinuousS.TubeShard27.tile_216, RieszContinuousS.TubeShard27.tile_217, RieszContinuousS.TubeShard27.tile_218, RieszContinuousS.TubeShard27.tile_219, RieszContinuousS.TubeShard27.tile_220, RieszContinuousS.TubeShard27.tile_221, RieszContinuousS.TubeShard27.tile_222, RieszContinuousS.TubeShard27.tile_223]
private lemma shardTiles27_ok : List.Forall (fun t => checkTubeTile t = true) shardTiles27 := And.intro RieszContinuousS.TubeShard27.tile_216_ok (And.intro RieszContinuousS.TubeShard27.tile_217_ok (And.intro RieszContinuousS.TubeShard27.tile_218_ok (And.intro RieszContinuousS.TubeShard27.tile_219_ok (And.intro RieszContinuousS.TubeShard27.tile_220_ok (And.intro RieszContinuousS.TubeShard27.tile_221_ok (And.intro RieszContinuousS.TubeShard27.tile_222_ok (RieszContinuousS.TubeShard27.tile_223_ok)))))))
private def shardTiles28 : List TubeTileData := [RieszContinuousS.TubeShard28.tile_224, RieszContinuousS.TubeShard28.tile_225, RieszContinuousS.TubeShard28.tile_226, RieszContinuousS.TubeShard28.tile_227, RieszContinuousS.TubeShard28.tile_228, RieszContinuousS.TubeShard28.tile_229, RieszContinuousS.TubeShard28.tile_230, RieszContinuousS.TubeShard28.tile_231]
private lemma shardTiles28_ok : List.Forall (fun t => checkTubeTile t = true) shardTiles28 := And.intro RieszContinuousS.TubeShard28.tile_224_ok (And.intro RieszContinuousS.TubeShard28.tile_225_ok (And.intro RieszContinuousS.TubeShard28.tile_226_ok (And.intro RieszContinuousS.TubeShard28.tile_227_ok (And.intro RieszContinuousS.TubeShard28.tile_228_ok (And.intro RieszContinuousS.TubeShard28.tile_229_ok (And.intro RieszContinuousS.TubeShard28.tile_230_ok (RieszContinuousS.TubeShard28.tile_231_ok)))))))
private def shardTiles29 : List TubeTileData := [RieszContinuousS.TubeShard29.tile_232, RieszContinuousS.TubeShard29.tile_233, RieszContinuousS.TubeShard29.tile_234, RieszContinuousS.TubeShard29.tile_235, RieszContinuousS.TubeShard29.tile_236, RieszContinuousS.TubeShard29.tile_237, RieszContinuousS.TubeShard29.tile_238, RieszContinuousS.TubeShard29.tile_239]
private lemma shardTiles29_ok : List.Forall (fun t => checkTubeTile t = true) shardTiles29 := And.intro RieszContinuousS.TubeShard29.tile_232_ok (And.intro RieszContinuousS.TubeShard29.tile_233_ok (And.intro RieszContinuousS.TubeShard29.tile_234_ok (And.intro RieszContinuousS.TubeShard29.tile_235_ok (And.intro RieszContinuousS.TubeShard29.tile_236_ok (And.intro RieszContinuousS.TubeShard29.tile_237_ok (And.intro RieszContinuousS.TubeShard29.tile_238_ok (RieszContinuousS.TubeShard29.tile_239_ok)))))))
private def shardTiles30 : List TubeTileData := [RieszContinuousS.TubeShard30.tile_240, RieszContinuousS.TubeShard30.tile_241, RieszContinuousS.TubeShard30.tile_242, RieszContinuousS.TubeShard30.tile_243, RieszContinuousS.TubeShard30.tile_244, RieszContinuousS.TubeShard30.tile_245, RieszContinuousS.TubeShard30.tile_246, RieszContinuousS.TubeShard30.tile_247]
private lemma shardTiles30_ok : List.Forall (fun t => checkTubeTile t = true) shardTiles30 := And.intro RieszContinuousS.TubeShard30.tile_240_ok (And.intro RieszContinuousS.TubeShard30.tile_241_ok (And.intro RieszContinuousS.TubeShard30.tile_242_ok (And.intro RieszContinuousS.TubeShard30.tile_243_ok (And.intro RieszContinuousS.TubeShard30.tile_244_ok (And.intro RieszContinuousS.TubeShard30.tile_245_ok (And.intro RieszContinuousS.TubeShard30.tile_246_ok (RieszContinuousS.TubeShard30.tile_247_ok)))))))
private def shardTiles31 : List TubeTileData := [RieszContinuousS.TubeShard31.tile_248, RieszContinuousS.TubeShard31.tile_249, RieszContinuousS.TubeShard31.tile_250, RieszContinuousS.TubeShard31.tile_251, RieszContinuousS.TubeShard31.tile_252, RieszContinuousS.TubeShard31.tile_253, RieszContinuousS.TubeShard31.tile_254, RieszContinuousS.TubeShard31.tile_255]
private lemma shardTiles31_ok : List.Forall (fun t => checkTubeTile t = true) shardTiles31 := And.intro RieszContinuousS.TubeShard31.tile_248_ok (And.intro RieszContinuousS.TubeShard31.tile_249_ok (And.intro RieszContinuousS.TubeShard31.tile_250_ok (And.intro RieszContinuousS.TubeShard31.tile_251_ok (And.intro RieszContinuousS.TubeShard31.tile_252_ok (And.intro RieszContinuousS.TubeShard31.tile_253_ok (And.intro RieszContinuousS.TubeShard31.tile_254_ok (RieszContinuousS.TubeShard31.tile_255_ok)))))))
private def groupTiles0 : List TubeTileData := shardTiles0 ++ shardTiles1 ++ shardTiles2 ++ shardTiles3 ++ shardTiles4 ++ shardTiles5 ++ shardTiles6 ++ shardTiles7
private lemma groupTiles0_ok : List.Forall (fun t => checkTubeTile t = true) groupTiles0 := List.forall_append.mpr ⟨List.forall_append.mpr ⟨List.forall_append.mpr ⟨List.forall_append.mpr ⟨List.forall_append.mpr ⟨List.forall_append.mpr ⟨List.forall_append.mpr ⟨shardTiles0_ok, shardTiles1_ok⟩, shardTiles2_ok⟩, shardTiles3_ok⟩, shardTiles4_ok⟩, shardTiles5_ok⟩, shardTiles6_ok⟩, shardTiles7_ok⟩
private def groupTiles1 : List TubeTileData := shardTiles8 ++ shardTiles9 ++ shardTiles10 ++ shardTiles11 ++ shardTiles12 ++ shardTiles13 ++ shardTiles14 ++ shardTiles15
private lemma groupTiles1_ok : List.Forall (fun t => checkTubeTile t = true) groupTiles1 := List.forall_append.mpr ⟨List.forall_append.mpr ⟨List.forall_append.mpr ⟨List.forall_append.mpr ⟨List.forall_append.mpr ⟨List.forall_append.mpr ⟨List.forall_append.mpr ⟨shardTiles8_ok, shardTiles9_ok⟩, shardTiles10_ok⟩, shardTiles11_ok⟩, shardTiles12_ok⟩, shardTiles13_ok⟩, shardTiles14_ok⟩, shardTiles15_ok⟩
private def groupTiles2 : List TubeTileData := shardTiles16 ++ shardTiles17 ++ shardTiles18 ++ shardTiles19 ++ shardTiles20 ++ shardTiles21 ++ shardTiles22 ++ shardTiles23
private lemma groupTiles2_ok : List.Forall (fun t => checkTubeTile t = true) groupTiles2 := List.forall_append.mpr ⟨List.forall_append.mpr ⟨List.forall_append.mpr ⟨List.forall_append.mpr ⟨List.forall_append.mpr ⟨List.forall_append.mpr ⟨List.forall_append.mpr ⟨shardTiles16_ok, shardTiles17_ok⟩, shardTiles18_ok⟩, shardTiles19_ok⟩, shardTiles20_ok⟩, shardTiles21_ok⟩, shardTiles22_ok⟩, shardTiles23_ok⟩
private def groupTiles3 : List TubeTileData := shardTiles24 ++ shardTiles25 ++ shardTiles26 ++ shardTiles27 ++ shardTiles28 ++ shardTiles29 ++ shardTiles30 ++ shardTiles31
private lemma groupTiles3_ok : List.Forall (fun t => checkTubeTile t = true) groupTiles3 := List.forall_append.mpr ⟨List.forall_append.mpr ⟨List.forall_append.mpr ⟨List.forall_append.mpr ⟨List.forall_append.mpr ⟨List.forall_append.mpr ⟨List.forall_append.mpr ⟨shardTiles24_ok, shardTiles25_ok⟩, shardTiles26_ok⟩, shardTiles27_ok⟩, shardTiles28_ok⟩, shardTiles29_ok⟩, shardTiles30_ok⟩, shardTiles31_ok⟩
def allTiles256 : List TubeTileData := groupTiles0 ++ groupTiles1 ++ groupTiles2 ++ groupTiles3
private lemma all256_tile_ok : ∀ t ∈ allTiles256, checkTubeTile t = true :=
  List.forall_iff_forall_mem.mp <|
    List.forall_append.mpr ⟨List.forall_append.mpr ⟨List.forall_append.mpr ⟨groupTiles0_ok, groupTiles1_ok⟩, groupTiles2_ok⟩, groupTiles3_ok⟩

/- Pure-kernel check that every one of the 256 tiles encloses `fpCP_iv tile.qIv` with uniform
   interior margin at least `2⁻¹⁶` (`2³⁴` in `2⁻⁵⁰` units) in all 7 coordinates. -/
#kernel_rfl all256_margin_ok : allTiles256.all (checkTileMargin 0x400000000) = true

private lemma tile_extract_qmem_nc (tile : TubeTileData) (hok : checkTubeTile tile = true) :
    checkNonCollidingIv tile.box = true ∧
    0 < tile.qIv.1 ∧ tile.qIv.2 < FScale ∧
    ∀ k : ℝ, tile.kIv.contains k → tile.qIv.contains (qStar k) := by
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
                · refine ⟨hnc, hord.2.2.1, hord.2.2.2.2, fun k hk => ?_⟩
                  have hklo_pos : 0 < fToReal kLo := fToReal_pos_of_pos hord.1
                  have hqlo_pos : 0 < fToReal qLo := fToReal_pos_of_pos hord.2.2.1
                  have hqhi_lt1 : fToReal qHi < 1 := by
                    have : fToReal qHi < fToReal FScale := by
                      unfold fToReal; exact div_lt_div_of_pos_right (by exact_mod_cast hord.2.2.2.2) fScale_pos
                    rwa [fToReal_one] at this
                  have hqle : fToReal qLo ≤ fToReal qHi := fToReal_mono hord.2.2.2.1
                  have h2c : FInt.contains (2 * FScale, 2 * FScale) (2 : ℝ) := by
                    have : fToReal (2 * FScale) = 2 := by rw [fToReal_mul_int, fToReal_one]; norm_num
                    exact ⟨by rw [this], by rw [this]⟩
                  have hhalfc : FInt.contains (FHalf, FHalf) (1 / 2 : ℝ) :=
                    ⟨by rw [fHalf_cast], by rw [fHalf_cast]⟩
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
                  exact qStar_mem_Icc_of_brackets hklo_pos hk.1 hk.2 hqlo_pos hqhi_lt1 hqle hlb hub
                · simp only [Bool.eq_false_iff.mpr hnc, Bool.not_false, ite_true] at hok; cases hok
              · simp only [Bool.eq_false_iff.mpr hsub, Bool.not_false, ite_true] at hok; cases hok
            · simp only [decide_eq_false hbr, Bool.not_false, ite_true] at hok; cases hok
  · simp only [decide_eq_false hord, Bool.not_false, ite_true] at hok; cases hok

private lemma tile_ball_unique (tile : TubeTileData) (hok : checkTubeTile tile = true)
    (hm : checkTileMargin 0x400000000 tile = true) (k : ℝ) (hk : tile.kIv.contains k) :
    ∀ v : Fin 7 → ℝ, (∀ m : Fin 7, |v m - fpCP (qStar k) m| ≤ (2 : ℝ) ^ (-16 : ℤ)) →
      NonColliding7 v ∧
      FkStereo7 k (fpCP (qStar k)) ≤ FkStereo7 k v ∧
      (FkStereo7 k v = FkStereo7 k (fpCP (qStar k)) ↔ v = fpCP (qStar k)) := by
  have ⟨hnc, hqlo, hqhi, hqmem_fn⟩ := tile_extract_qmem_nc tile hok
  have hfp_c : BoxContains (fpCP_iv tile.qIv) (fpCP (qStar k)) :=
    fpCP_iv_sound hqlo hqhi (hqmem_fn k hk)
  have hrad_eq : fToReal (0x400000000 : Int) = (2 : ℝ) ^ (-16 : ℤ) := by
    unfold fToReal; norm_num
  have huniq := (riesz_continuous_s_tube_tile_unique tile hok k hk).2
  intro v hv_ball
  have hv_box : BoxContains tile.box v := by
    intro m
    have hcm := hfp_c m
    unfold checkTileMargin at hm
    have hbm := of_decide_eq_true (all7_iff.mp hm m)
    have hlo_r : fToReal (tile.box m).1 + (2 : ℝ) ^ (-16 : ℤ) ≤ fToReal ((fpCP_iv tile.qIv) m).1 := by
      rw [← hrad_eq, ← fToReal_add]; exact fToReal_mono hbm.1
    have hhi_r : fToReal ((fpCP_iv tile.qIv) m).2 + (2 : ℝ) ^ (-16 : ℤ) ≤ fToReal (tile.box m).2 := by
      rw [← hrad_eq, ← fToReal_add]; exact fToReal_mono hbm.2
    have habs := abs_le.mp (hv_ball m)
    exact ⟨by linarith [hcm.1], by linarith [hcm.2]⟩
  exact ⟨nonColliding7_of_check hv_box hnc, huniq v hv_box⟩

private def tilesChainOk : List TubeTileData → Int → Int → Bool
  | [], _, _ => false
  | [t], lo, hi => decide (t.kIv.1 = lo ∧ t.kIv.2 = hi)
  | t :: t' :: rest, lo, hi =>
      decide (t.kIv.1 = lo ∧ t.kIv.2 = t'.kIv.1) && tilesChainOk (t' :: rest) t'.kIv.1 hi

#kernel_rfl all256_chain_ok : tilesChainOk allTiles256 0x1e190000000000 0x20000000000000 = true

private lemma mem_chain_of_tilesChainOk :
    ∀ (L : List TubeTileData) (lo hi : Int), tilesChainOk L lo hi = true →
      ∀ k : ℝ, fToReal lo ≤ k → k ≤ fToReal hi → ∃ t ∈ L, t.kIv.contains k
  | [], _, _, hok, _, _, _ => by
      cases hok
  | [t], lo, hi, hok, k, hk1, hk2 => by
      simp only [tilesChainOk, decide_eq_true_eq] at hok
      refine ⟨t, List.mem_singleton_self t, ?_, ?_⟩ <;> [rw [hok.1]; rw [hok.2]] <;> assumption
  | t :: t' :: rest, lo, hi, hok, k, hk1, hk2 => by
      simp only [tilesChainOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      by_cases hle : k ≤ fToReal t'.kIv.1
      · refine ⟨t, List.mem_cons_self, ?_, ?_⟩
        · rw [hok.1.1]; exact hk1
        · rw [hok.1.2]; exact hle
      · rcases mem_chain_of_tilesChainOk (t' :: rest) t'.kIv.1 hi hok.2 k (le_of_not_ge hle) hk2 with ⟨u, hu, hku⟩
        exact ⟨u, List.mem_cons_of_mem t hu, hku⟩

/-- **Strengthened Continuous-`s` Inner-Basin Uniform-Ball Theorem (`s ∈ [15 + 25/512, 16]`):**
    For EVERY real exponent `s ∈ [15 + 25/512, 16]` and EVERY 7D configuration `v` within
    uniform `ℓ∞` distance `2⁻¹⁶` of the canonical square pyramid `fpCP (qStar (s / 2))`:
      1. `v` is non-colliding (`NonColliding7 v`), AND
      2. `fpCP (qStar (s / 2))` is the STRICT UNIQUE MINIMIZER of `FkStereo7 (s / 2)`! -/
theorem riesz_continuous_s_15_25_512_to_16_inner_tube_ball_unique :
    ∀ s : ℝ, (15 + 25 / 512 : ℝ) ≤ s → s ≤ 16 →
      ∀ v : Fin 7 → ℝ, (∀ m : Fin 7, |v m - fpCP (qStar (s / 2)) m| ≤ (2 : ℝ) ^ (-16 : ℤ)) →
        NonColliding7 v ∧
        FkStereo7 (s / 2) (fpCP (qStar (s / 2))) ≤ FkStereo7 (s / 2) v ∧
        (FkStereo7 (s / 2) v = FkStereo7 (s / 2) (fpCP (qStar (s / 2))) ↔
          v = fpCP (qStar (s / 2))) := by
  intro s hs1 hs2
  have hk1 : fToReal 0x1e190000000000 ≤ s / 2 := by norm_num [fToReal, FScale]; linarith
  have hk2 : s / 2 ≤ fToReal 0x20000000000000 := by norm_num [fToReal, FScale]; linarith
  rcases mem_chain_of_tilesChainOk allTiles256 _ _ all256_chain_ok (s / 2) hk1 hk2 with ⟨t, ht, hkt⟩
  exact tile_ball_unique t (all256_tile_ok t ht) (List.all_eq_true.mp all256_margin_ok t ht) (s / 2) hkt

/-- **Original Boxwise Continuous-`s` Inner-Basin Tube Theorem (`s ∈ [15 + 25/512, 16]`):** -/
theorem riesz_continuous_s_15_25_512_to_16_inner_tube_unique :
    ∀ s : ℝ, (15 + 25 / 512 : ℝ) ≤ s → s ≤ 16 →
      ∃ B : Box7, BoxContains B (fpCP (qStar (s / 2))) ∧
        ∀ v : Fin 7 → ℝ, BoxContains B v →
          FkStereo7 (s / 2) (fpCP (qStar (s / 2))) ≤ FkStereo7 (s / 2) v ∧
          (FkStereo7 (s / 2) v = FkStereo7 (s / 2) (fpCP (qStar (s / 2))) ↔
            v = fpCP (qStar (s / 2))) := by
  intro s hs1 hs2
  have hk1 : fToReal 0x1e190000000000 ≤ s / 2 := by norm_num [fToReal, FScale]; linarith
  have hk2 : s / 2 ≤ fToReal 0x20000000000000 := by norm_num [fToReal, FScale]; linarith
  rcases mem_chain_of_tilesChainOk allTiles256 _ _ all256_chain_ok (s / 2) hk1 hk2 with ⟨t, ht, hkt⟩
  exact ⟨t.box, riesz_continuous_s_tube_tile_unique t (all256_tile_ok t ht) (s / 2) hkt⟩

/-! ### Semantic Sphere-Lift Bridges: `NonColliding7 → Pairwise Distinct` and `fpCP ↔ squarePyramid` -/

private lemma ne_of_distSq3_pos {p q : Vec3} (h : 0 < distSq3 p q) : p ≠ q := by
  intro heq; subst heq; unfold distSq3 at h; linarith

/-- Every non-colliding 7D stereographic coordinate vector lifts to five pairwise distinct points on `S²`. -/
theorem nonColliding7_lift7ToSphere_onSphere_and_pairwise_ne (v : Fin 7 → ℝ) (hnc : NonColliding7 v) :
    (∀ i : Fin 5, OnSphere (lift7ToSphere v i)) ∧
    Pairwise (fun i j : Fin 5 => lift7ToSphere v i ≠ lift7ToSphere v j) := by
  constructor
  · intro i
    fin_cases i
    · exact stereoToSphere_onSphere _ _
    · exact stereoToSphere_onSphere _ _
    · exact stereoToSphere_onSphere _ _
    · exact stereoToSphere_onSphere _ _
    · unfold lift7ToSphere OnSphere normSq3 dot3 northPole; norm_num
  · rcases hnc with ⟨h01, h02, h03, h12, h13, h23⟩
    have hns : ∀ x y : ℝ, northPole ≠ stereoToSphere x y := fun x y =>
      ne_of_distSq3_pos (by rw [stereo_dist_north]; exact div_pos (by norm_num) (stereo_q_pos x y))
    have hsp : ∀ x1 y1 x2 y2 : ℝ, 0 < d2Pt x1 y1 x2 y2 →
        stereoToSphere x1 y1 ≠ stereoToSphere x2 y2 := fun x1 y1 x2 y2 hd =>
      ne_of_distSq3_pos (by
        rw [stereo_dist_pair]
        exact div_pos (mul_pos (by norm_num) hd) (mul_pos (stereo_q_pos x1 y1) (stereo_q_pos x2 y2)))
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, Fin.mk.injEq] at hij <;> try contradiction
    · exact hsp _ _ _ _ h01
    · exact hsp _ _ _ _ h02
    · exact hsp _ _ _ _ h03
    · exact (hns _ _).symm
    · exact (hsp _ _ _ _ h01).symm
    · exact hsp _ _ _ _ h12
    · exact hsp _ _ _ _ h13
    · exact (hns _ _).symm
    · exact (hsp _ _ _ _ h02).symm
    · exact (hsp _ _ _ _ h12).symm
    · exact hsp _ _ _ _ h23
    · exact (hns _ _).symm
    · exact (hsp _ _ _ _ h03).symm
    · exact (hsp _ _ _ _ h13).symm
    · exact (hsp _ _ _ _ h23).symm
    · exact (hns _ _).symm
    · exact hns _ _
    · exact hns _ _
    · exact hns _ _
    · exact hns _ _

private def fpCPPermFn : Fin 5 → Fin 5
  | ⟨0, _⟩ => ⟨3, by omega⟩
  | ⟨1, _⟩ => ⟨4, by omega⟩
  | ⟨2, _⟩ => ⟨2, by omega⟩
  | ⟨3, _⟩ => ⟨0, by omega⟩
  | ⟨4, _⟩ => ⟨1, by omega⟩

private def fpCPPerm : Equiv.Perm (Fin 5) :=
  ⟨fpCPPermFn, fpCPPermFn,
   fun i => by fin_cases i <;> rfl,
   fun i => by fin_cases i <;> rfl⟩

/-- The lifted 5-point configuration of `fpCP q` is congruent modulo `O(3) × S_5` to `squarePyramid q`. -/
theorem fpCP_lifted_congruent_squarePyramid {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ (R : Vec3 → Vec3) (σ : Equiv.Perm (Fin 5)),
      RieszContinuousS.HalfLine40Geom.IsOrtho3 R ∧
      ∀ i : Fin 5, R (lift7ToSphere (fpCP q) (σ i)) =
        RieszContinuousS.HalfLine40Geom.squarePyramid q i := by
  set a := Real.sqrt (1 - q ^ 2)
  set b := Real.sqrt (1 + q ^ 2)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by nlinarith)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by nlinarith)
  have ha_ne : a ≠ 0 := ne_of_gt ha_pos
  have hb_ne : b ≠ 0 := ne_of_gt hb_pos
  have h1pq_ne : 1 + q ≠ 0 := by linarith
  have ha2 : a ^ 2 = 1 - q ^ 2 := Real.sq_sqrt (by nlinarith)
  have hb2 : b ^ 2 = 1 + q ^ 2 := Real.sq_sqrt (by nlinarith)
  have ha4 : a ^ 4 = (1 - q ^ 2) ^ 2 := by calc a ^ 4 = (a ^ 2) ^ 2 := by ring
    _ = (1 - q ^ 2) ^ 2 := by rw [ha2]
  have h1mq2 : 1 - q ^ 2 ≠ 0 := by nlinarith
  let R : Vec3 → Vec3 := fun p =>
    ((-q ^ 2 / b) * p.1 + (q / b) * p.2.1 + a * p.2.2,
     (1 / b) * p.1 + (q / b) * p.2.1,
     (-q * a / b) * p.1 + (a / b) * p.2.1 + (-q) * p.2.2)
  refine ⟨R, fpCPPerm, ?_, ?_⟩
  · intro u v
    unfold dot3; dsimp only [R]
    field_simp [hb_ne]
    ring_nf; simp only [ha2, hb2]; ring
  · intro i
    fin_cases i
    · -- i = 0: lift[3] -> (0, 0, 1)
      show R (stereoToSphere (-q * a / (b * (1 + q))) (a / (b * (1 + q)))) = (0, 0, 1)
      have hq3 : 1 + (-q * a / (b * (1 + q))) ^ 2 + (a / (b * (1 + q))) ^ 2 = 2 / (1 + q) := by
        field_simp [hb_ne, h1pq_ne]; ring_nf; simp only [ha2, hb2]; ring
      unfold stereoToSphere; dsimp only [R]
      rw [hq3]
      ext <;> (field_simp [ha_ne, hb_ne, h1pq_ne]; try ring_nf; try simp only [ha2, hb2]; ring)
    · -- i = 1: lift[4] = northPole -> (a, 0, -q)
      show R northPole = (a, 0, -q)
      unfold northPole; dsimp only [R]; ext <;> ring
    · -- i = 2: lift[2] -> (-a, 0, -q)
      show R (stereoToSphere (q ^ 2 / (a * b)) (-q / (a * b))) = (-a, 0, -q)
      have hq2 : 1 + (q ^ 2 / (a * b)) ^ 2 + (-q / (a * b)) ^ 2 = 1 / (1 - q ^ 2) := by
        field_simp [ha_ne, hb_ne, h1mq2]; ring_nf; simp only [ha2, hb2]; ring
      unfold stereoToSphere; dsimp only [R]
      rw [hq2]
      ext <;> (field_simp [ha_ne, hb_ne, h1mq2]; try ring_nf; try simp only [ha2, hb2]; ring)
    · -- i = 3: lift[0] -> (0, a, -q)
      show R (stereoToSphere (b / a) 0) = (0, a, -q)
      have hq0' : 1 + (b / a) ^ 2 + (0 : ℝ) ^ 2 = 2 / (1 - q ^ 2) := by
        field_simp [ha_ne, h1mq2]; ring_nf; simp only [ha2, hb2]; ring
      unfold stereoToSphere; dsimp only [R]
      rw [hq0']
      ext <;> (field_simp [ha_ne, hb_ne, h1mq2]; try ring_nf; try simp only [ha2, hb2]; ring)
    · -- i = 4: lift[1] -> (0, -a, -q)
      show R (stereoToSphere (-a / b) (-2 * q / (a * b))) = (0, -a, -q)
      have hq1' : 1 + (-a / b) ^ 2 + (-2 * q / (a * b)) ^ 2 = 2 / (1 - q ^ 2) := by
        field_simp [ha_ne, hb_ne, h1mq2]; ring_nf; simp only [ha2, hb2, ha4]; ring
      unfold stereoToSphere; dsimp only [R]
      rw [hq1']
      ext <;> (field_simp [ha_ne, hb_ne, h1mq2]; try ring_nf; try simp only [ha2, hb2]; ring)

end RieszContinuousS.TubeCert15To16
