module

public import DiskCovering.N27.Root.CircuitDerivatives.Part02

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace DiskCovering.N27.Root.Circuit
open CircuitRanges.Circuit (bnd5146 bnd5172 bnd5198 bnd5224 bnd5247 bnd5268 bnd5285 bnd5302 bnd5326 bnd5350 bnd5374 bnd5398 bnd5419 bnd5438 bnd5453 bnd5468 bnd5492 bnd5516 bnd5540 bnd5564 bnd5585 bnd5604 bnd5619 bnd5634 bnd5658 bnd5682 bnd5706 bnd5730 bnd5751 bnd5770 bnd5785 bnd5800 bnd5824 bnd5848 bnd5872 bnd5896 bnd5917 bnd5936 bnd5951 bnd5966 bnd5992 bnd6018 bnd6044 bnd6070 bnd6093 bnd6114 bnd6131 bnd6148 bnd6174 bnd6200 bnd6226 bnd6252 bnd6275 bnd6296 bnd6313 bnd6330 bnd6356 bnd6382 bnd6408 bnd6434 bnd6457 bnd6478 bnd6495 bnd6512 mid4971 mid4994 mid5016 mid5037 mid5057 mid5078 mid5098 mid5117)
open CircuitBounds.Circuit (b5146 b5172 b5198 b5224 b5247 b5268 b5285 b5302 b5326 b5350 b5374 b5398 b5419 b5438 b5453 b5468 b5492 b5516 b5540 b5564 b5585 b5604 b5619 b5634 b5658 b5682 b5706 b5730 b5751 b5770 b5785 b5800 b5824 b5848 b5872 b5896 b5917 b5936 b5951 b5966 b5992 b6018 b6044 b6070 b6093 b6114 b6131 b6148 b6174 b6200 b6226 b6252 b6275 b6296 b6313 b6330 b6356 b6382 b6408 b6434 b6457 b6478 b6495 b6512)
open scoped Exact.Interval.ArithmeticDAG

theorem D00_bound (z : Vector) (hz : InBox z) : |D00 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5146 z hz) (by norm_num [b5146]) (by norm_num [b5146])

theorem D01_bound (z : Vector) (hz : InBox z) : |D01 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5172 z hz) (by norm_num [b5172]) (by norm_num [b5172])

theorem D02_bound (z : Vector) (hz : InBox z) : |D02 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5198 z hz) (by norm_num [b5198]) (by norm_num [b5198])

theorem D03_bound (z : Vector) (hz : InBox z) : |D03 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5224 z hz) (by norm_num [b5224]) (by norm_num [b5224])

theorem D04_bound (z : Vector) (hz : InBox z) : |D04 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5247 z hz) (by norm_num [b5247]) (by norm_num [b5247])

theorem D05_bound (z : Vector) (hz : InBox z) : |D05 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5268 z hz) (by norm_num [b5268]) (by norm_num [b5268])

theorem D06_bound (z : Vector) (hz : InBox z) : |D06 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5285 z hz) (by norm_num [b5285]) (by norm_num [b5285])

theorem D07_bound (z : Vector) (hz : InBox z) : |D07 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5302 z hz) (by norm_num [b5302]) (by norm_num [b5302])

theorem D10_bound (z : Vector) (hz : InBox z) : |D10 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5326 z hz) (by norm_num [b5326]) (by norm_num [b5326])

theorem D11_bound (z : Vector) (hz : InBox z) : |D11 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5350 z hz) (by norm_num [b5350]) (by norm_num [b5350])

theorem D12_bound (z : Vector) (hz : InBox z) : |D12 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5374 z hz) (by norm_num [b5374]) (by norm_num [b5374])

theorem D13_bound (z : Vector) (hz : InBox z) : |D13 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5398 z hz) (by norm_num [b5398]) (by norm_num [b5398])

theorem D14_bound (z : Vector) (hz : InBox z) : |D14 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5419 z hz) (by norm_num [b5419]) (by norm_num [b5419])

theorem D15_bound (z : Vector) (hz : InBox z) : |D15 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5438 z hz) (by norm_num [b5438]) (by norm_num [b5438])

theorem D16_bound (z : Vector) (hz : InBox z) : |D16 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5453 z hz) (by norm_num [b5453]) (by norm_num [b5453])

theorem D17_bound (z : Vector) (hz : InBox z) : |D17 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5468 z hz) (by norm_num [b5468]) (by norm_num [b5468])

theorem D20_bound (z : Vector) (hz : InBox z) : |D20 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5492 z hz) (by norm_num [b5492]) (by norm_num [b5492])

theorem D21_bound (z : Vector) (hz : InBox z) : |D21 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5516 z hz) (by norm_num [b5516]) (by norm_num [b5516])

theorem D22_bound (z : Vector) (hz : InBox z) : |D22 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5540 z hz) (by norm_num [b5540]) (by norm_num [b5540])

theorem D23_bound (z : Vector) (hz : InBox z) : |D23 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5564 z hz) (by norm_num [b5564]) (by norm_num [b5564])

theorem D24_bound (z : Vector) (hz : InBox z) : |D24 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5585 z hz) (by norm_num [b5585]) (by norm_num [b5585])

theorem D25_bound (z : Vector) (hz : InBox z) : |D25 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5604 z hz) (by norm_num [b5604]) (by norm_num [b5604])

theorem D26_bound (z : Vector) (hz : InBox z) : |D26 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5619 z hz) (by norm_num [b5619]) (by norm_num [b5619])

theorem D27_bound (z : Vector) (hz : InBox z) : |D27 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5634 z hz) (by norm_num [b5634]) (by norm_num [b5634])

theorem D30_bound (z : Vector) (hz : InBox z) : |D30 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5658 z hz) (by norm_num [b5658]) (by norm_num [b5658])

theorem D31_bound (z : Vector) (hz : InBox z) : |D31 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5682 z hz) (by norm_num [b5682]) (by norm_num [b5682])

theorem D32_bound (z : Vector) (hz : InBox z) : |D32 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5706 z hz) (by norm_num [b5706]) (by norm_num [b5706])

theorem D33_bound (z : Vector) (hz : InBox z) : |D33 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5730 z hz) (by norm_num [b5730]) (by norm_num [b5730])

theorem D34_bound (z : Vector) (hz : InBox z) : |D34 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5751 z hz) (by norm_num [b5751]) (by norm_num [b5751])

theorem D35_bound (z : Vector) (hz : InBox z) : |D35 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5770 z hz) (by norm_num [b5770]) (by norm_num [b5770])

theorem D36_bound (z : Vector) (hz : InBox z) : |D36 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5785 z hz) (by norm_num [b5785]) (by norm_num [b5785])

theorem D37_bound (z : Vector) (hz : InBox z) : |D37 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5800 z hz) (by norm_num [b5800]) (by norm_num [b5800])

theorem D40_bound (z : Vector) (hz : InBox z) : |D40 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5824 z hz) (by norm_num [b5824]) (by norm_num [b5824])

theorem D41_bound (z : Vector) (hz : InBox z) : |D41 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5848 z hz) (by norm_num [b5848]) (by norm_num [b5848])

theorem D42_bound (z : Vector) (hz : InBox z) : |D42 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5872 z hz) (by norm_num [b5872]) (by norm_num [b5872])

theorem D43_bound (z : Vector) (hz : InBox z) : |D43 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5896 z hz) (by norm_num [b5896]) (by norm_num [b5896])

theorem D44_bound (z : Vector) (hz : InBox z) : |D44 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5917 z hz) (by norm_num [b5917]) (by norm_num [b5917])

theorem D45_bound (z : Vector) (hz : InBox z) : |D45 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5936 z hz) (by norm_num [b5936]) (by norm_num [b5936])

theorem D46_bound (z : Vector) (hz : InBox z) : |D46 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5951 z hz) (by norm_num [b5951]) (by norm_num [b5951])

theorem D47_bound (z : Vector) (hz : InBox z) : |D47 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5966 z hz) (by norm_num [b5966]) (by norm_num [b5966])

theorem D50_bound (z : Vector) (hz : InBox z) : |D50 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd5992 z hz) (by norm_num [b5992]) (by norm_num [b5992])

theorem D51_bound (z : Vector) (hz : InBox z) : |D51 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd6018 z hz) (by norm_num [b6018]) (by norm_num [b6018])

theorem D52_bound (z : Vector) (hz : InBox z) : |D52 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd6044 z hz) (by norm_num [b6044]) (by norm_num [b6044])

theorem D53_bound (z : Vector) (hz : InBox z) : |D53 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd6070 z hz) (by norm_num [b6070]) (by norm_num [b6070])

theorem D54_bound (z : Vector) (hz : InBox z) : |D54 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd6093 z hz) (by norm_num [b6093]) (by norm_num [b6093])

theorem D55_bound (z : Vector) (hz : InBox z) : |D55 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd6114 z hz) (by norm_num [b6114]) (by norm_num [b6114])

theorem D56_bound (z : Vector) (hz : InBox z) : |D56 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd6131 z hz) (by norm_num [b6131]) (by norm_num [b6131])

theorem D57_bound (z : Vector) (hz : InBox z) : |D57 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd6148 z hz) (by norm_num [b6148]) (by norm_num [b6148])

theorem D60_bound (z : Vector) (hz : InBox z) : |D60 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd6174 z hz) (by norm_num [b6174]) (by norm_num [b6174])

theorem D61_bound (z : Vector) (hz : InBox z) : |D61 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd6200 z hz) (by norm_num [b6200]) (by norm_num [b6200])

theorem D62_bound (z : Vector) (hz : InBox z) : |D62 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd6226 z hz) (by norm_num [b6226]) (by norm_num [b6226])

theorem D63_bound (z : Vector) (hz : InBox z) : |D63 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd6252 z hz) (by norm_num [b6252]) (by norm_num [b6252])

theorem D64_bound (z : Vector) (hz : InBox z) : |D64 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd6275 z hz) (by norm_num [b6275]) (by norm_num [b6275])

theorem D65_bound (z : Vector) (hz : InBox z) : |D65 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd6296 z hz) (by norm_num [b6296]) (by norm_num [b6296])

theorem D66_bound (z : Vector) (hz : InBox z) : |D66 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd6313 z hz) (by norm_num [b6313]) (by norm_num [b6313])

theorem D67_bound (z : Vector) (hz : InBox z) : |D67 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd6330 z hz) (by norm_num [b6330]) (by norm_num [b6330])

theorem D70_bound (z : Vector) (hz : InBox z) : |D70 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd6356 z hz) (by norm_num [b6356]) (by norm_num [b6356])

theorem D71_bound (z : Vector) (hz : InBox z) : |D71 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd6382 z hz) (by norm_num [b6382]) (by norm_num [b6382])

theorem D72_bound (z : Vector) (hz : InBox z) : |D72 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd6408 z hz) (by norm_num [b6408]) (by norm_num [b6408])

theorem D73_bound (z : Vector) (hz : InBox z) : |D73 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd6434 z hz) (by norm_num [b6434]) (by norm_num [b6434])

theorem D74_bound (z : Vector) (hz : InBox z) : |D74 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd6457 z hz) (by norm_num [b6457]) (by norm_num [b6457])

theorem D75_bound (z : Vector) (hz : InBox z) : |D75 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd6478 z hz) (by norm_num [b6478]) (by norm_num [b6478])

theorem D76_bound (z : Vector) (hz : InBox z) : |D76 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd6495 z hz) (by norm_num [b6495]) (by norm_num [b6495])

theorem D77_bound (z : Vector) (hz : InBox z) : |D77 z| ≤ (1 : ℝ)/800 := by
  exact Exact.Interval.abs_le (bnd6512 z hz) (by norm_num [b6512]) (by norm_num [b6512])

theorem T0_center : |T0 center-center 0| ≤ (boxRadiusQ : ℝ)/100 := by
  have hh : Exact.Interval.Contains c4971 (T0 center) := mid4971
  have hs : Exact.Interval.CheckSubset c4971
      ⟨centerQ 0-boxRadiusQ/100, centerQ 0+boxRadiusQ/100⟩ := by
    decide +kernel
  have hb : center 0-(boxRadiusQ : ℝ)/100 ≤ T0 center ∧
      T0 center ≤ center 0+(boxRadiusQ : ℝ)/100 := by
    simpa only [Exact.Interval.Contains, Rat.cast_sub, Rat.cast_add, Rat.cast_div,
      Rat.cast_ofNat, center] using Exact.Interval.subset hs hh
  apply abs_le.mpr
  constructor <;> linarith only [hb.1, hb.2]

theorem T1_center : |T1 center-center 1| ≤ (boxRadiusQ : ℝ)/100 := by
  have hh : Exact.Interval.Contains c4994 (T1 center) := mid4994
  have hs : Exact.Interval.CheckSubset c4994
      ⟨centerQ 1-boxRadiusQ/100, centerQ 1+boxRadiusQ/100⟩ := by
    decide +kernel
  have hb : center 1-(boxRadiusQ : ℝ)/100 ≤ T1 center ∧
      T1 center ≤ center 1+(boxRadiusQ : ℝ)/100 := by
    simpa only [Exact.Interval.Contains, Rat.cast_sub, Rat.cast_add, Rat.cast_div,
      Rat.cast_ofNat, center] using Exact.Interval.subset hs hh
  apply abs_le.mpr
  constructor <;> linarith only [hb.1, hb.2]

theorem T2_center : |T2 center-center 2| ≤ (boxRadiusQ : ℝ)/100 := by
  have hh : Exact.Interval.Contains c5016 (T2 center) := mid5016
  have hs : Exact.Interval.CheckSubset c5016
      ⟨centerQ 2-boxRadiusQ/100, centerQ 2+boxRadiusQ/100⟩ := by
    decide +kernel
  have hb : center 2-(boxRadiusQ : ℝ)/100 ≤ T2 center ∧
      T2 center ≤ center 2+(boxRadiusQ : ℝ)/100 := by
    simpa only [Exact.Interval.Contains, Rat.cast_sub, Rat.cast_add, Rat.cast_div,
      Rat.cast_ofNat, center] using Exact.Interval.subset hs hh
  apply abs_le.mpr
  constructor <;> linarith only [hb.1, hb.2]

theorem T3_center : |T3 center-center 3| ≤ (boxRadiusQ : ℝ)/100 := by
  have hh : Exact.Interval.Contains c5037 (T3 center) := mid5037
  have hs : Exact.Interval.CheckSubset c5037
      ⟨centerQ 3-boxRadiusQ/100, centerQ 3+boxRadiusQ/100⟩ := by
    decide +kernel
  have hb : center 3-(boxRadiusQ : ℝ)/100 ≤ T3 center ∧
      T3 center ≤ center 3+(boxRadiusQ : ℝ)/100 := by
    simpa only [Exact.Interval.Contains, Rat.cast_sub, Rat.cast_add, Rat.cast_div,
      Rat.cast_ofNat, center] using Exact.Interval.subset hs hh
  apply abs_le.mpr
  constructor <;> linarith only [hb.1, hb.2]

theorem T4_center : |T4 center-center 4| ≤ (boxRadiusQ : ℝ)/100 := by
  have hh : Exact.Interval.Contains c5057 (T4 center) := mid5057
  have hs : Exact.Interval.CheckSubset c5057
      ⟨centerQ 4-boxRadiusQ/100, centerQ 4+boxRadiusQ/100⟩ := by
    decide +kernel
  have hb : center 4-(boxRadiusQ : ℝ)/100 ≤ T4 center ∧
      T4 center ≤ center 4+(boxRadiusQ : ℝ)/100 := by
    simpa only [Exact.Interval.Contains, Rat.cast_sub, Rat.cast_add, Rat.cast_div,
      Rat.cast_ofNat, center] using Exact.Interval.subset hs hh
  apply abs_le.mpr
  constructor <;> linarith only [hb.1, hb.2]

theorem T5_center : |T5 center-center 5| ≤ (boxRadiusQ : ℝ)/100 := by
  have hh : Exact.Interval.Contains c5078 (T5 center) := mid5078
  have hs : Exact.Interval.CheckSubset c5078
      ⟨centerQ 5-boxRadiusQ/100, centerQ 5+boxRadiusQ/100⟩ := by
    decide +kernel
  have hb : center 5-(boxRadiusQ : ℝ)/100 ≤ T5 center ∧
      T5 center ≤ center 5+(boxRadiusQ : ℝ)/100 := by
    simpa only [Exact.Interval.Contains, Rat.cast_sub, Rat.cast_add, Rat.cast_div,
      Rat.cast_ofNat, center] using Exact.Interval.subset hs hh
  apply abs_le.mpr
  constructor <;> linarith only [hb.1, hb.2]

theorem T6_center : |T6 center-center 6| ≤ (boxRadiusQ : ℝ)/100 := by
  have hh : Exact.Interval.Contains c5098 (T6 center) := mid5098
  have hs : Exact.Interval.CheckSubset c5098
      ⟨centerQ 6-boxRadiusQ/100, centerQ 6+boxRadiusQ/100⟩ := by
    decide +kernel
  have hb : center 6-(boxRadiusQ : ℝ)/100 ≤ T6 center ∧
      T6 center ≤ center 6+(boxRadiusQ : ℝ)/100 := by
    simpa only [Exact.Interval.Contains, Rat.cast_sub, Rat.cast_add, Rat.cast_div,
      Rat.cast_ofNat, center] using Exact.Interval.subset hs hh
  apply abs_le.mpr
  constructor <;> linarith only [hb.1, hb.2]

theorem T7_center : |T7 center-center 7| ≤ (boxRadiusQ : ℝ)/100 := by
  have hh : Exact.Interval.Contains c5117 (T7 center) := mid5117
  have hs : Exact.Interval.CheckSubset c5117
      ⟨centerQ 7-boxRadiusQ/100, centerQ 7+boxRadiusQ/100⟩ := by
    decide +kernel
  have hb : center 7-(boxRadiusQ : ℝ)/100 ≤ T7 center ∧
      T7 center ≤ center 7+(boxRadiusQ : ℝ)/100 := by
    simpa only [Exact.Interval.Contains, Rat.cast_sub, Rat.cast_add, Rat.cast_div,
      Rat.cast_ofNat, center] using Exact.Interval.subset hs hh
  apply abs_le.mpr
  constructor <;> linarith only [hb.1, hb.2]


end DiskCovering.N27.Root.Circuit
