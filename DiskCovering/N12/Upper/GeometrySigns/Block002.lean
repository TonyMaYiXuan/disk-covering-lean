module

public import DiskCovering.N12.Upper.Input
public import DiskCovering.N12.Upper.GeometryRanges.Block007

@[expose] public section

set_option maxHeartbeats 1000000

namespace DiskCovering.N12.Upper.GeometryBounds
open DiskCovering.Interval
noncomputable section

attribute [local simp] Exact.vecCons_eq_fastVecCons Exact.fastVecCons

theorem mesh_25_2 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 17) (vertices x 6) (vertices x 5) := by
  have hp : (0 : ℝ) < (b343.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b343.lo by decide +kernel)
  have h := hp.trans_le (range343 x hx).1
  have he : f343 x = orient (vertices x 17) (vertices x 6) (vertices x 5) := by
    simp only [f343, f342, f341, f340, f260, f259, f258, f257, f256, f255, f125, f124, f116, f111, f110, f105, f74, f73, f72, f71, f67, f66, f65, f60, f59, f58, f57, f56, f55, f35, f19, f6, f5, f4, f2, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_25_3 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 6) (vertices x 21) (vertices x 5) := by
  have hp : (0 : ℝ) < (b273.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b273.lo by decide +kernel)
  have h := hp.trans_le (range273 x hx).1
  have he : f273 x = orient (vertices x 6) (vertices x 21) (vertices x 5) := by
    simp only [f273, f272, f271, f259, f258, f256, f255, f35, f19, f6, f5, f4, f2, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_26_0 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 18) (vertices x 7) (vertices x 21) := by
  have hp : (0 : ℝ) < (b184.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b184.lo by decide +kernel)
  have h := hp.trans_le (range184 x hx).1
  have he : f184 x = orient (vertices x 18) (vertices x 7) (vertices x 21) := by
    simp only [f184, f183, f182, f181, f180, f179, f178, f146, f128, f127, f125, f124, f116, f114, f113, f111, f110, f105, f6, f5, f4, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_26_1 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 18) (vertices x 21) (vertices x 6) := by
  have hp : (0 : ℝ) < (b70.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b70.lo by decide +kernel)
  have h := hp.trans_le (range70 x hx).1
  have he : f70 x = orient (vertices x 18) (vertices x 21) (vertices x 6) := by
    simp only [f70, f69, f68, f67, f66, f65, f64, f63, f62, f61, f60, f59, f58, f57, f56, f55, f35, f19, f6, f5, f4, f2]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_26_2 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 18) (vertices x 7) (vertices x 6) := by
  have hp : (0 : ℝ) < (b317.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b317.lo by decide +kernel)
  have h := hp.trans_le (range317 x hx).1
  have he : f317 x = orient (vertices x 18) (vertices x 7) (vertices x 6) := by
    simp only [f317, f316, f315, f314, f313, f312, f311, f310, f309, f308, f307, f260, f259, f258, f256, f255, f181, f180, f179, f178, f146, f128, f127, f125, f124, f116, f114, f113, f111, f110, f105, f88, f70, f69, f68, f67, f66, f65, f64, f63, f62, f61, f60, f59, f58, f57, f56, f55, f35, f19, f6, f5, f4, f2, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_26_3 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 7) (vertices x 21) (vertices x 6) := by
  have hp : (0 : ℝ) < (b321.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b321.lo by decide +kernel)
  have h := hp.trans_le (range321 x hx).1
  have he : f321 x = orient (vertices x 7) (vertices x 21) (vertices x 6) := by
    simp only [f321, f320, f319, f318, f309, f308, f272, f259, f258, f256, f255, f146, f88, f35, f6, f5, f4, f2, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_27_0 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 5) (vertices x 6) (vertices x 21) := by
  have hp : (0 : ℝ) < (b273.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b273.lo by decide +kernel)
  have h := hp.trans_le (range273 x hx).1
  have he : f273 x = orient (vertices x 5) (vertices x 6) (vertices x 21) := by
    simp only [f273, f272, f271, f259, f258, f256, f255, f35, f19, f6, f5, f4, f2, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_27_1 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 5) (vertices x 21) (vertices x 9) := by
  have hp : (0 : ℝ) < (b243.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b243.lo by decide +kernel)
  have h := hp.trans_le (range243 x hx).1
  have he : f243 x = orient (vertices x 5) (vertices x 21) (vertices x 9) := by
    simp only [f243, f242, f5, f3, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_27_2 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 5) (vertices x 6) (vertices x 9) := by
  have hp : (0 : ℝ) < (b330.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b330.lo by decide +kernel)
  have h := hp.trans_le (range330 x hx).1
  have he : f330 x = orient (vertices x 5) (vertices x 6) (vertices x 9) := by
    simp only [f330, f329, f328, f282, f281, f280, f272, f271, f259, f258, f256, f255, f243, f242, f35, f19, f6, f5, f4, f3, f2, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_27_3 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 6) (vertices x 21) (vertices x 9) := by
  have hp : (0 : ℝ) < (b287.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b287.lo by decide +kernel)
  have h := hp.trans_le (range287 x hx).1
  have he : f287 x = orient (vertices x 6) (vertices x 21) (vertices x 9) := by
    simp only [f287, f281, f280, f35, f6, f3, f2]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_28_0 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 7) (vertices x 10) (vertices x 21) := by
  have hp : (0 : ℝ) < (b254.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b254.lo by decide +kernel)
  have h := hp.trans_le (range254 x hx).1
  have he : f254 x = orient (vertices x 7) (vertices x 10) (vertices x 21) := by
    simp only [f254, f253, f252, f248, f247, f243, f242, f146, f6, f5, f3, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_28_1 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 7) (vertices x 21) (vertices x 6) := by
  have hp : (0 : ℝ) < (b321.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b321.lo by decide +kernel)
  have h := hp.trans_le (range321 x hx).1
  have he : f321 x = orient (vertices x 7) (vertices x 21) (vertices x 6) := by
    simp only [f321, f320, f319, f318, f309, f308, f272, f259, f258, f256, f255, f146, f88, f35, f6, f5, f4, f2, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_28_2 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 7) (vertices x 10) (vertices x 6) := by
  have hp : (0 : ℝ) < (b333.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b333.lo by decide +kernel)
  have h := hp.trans_le (range333 x hx).1
  have he : f333 x = orient (vertices x 7) (vertices x 10) (vertices x 6) := by
    simp only [f333, f332, f331, f319, f318, f309, f308, f284, f283, f282, f281, f280, f272, f259, f258, f256, f255, f253, f252, f248, f247, f243, f242, f146, f88, f35, f19, f6, f5, f4, f3, f2, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_28_3 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 10) (vertices x 21) (vertices x 6) := by
  have hp : (0 : ℝ) < (b287.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b287.lo by decide +kernel)
  have h := hp.trans_le (range287 x hx).1
  have he : f287 x = orient (vertices x 10) (vertices x 21) (vertices x 6) := by
    simp only [f287, f281, f280, f35, f6, f3, f2]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_29_0 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 10) (vertices x 7) (vertices x 19) := by
  have hp : (0 : ℝ) < (b251.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b251.lo by decide +kernel)
  have h := hp.trans_le (range251 x hx).1
  have he : f251 x = orient (vertices x 10) (vertices x 7) (vertices x 19) := by
    simp only [f251, f250, f249, f248, f247, f246, f243, f242, f149, f148, f147, f146, f108, f107, f105, f88, f6, f5, f3, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_29_1 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 10) (vertices x 19) (vertices x 8) := by
  have hp : (0 : ℝ) < (b251.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b251.lo by decide +kernel)
  have h := hp.trans_le (range251 x hx).1
  have he : f251 x = orient (vertices x 10) (vertices x 19) (vertices x 8) := by
    simp only [f251, f250, f249, f248, f247, f246, f243, f242, f149, f148, f147, f146, f108, f107, f105, f88, f6, f5, f3, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_29_2 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 10) (vertices x 7) (vertices x 8) := by
  have hp : (0 : ℝ) < (b299.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b299.lo by decide +kernel)
  have h := hp.trans_le (range299 x hx).1
  have he : f299 x = orient (vertices x 10) (vertices x 7) (vertices x 8) := by
    simp only [f299, f298, f297, f296, f295, f294, f293, f292, f291, f290, f289, f288, f248, f247, f243, f242, f35, f19, f6, f5, f4, f3, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_29_3 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 7) (vertices x 19) (vertices x 8) := by
  have hp : (0 : ℝ) < (b306.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b306.lo by decide +kernel)
  have h := hp.trans_le (range306 x hx).1
  have he : f306 x = orient (vertices x 7) (vertices x 19) (vertices x 8) := by
    simp only [f306, f305, f304, f303, f302, f301, f300, f295, f294, f292, f291, f290, f108, f107, f105, f35, f19, f6, f5, f4, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_30_0 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 6) (vertices x 10) (vertices x 21) := by
  have hp : (0 : ℝ) < (b287.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b287.lo by decide +kernel)
  have h := hp.trans_le (range287 x hx).1
  have he : f287 x = orient (vertices x 6) (vertices x 10) (vertices x 21) := by
    simp only [f287, f281, f280, f35, f6, f3, f2]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_30_1 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 6) (vertices x 21) (vertices x 9) := by
  have hp : (0 : ℝ) < (b287.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b287.lo by decide +kernel)
  have h := hp.trans_le (range287 x hx).1
  have he : f287 x = orient (vertices x 6) (vertices x 21) (vertices x 9) := by
    simp only [f287, f281, f280, f35, f6, f3, f2]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_30_2 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 6) (vertices x 10) (vertices x 9) := by
  have hp : (0 : ℝ) < (b347.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b347.lo by decide +kernel)
  have h := hp.trans_le (range347 x hx).1
  have he : f347 x = orient (vertices x 6) (vertices x 10) (vertices x 9) := by
    simp only [f347, f346, f345, f344, f281, f280, f19, f6, f3, f2]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_30_3 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 10) (vertices x 21) (vertices x 9) := by
  have hp : (0 : ℝ) < (b348.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b348.lo by decide +kernel)
  have h := hp.trans_le (range348 x hx).1
  have he : f348 x = orient (vertices x 10) (vertices x 21) (vertices x 9) := by
    simp only [f348, f345, f344, f35, f6, f3]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_31_0 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 3) (vertices x 9) (vertices x 21) := by
  have hp : (0 : ℝ) < (b287.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b287.lo by decide +kernel)
  have h := hp.trans_le (range287 x hx).1
  have he : f287 x = orient (vertices x 3) (vertices x 9) (vertices x 21) := by
    simp only [f287, f281, f280, f35, f6, f3, f2]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_31_1 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 3) (vertices x 21) (vertices x 11) := by
  have hp : (0 : ℝ) < (b287.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b287.lo by decide +kernel)
  have h := hp.trans_le (range287 x hx).1
  have he : f287 x = orient (vertices x 3) (vertices x 21) (vertices x 11) := by
    simp only [f287, f281, f280, f35, f6, f3, f2]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_31_2 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 3) (vertices x 9) (vertices x 11) := by
  have hp : (0 : ℝ) < (b347.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b347.lo by decide +kernel)
  have h := hp.trans_le (range347 x hx).1
  have he : f347 x = orient (vertices x 3) (vertices x 9) (vertices x 11) := by
    simp only [f347, f346, f345, f344, f281, f280, f19, f6, f3, f2]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_31_3 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 9) (vertices x 21) (vertices x 11) := by
  have hp : (0 : ℝ) < (b348.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b348.lo by decide +kernel)
  have h := hp.trans_le (range348 x hx).1
  have he : f348 x = orient (vertices x 9) (vertices x 21) (vertices x 11) := by
    simp only [f348, f345, f344, f35, f6, f3]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_32_0 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 0) (vertices x 11) (vertices x 21) := by
  have hp : (0 : ℝ) < (b287.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b287.lo by decide +kernel)
  have h := hp.trans_le (range287 x hx).1
  have he : f287 x = orient (vertices x 0) (vertices x 11) (vertices x 21) := by
    simp only [f287, f281, f280, f35, f6, f3, f2]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_32_1 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 0) (vertices x 21) (vertices x 10) := by
  have hp : (0 : ℝ) < (b287.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b287.lo by decide +kernel)
  have h := hp.trans_le (range287 x hx).1
  have he : f287 x = orient (vertices x 0) (vertices x 21) (vertices x 10) := by
    simp only [f287, f281, f280, f35, f6, f3, f2]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_32_2 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 0) (vertices x 11) (vertices x 10) := by
  have hp : (0 : ℝ) < (b347.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b347.lo by decide +kernel)
  have h := hp.trans_le (range347 x hx).1
  have he : f347 x = orient (vertices x 0) (vertices x 11) (vertices x 10) := by
    simp only [f347, f346, f345, f344, f281, f280, f19, f6, f3, f2]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_32_3 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 11) (vertices x 21) (vertices x 10) := by
  have hp : (0 : ℝ) < (b348.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b348.lo by decide +kernel)
  have h := hp.trans_le (range348 x hx).1
  have he : f348 x = orient (vertices x 11) (vertices x 21) (vertices x 10) := by
    simp only [f348, f345, f344, f35, f6, f3]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem fan_0 (x : Params) (hx : RootBox x) :
    0 < cross (anchors x 0) (anchors x 1) := by
  have hp : (0 : ℝ) < (b104.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b104.lo by decide +kernel)
  have h := hp.trans_le (range104 x hx).1
  have he : f104 x = cross (anchors x 0) (anchors x 1) := by
    simp only [f104, f103, f102, f101, f100, f99, f98, f97, f96, f95, f94, f93, f92, f91, f90, f89, f88, f87, f86, f85, f84, f83, f82, f81, f24, f16, f11, f7, f6, f5, f4]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem fan_1 (x : Params) (hx : RootBox x) :
    0 < cross (anchors x 1) (anchors x 2) := by
  have hp : (0 : ℝ) < (b167.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b167.lo by decide +kernel)
  have h := hp.trans_le (range167 x hx).1
  have he : f167 x = cross (anchors x 1) (anchors x 2) := by
    simp only [f167, f166, f165, f91, f90, f35, f16, f6, f5, f4]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem fan_2 (x : Params) (hx : RootBox x) :
    0 < cross (anchors x 2) (anchors x 3) := by
  have hp : (0 : ℝ) < (b54.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b54.lo by decide +kernel)
  have h := hp.trans_le (range54 x hx).1
  have he : f54 x = cross (anchors x 2) (anchors x 3) := by
    simp only [f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem fan_3 (x : Params) (hx : RootBox x) :
    0 < cross (anchors x 3) (anchors x 4) := by
  have hp : (0 : ℝ) < (b167.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b167.lo by decide +kernel)
  have h := hp.trans_le (range167 x hx).1
  have he : f167 x = cross (anchors x 3) (anchors x 4) := by
    simp only [f167, f166, f165, f91, f90, f35, f16, f6, f5, f4]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem fan_4 (x : Params) (hx : RootBox x) :
    0 < cross (anchors x 4) (anchors x 5) := by
  have hp : (0 : ℝ) < (b220.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b220.lo by decide +kernel)
  have h := hp.trans_le (range220 x hx).1
  have he : f220 x = cross (anchors x 4) (anchors x 5) := by
    simp only [f220, f219, f16, f5, f4]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem fan_5 (x : Params) (hx : RootBox x) :
    0 < cross (anchors x 5) (anchors x 6) := by
  have hp : (0 : ℝ) < (b237.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b237.lo by decide +kernel)
  have h := hp.trans_le (range237 x hx).1
  have he : f237 x = cross (anchors x 5) (anchors x 6) := by
    simp only [f237, f236, f235, f234, f233, f232, f231, f230, f229, f228, f227, f219, f41, f40, f35, f34, f33, f27, f26, f25, f24, f18, f17, f16, f10, f9, f8, f7, f6, f5, f4]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem fan_6 (x : Params) (hx : RootBox x) :
    0 < cross (anchors x 6) (anchors x 7) := by
  have hp : (0 : ℝ) < (b167.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b167.lo by decide +kernel)
  have h := hp.trans_le (range167 x hx).1
  have he : f167 x = cross (anchors x 6) (anchors x 7) := by
    simp only [f167, f166, f165, f91, f90, f35, f16, f6, f5, f4]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem fan_7 (x : Params) (hx : RootBox x) :
    0 < cross (anchors x 7) (anchors x 8) := by
  have hp : (0 : ℝ) < (b167.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b167.lo by decide +kernel)
  have h := hp.trans_le (range167 x hx).1
  have he : f167 x = cross (anchors x 7) (anchors x 8) := by
    simp only [f167, f166, f165, f91, f90, f35, f16, f6, f5, f4]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem fan_8 (x : Params) (hx : RootBox x) :
    0 < cross (anchors x 8) (anchors x 0) := by
  have hp : (0 : ℝ) < (b54.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b54.lo by decide +kernel)
  have h := hp.trans_le (range54 x hx).1
  have he : f54 x = cross (anchors x 8) (anchors x 0) := by
    simp only [f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem core_0 (x : Params) (hx : RootBox x) :
    0 < orient (centersAt x 0) (centersAt x 1) (centersAt x 11) := by
  have hp : (0 : ℝ) < (b286.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b286.lo by decide +kernel)
  have h := hp.trans_le (range286 x hx).1
  have he : f286 x = orient (centersAt x 0) (centersAt x 1) (centersAt x 11) := by
    simp only [f286, f285, f284, f283, f282, f281, f280, f272, f271, f259, f258, f256, f255, f253, f252, f248, f247, f243, f242, f146, f35, f19, f6, f5, f4, f3, f2, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem slack_0_0 (x : Params) (hx : RootBox x) :
    0 < (x 0)^2 - sqDist (coreWitnesses x 0) (centersAt x 0) := by
  have hp : (0 : ℝ) < (b357.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b357.lo by decide +kernel)
  have h := hp.trans_le (range357 x hx).1
  have he : f357 x = (x 0)^2 - sqDist (coreWitnesses x 0) (centersAt x 0) := by
    simp only [f357, f356, f355, f354, f353, f352, f351, f350, f349, f71, f2, f0]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem slack_0_1 (x : Params) (hx : RootBox x) :
    0 < (x 0)^2 - sqDist (coreWitnesses x 0) (centersAt x 1) := by
  have hp : (0 : ℝ) < (b385.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b385.lo by decide +kernel)
  have h := hp.trans_le (range385 x hx).1
  have he : f385 x = (x 0)^2 - sqDist (coreWitnesses x 0) (centersAt x 1) := by
    simp only [f385, f384, f383, f382, f381, f380, f379, f378, f377, f376, f375, f374, f373, f372, f371, f370, f369, f368, f367, f366, f365, f364, f363, f362, f361, f360, f359, f358, f354, f349, f291, f290, f116, f107, f105, f88, f6, f5, f4, f1, f0]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem slack_0_11 (x : Params) (hx : RootBox x) :
    0 < (x 0)^2 - sqDist (coreWitnesses x 0) (centersAt x 11) := by
  have hp : (0 : ℝ) < (b396.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b396.lo by decide +kernel)
  have h := hp.trans_le (range396 x hx).1
  have he : f396 x = (x 0)^2 - sqDist (coreWitnesses x 0) (centersAt x 11) := by
    simp only [f396, f395, f394, f393, f392, f391, f390, f389, f388, f387, f386, f364, f360, f354, f349, f345, f344, f88, f6, f3, f0]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem core_1 (x : Params) (hx : RootBox x) :
    0 < orient (centersAt x 0) (centersAt x 10) (centersAt x 8) := by
  have hp : (0 : ℝ) < (b286.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b286.lo by decide +kernel)
  have h := hp.trans_le (range286 x hx).1
  have he : f286 x = orient (centersAt x 0) (centersAt x 10) (centersAt x 8) := by
    simp only [f286, f285, f284, f283, f282, f281, f280, f272, f271, f259, f258, f256, f255, f253, f252, f248, f247, f243, f242, f146, f35, f19, f6, f5, f4, f3, f2, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem slack_1_0 (x : Params) (hx : RootBox x) :
    0 < (x 0)^2 - sqDist (coreWitnesses x 1) (centersAt x 0) := by
  have hp : (0 : ℝ) < (b357.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b357.lo by decide +kernel)
  have h := hp.trans_le (range357 x hx).1
  have he : f357 x = (x 0)^2 - sqDist (coreWitnesses x 1) (centersAt x 0) := by
    simp only [f357, f356, f355, f354, f353, f352, f351, f350, f349, f71, f2, f0]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem slack_1_10 (x : Params) (hx : RootBox x) :
    0 < (x 0)^2 - sqDist (coreWitnesses x 1) (centersAt x 10) := by
  have hp : (0 : ℝ) < (b396.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b396.lo by decide +kernel)
  have h := hp.trans_le (range396 x hx).1
  have he : f396 x = (x 0)^2 - sqDist (coreWitnesses x 1) (centersAt x 10) := by
    simp only [f396, f395, f394, f393, f392, f391, f390, f389, f388, f387, f386, f364, f360, f354, f349, f345, f344, f88, f6, f3, f0]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem slack_1_8 (x : Params) (hx : RootBox x) :
    0 < (x 0)^2 - sqDist (coreWitnesses x 1) (centersAt x 8) := by
  have hp : (0 : ℝ) < (b385.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b385.lo by decide +kernel)
  have h := hp.trans_le (range385 x hx).1
  have he : f385 x = (x 0)^2 - sqDist (coreWitnesses x 1) (centersAt x 8) := by
    simp only [f385, f384, f383, f382, f381, f380, f379, f378, f377, f376, f375, f374, f373, f372, f371, f370, f369, f368, f367, f366, f365, f364, f363, f362, f361, f360, f359, f358, f354, f349, f291, f290, f116, f107, f105, f88, f6, f5, f4, f1, f0]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem core_2 (x : Params) (hx : RootBox x) :
    0 < orient (centersAt x 0) (centersAt x 11) (centersAt x 10) := by
  have hp : (0 : ℝ) < (b347.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b347.lo by decide +kernel)
  have h := hp.trans_le (range347 x hx).1
  have he : f347 x = orient (centersAt x 0) (centersAt x 11) (centersAt x 10) := by
    simp only [f347, f346, f345, f344, f281, f280, f19, f6, f3, f2]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h
end
end DiskCovering.N12.Upper.GeometryBounds
