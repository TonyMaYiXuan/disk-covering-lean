module

public import DiskCovering.N12.Upper.Input
public import DiskCovering.N12.Upper.GeometryRanges.Block007

@[expose] public section

set_option maxHeartbeats 1000000

namespace DiskCovering.N12.Upper.GeometrySigns.GeometryBounds
open GeometryRanges.GeometryBounds (range149 range164 range184 range212 range226 range243 range245 range251 range254 range270 range273 range279 range286 range287 range299 range306 range317 range321 range327 range330 range333 range336 range339 range70 range74)
open Root (Params RootBox activeWitnesses anchors centersAt)
open DiskCovering.N12.Upper.GeometryBounds (b149 b164 b184 b212 b226 b243 b245 b251 b254 b270 b273 b279 b286 b287 b299 b306 b317 b321 b327 b330 b333 b336 b339 b70 b74 f1 f105 f107 f108 f11 f110 f111 f113 f114 f116 f117 f118 f119 f121 f122 f124 f125 f127 f128 f130 f131 f133 f134 f146 f147 f148 f149 f150 f151 f152 f153 f154 f155 f156 f157 f158 f159 f160 f161 f162 f163 f164 f178 f179 f180 f181 f182 f183 f184 f187 f188 f19 f190 f194 f195 f2 f203 f204 f205 f206 f207 f208 f209 f210 f211 f212 f219 f226 f228 f242 f243 f244 f245 f246 f247 f248 f249 f250 f251 f252 f253 f254 f255 f256 f257 f258 f259 f260 f261 f262 f263 f264 f265 f266 f267 f268 f269 f270 f271 f272 f273 f274 f275 f276 f277 f278 f279 f280 f281 f282 f283 f284 f285 f286 f287 f288 f289 f290 f291 f292 f293 f294 f295 f296 f297 f298 f299 f3 f300 f301 f302 f303 f304 f305 f306 f307 f308 f309 f310 f311 f312 f313 f314 f315 f316 f317 f318 f319 f320 f321 f322 f323 f324 f325 f326 f327 f328 f329 f330 f331 f332 f333 f334 f335 f336 f337 f338 f339 f35 f4 f5 f55 f56 f57 f58 f59 f6 f60 f61 f62 f63 f64 f65 f66 f67 f68 f69 f70 f71 f72 f73 f74 f82 f86 f88 f95)
open Geometry.Rod (orient)
open Geometry.Basic (cross vsub)
open Exact.Interval
noncomputable section

attribute [local simp] Exact.Certificate.vecCons_eq_fastVecCons Exact.Certificate.fastVecCons

theorem mesh_13_0 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 13) (vertices x 21) (vertices x 1) := by
  have hp : (0 : ℝ) < (b149.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b149.lo by decide +kernel)
  have h := hp.trans_le (range149 x hx).1
  have he : f149 x = orient (vertices x 13) (vertices x 21) (vertices x 1) := by
    simp only [f149, f148, f147, f146, f108, f107, f105, f6, f5, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_13_1 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 13) (vertices x 11) (vertices x 1) := by
  have hp : (0 : ℝ) < (b251.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b251.lo by decide +kernel)
  have h := hp.trans_le (range251 x hx).1
  have he : f251 x = orient (vertices x 13) (vertices x 11) (vertices x 1) := by
    simp only [f251, f250, f249, f248, f247, f246, f243, f242, f149, f148, f147, f146, f108, f107, f105, f88, f6, f5, f3, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_13_2 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 11) (vertices x 21) (vertices x 1) := by
  have hp : (0 : ℝ) < (b254.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b254.lo by decide +kernel)
  have h := hp.trans_le (range254 x hx).1
  have he : f254 x = orient (vertices x 11) (vertices x 21) (vertices x 1) := by
    simp only [f254, f253, f252, f248, f247, f243, f242, f146, f6, f5, f3, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_14_0 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 21) (vertices x 13) (vertices x 2) := by
  have hp : (0 : ℝ) < (b149.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b149.lo by decide +kernel)
  have h := hp.trans_le (range149 x hx).1
  have he : f149 x = orient (vertices x 21) (vertices x 13) (vertices x 2) := by
    simp only [f149, f148, f147, f146, f108, f107, f105, f6, f5, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_14_1 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 21) (vertices x 11) (vertices x 2) := by
  have hp : (0 : ℝ) < (b254.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b254.lo by decide +kernel)
  have h := hp.trans_le (range254 x hx).1
  have he : f254 x = orient (vertices x 21) (vertices x 11) (vertices x 2) := by
    simp only [f254, f253, f252, f248, f247, f243, f242, f146, f6, f5, f3, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_14_2 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 11) (vertices x 13) (vertices x 2) := by
  have hp : (0 : ℝ) < (b251.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b251.lo by decide +kernel)
  have h := hp.trans_le (range251 x hx).1
  have he : f251 x = orient (vertices x 11) (vertices x 13) (vertices x 2) := by
    simp only [f251, f250, f249, f248, f247, f246, f243, f242, f149, f148, f147, f146, f108, f107, f105, f88, f6, f5, f3, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_15_0 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 12) (vertices x 1) (vertices x 21) := by
  have hp : (0 : ℝ) < (b164.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b164.lo by decide +kernel)
  have h := hp.trans_le (range164 x hx).1
  have he : f164 x = orient (vertices x 12) (vertices x 1) (vertices x 21) := by
    simp only [f164, f163, f162, f161, f160, f159, f158, f157, f156, f155, f154, f153, f152, f151, f150, f134, f133, f131, f130, f128, f127, f125, f124, f122, f121, f119, f118, f117, f116, f114, f113, f111, f110, f105, f95, f86, f82, f11, f6, f5, f4, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_15_1 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 12) (vertices x 21) (vertices x 0) := by
  have hp : (0 : ℝ) < (b70.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b70.lo by decide +kernel)
  have h := hp.trans_le (range70 x hx).1
  have he : f70 x = orient (vertices x 12) (vertices x 21) (vertices x 0) := by
    simp only [f70, f69, f68, f67, f66, f65, f64, f63, f62, f61, f60, f59, f58, f57, f56, f55, f35, f19, f6, f5, f4, f2]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_15_2 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 12) (vertices x 1) (vertices x 0) := by
  have hp : (0 : ℝ) < (b270.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b270.lo by decide +kernel)
  have h := hp.trans_le (range270 x hx).1
  have he : f270 x = orient (vertices x 12) (vertices x 1) (vertices x 0) := by
    simp only [f270, f269, f268, f267, f266, f265, f264, f263, f262, f261, f260, f259, f258, f257, f256, f255, f157, f156, f155, f154, f153, f152, f151, f150, f134, f133, f131, f130, f128, f127, f125, f124, f122, f121, f119, f118, f117, f116, f114, f113, f111, f110, f105, f95, f86, f82, f70, f69, f68, f67, f66, f65, f64, f63, f62, f61, f60, f59, f58, f57, f56, f55, f35, f19, f11, f6, f5, f4, f2, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_15_3 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 1) (vertices x 21) (vertices x 0) := by
  have hp : (0 : ℝ) < (b273.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b273.lo by decide +kernel)
  have h := hp.trans_le (range273 x hx).1
  have he : f273 x = orient (vertices x 1) (vertices x 21) (vertices x 0) := by
    simp only [f273, f272, f271, f259, f258, f256, f255, f35, f19, f6, f5, f4, f2, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_16_0 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 20) (vertices x 0) (vertices x 21) := by
  have hp : (0 : ℝ) < (b74.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b74.lo by decide +kernel)
  have h := hp.trans_le (range74 x hx).1
  have he : f74 x = orient (vertices x 20) (vertices x 0) (vertices x 21) := by
    simp only [f74, f73, f72, f71, f67, f66, f65, f60, f59, f58, f57, f56, f55, f35, f19, f6, f5, f4, f2]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_16_1 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 20) (vertices x 21) (vertices x 8) := by
  have hp : (0 : ℝ) < (b184.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b184.lo by decide +kernel)
  have h := hp.trans_le (range184 x hx).1
  have he : f184 x = orient (vertices x 20) (vertices x 21) (vertices x 8) := by
    simp only [f184, f183, f182, f181, f180, f179, f178, f146, f128, f127, f125, f124, f116, f114, f113, f111, f110, f105, f6, f5, f4, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_16_2 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 20) (vertices x 0) (vertices x 8) := by
  have hp : (0 : ℝ) < (b279.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b279.lo by decide +kernel)
  have h := hp.trans_le (range279 x hx).1
  have he : f279 x = orient (vertices x 20) (vertices x 0) (vertices x 8) := by
    simp only [f279, f278, f277, f276, f275, f274, f260, f259, f258, f257, f256, f255, f181, f180, f179, f178, f146, f128, f127, f125, f124, f116, f114, f113, f111, f110, f105, f74, f73, f72, f71, f67, f66, f65, f60, f59, f58, f57, f56, f55, f35, f19, f6, f5, f4, f2, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_16_3 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 0) (vertices x 21) (vertices x 8) := by
  have hp : (0 : ℝ) < (b273.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b273.lo by decide +kernel)
  have h := hp.trans_le (range273 x hx).1
  have he : f273 x = orient (vertices x 0) (vertices x 21) (vertices x 8) := by
    simp only [f273, f272, f271, f259, f258, f256, f255, f35, f19, f6, f5, f4, f2, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_17_0 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 8) (vertices x 0) (vertices x 21) := by
  have hp : (0 : ℝ) < (b273.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b273.lo by decide +kernel)
  have h := hp.trans_le (range273 x hx).1
  have he : f273 x = orient (vertices x 8) (vertices x 0) (vertices x 21) := by
    simp only [f273, f272, f271, f259, f258, f256, f255, f35, f19, f6, f5, f4, f2, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_17_1 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 8) (vertices x 21) (vertices x 10) := by
  have hp : (0 : ℝ) < (b254.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b254.lo by decide +kernel)
  have h := hp.trans_le (range254 x hx).1
  have he : f254 x = orient (vertices x 8) (vertices x 21) (vertices x 10) := by
    simp only [f254, f253, f252, f248, f247, f243, f242, f146, f6, f5, f3, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_17_2 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 8) (vertices x 0) (vertices x 10) := by
  have hp : (0 : ℝ) < (b286.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b286.lo by decide +kernel)
  have h := hp.trans_le (range286 x hx).1
  have he : f286 x = orient (vertices x 8) (vertices x 0) (vertices x 10) := by
    simp only [f286, f285, f284, f283, f282, f281, f280, f272, f271, f259, f258, f256, f255, f253, f252, f248, f247, f243, f242, f146, f35, f19, f6, f5, f4, f3, f2, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_17_3 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 0) (vertices x 21) (vertices x 10) := by
  have hp : (0 : ℝ) < (b287.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b287.lo by decide +kernel)
  have h := hp.trans_le (range287 x hx).1
  have he : f287 x = orient (vertices x 0) (vertices x 21) (vertices x 10) := by
    simp only [f287, f281, f280, f35, f6, f3, f2]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_18_0 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 1) (vertices x 11) (vertices x 21) := by
  have hp : (0 : ℝ) < (b254.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b254.lo by decide +kernel)
  have h := hp.trans_le (range254 x hx).1
  have he : f254 x = orient (vertices x 1) (vertices x 11) (vertices x 21) := by
    simp only [f254, f253, f252, f248, f247, f243, f242, f146, f6, f5, f3, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_18_1 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 1) (vertices x 21) (vertices x 0) := by
  have hp : (0 : ℝ) < (b273.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b273.lo by decide +kernel)
  have h := hp.trans_le (range273 x hx).1
  have he : f273 x = orient (vertices x 1) (vertices x 21) (vertices x 0) := by
    simp only [f273, f272, f271, f259, f258, f256, f255, f35, f19, f6, f5, f4, f2, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_18_2 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 1) (vertices x 11) (vertices x 0) := by
  have hp : (0 : ℝ) < (b286.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b286.lo by decide +kernel)
  have h := hp.trans_le (range286 x hx).1
  have he : f286 x = orient (vertices x 1) (vertices x 11) (vertices x 0) := by
    simp only [f286, f285, f284, f283, f282, f281, f280, f272, f271, f259, f258, f256, f255, f253, f252, f248, f247, f243, f242, f146, f35, f19, f6, f5, f4, f3, f2, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_18_3 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 11) (vertices x 21) (vertices x 0) := by
  have hp : (0 : ℝ) < (b287.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b287.lo by decide +kernel)
  have h := hp.trans_le (range287 x hx).1
  have he : f287 x = orient (vertices x 11) (vertices x 21) (vertices x 0) := by
    simp only [f287, f281, f280, f35, f6, f3, f2]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_19_0 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 11) (vertices x 1) (vertices x 13) := by
  have hp : (0 : ℝ) < (b251.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b251.lo by decide +kernel)
  have h := hp.trans_le (range251 x hx).1
  have he : f251 x = orient (vertices x 11) (vertices x 1) (vertices x 13) := by
    simp only [f251, f250, f249, f248, f247, f246, f243, f242, f149, f148, f147, f146, f108, f107, f105, f88, f6, f5, f3, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_19_1 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 11) (vertices x 13) (vertices x 2) := by
  have hp : (0 : ℝ) < (b251.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b251.lo by decide +kernel)
  have h := hp.trans_le (range251 x hx).1
  have he : f251 x = orient (vertices x 11) (vertices x 13) (vertices x 2) := by
    simp only [f251, f250, f249, f248, f247, f246, f243, f242, f149, f148, f147, f146, f108, f107, f105, f88, f6, f5, f3, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_19_2 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 11) (vertices x 1) (vertices x 2) := by
  have hp : (0 : ℝ) < (b299.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b299.lo by decide +kernel)
  have h := hp.trans_le (range299 x hx).1
  have he : f299 x = orient (vertices x 11) (vertices x 1) (vertices x 2) := by
    simp only [f299, f298, f297, f296, f295, f294, f293, f292, f291, f290, f289, f288, f248, f247, f243, f242, f35, f19, f6, f5, f4, f3, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_19_3 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 1) (vertices x 13) (vertices x 2) := by
  have hp : (0 : ℝ) < (b306.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b306.lo by decide +kernel)
  have h := hp.trans_le (range306 x hx).1
  have he : f306 x = orient (vertices x 1) (vertices x 13) (vertices x 2) := by
    simp only [f306, f305, f304, f303, f302, f301, f300, f295, f294, f292, f291, f290, f108, f107, f105, f35, f19, f6, f5, f4, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_20_0 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 14) (vertices x 3) (vertices x 21) := by
  have hp : (0 : ℝ) < (b70.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b70.lo by decide +kernel)
  have h := hp.trans_le (range70 x hx).1
  have he : f70 x = orient (vertices x 14) (vertices x 3) (vertices x 21) := by
    simp only [f70, f69, f68, f67, f66, f65, f64, f63, f62, f61, f60, f59, f58, f57, f56, f55, f35, f19, f6, f5, f4, f2]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_20_1 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 14) (vertices x 21) (vertices x 2) := by
  have hp : (0 : ℝ) < (b184.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b184.lo by decide +kernel)
  have h := hp.trans_le (range184 x hx).1
  have he : f184 x = orient (vertices x 14) (vertices x 21) (vertices x 2) := by
    simp only [f184, f183, f182, f181, f180, f179, f178, f146, f128, f127, f125, f124, f116, f114, f113, f111, f110, f105, f6, f5, f4, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_20_2 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 14) (vertices x 3) (vertices x 2) := by
  have hp : (0 : ℝ) < (b317.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b317.lo by decide +kernel)
  have h := hp.trans_le (range317 x hx).1
  have he : f317 x = orient (vertices x 14) (vertices x 3) (vertices x 2) := by
    simp only [f317, f316, f315, f314, f313, f312, f311, f310, f309, f308, f307, f260, f259, f258, f256, f255, f181, f180, f179, f178, f146, f128, f127, f125, f124, f116, f114, f113, f111, f110, f105, f88, f70, f69, f68, f67, f66, f65, f64, f63, f62, f61, f60, f59, f58, f57, f56, f55, f35, f19, f6, f5, f4, f2, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_20_3 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 3) (vertices x 21) (vertices x 2) := by
  have hp : (0 : ℝ) < (b321.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b321.lo by decide +kernel)
  have h := hp.trans_le (range321 x hx).1
  have he : f321 x = orient (vertices x 3) (vertices x 21) (vertices x 2) := by
    simp only [f321, f320, f319, f318, f309, f308, f272, f259, f258, f256, f255, f146, f88, f35, f6, f5, f4, f2, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_21_0 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 15) (vertices x 4) (vertices x 21) := by
  have hp : (0 : ℝ) < (b184.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b184.lo by decide +kernel)
  have h := hp.trans_le (range184 x hx).1
  have he : f184 x = orient (vertices x 15) (vertices x 4) (vertices x 21) := by
    simp only [f184, f183, f182, f181, f180, f179, f178, f146, f128, f127, f125, f124, f116, f114, f113, f111, f110, f105, f6, f5, f4, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_21_1 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 15) (vertices x 21) (vertices x 3) := by
  have hp : (0 : ℝ) < (b212.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b212.lo by decide +kernel)
  have h := hp.trans_le (range212 x hx).1
  have he : f212 x = orient (vertices x 15) (vertices x 21) (vertices x 3) := by
    simp only [f212, f211, f210, f209, f208, f207, f206, f205, f204, f203, f195, f194, f190, f188, f187, f88, f86, f66, f65, f63, f62, f60, f59, f57, f56, f55, f11, f6, f5, f4, f2]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_21_2 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 15) (vertices x 4) (vertices x 3) := by
  have hp : (0 : ℝ) < (b327.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b327.lo by decide +kernel)
  have h := hp.trans_le (range327 x hx).1
  have he : f327 x = orient (vertices x 15) (vertices x 4) (vertices x 3) := by
    simp only [f327, f326, f325, f324, f323, f322, f260, f259, f258, f257, f256, f255, f212, f211, f210, f209, f208, f207, f206, f205, f204, f203, f195, f194, f190, f188, f187, f181, f180, f179, f178, f146, f128, f127, f125, f124, f116, f114, f113, f111, f110, f105, f88, f86, f66, f65, f63, f62, f60, f59, f57, f56, f55, f35, f19, f11, f6, f5, f4, f2, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_21_3 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 4) (vertices x 21) (vertices x 3) := by
  have hp : (0 : ℝ) < (b273.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b273.lo by decide +kernel)
  have h := hp.trans_le (range273 x hx).1
  have he : f273 x = orient (vertices x 4) (vertices x 21) (vertices x 3) := by
    simp only [f273, f272, f271, f259, f258, f256, f255, f35, f19, f6, f5, f4, f2, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_22_0 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 4) (vertices x 9) (vertices x 21) := by
  have hp : (0 : ℝ) < (b243.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b243.lo by decide +kernel)
  have h := hp.trans_le (range243 x hx).1
  have he : f243 x = orient (vertices x 4) (vertices x 9) (vertices x 21) := by
    simp only [f243, f242, f5, f3, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_22_1 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 4) (vertices x 21) (vertices x 3) := by
  have hp : (0 : ℝ) < (b273.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b273.lo by decide +kernel)
  have h := hp.trans_le (range273 x hx).1
  have he : f273 x = orient (vertices x 4) (vertices x 21) (vertices x 3) := by
    simp only [f273, f272, f271, f259, f258, f256, f255, f35, f19, f6, f5, f4, f2, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_22_2 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 4) (vertices x 9) (vertices x 3) := by
  have hp : (0 : ℝ) < (b330.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b330.lo by decide +kernel)
  have h := hp.trans_le (range330 x hx).1
  have he : f330 x = orient (vertices x 4) (vertices x 9) (vertices x 3) := by
    simp only [f330, f329, f328, f282, f281, f280, f272, f271, f259, f258, f256, f255, f243, f242, f35, f19, f6, f5, f4, f3, f2, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_22_3 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 9) (vertices x 21) (vertices x 3) := by
  have hp : (0 : ℝ) < (b287.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b287.lo by decide +kernel)
  have h := hp.trans_le (range287 x hx).1
  have he : f287 x = orient (vertices x 9) (vertices x 21) (vertices x 3) := by
    simp only [f287, f281, f280, f35, f6, f3, f2]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_23_0 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 2) (vertices x 3) (vertices x 21) := by
  have hp : (0 : ℝ) < (b321.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b321.lo by decide +kernel)
  have h := hp.trans_le (range321 x hx).1
  have he : f321 x = orient (vertices x 2) (vertices x 3) (vertices x 21) := by
    simp only [f321, f320, f319, f318, f309, f308, f272, f259, f258, f256, f255, f146, f88, f35, f6, f5, f4, f2, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_23_1 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 2) (vertices x 21) (vertices x 11) := by
  have hp : (0 : ℝ) < (b254.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b254.lo by decide +kernel)
  have h := hp.trans_le (range254 x hx).1
  have he : f254 x = orient (vertices x 2) (vertices x 21) (vertices x 11) := by
    simp only [f254, f253, f252, f248, f247, f243, f242, f146, f6, f5, f3, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_23_2 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 2) (vertices x 3) (vertices x 11) := by
  have hp : (0 : ℝ) < (b333.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b333.lo by decide +kernel)
  have h := hp.trans_le (range333 x hx).1
  have he : f333 x = orient (vertices x 2) (vertices x 3) (vertices x 11) := by
    simp only [f333, f332, f331, f319, f318, f309, f308, f284, f283, f282, f281, f280, f272, f259, f258, f256, f255, f253, f252, f248, f247, f243, f242, f146, f88, f35, f19, f6, f5, f4, f3, f2, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_23_3 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 3) (vertices x 21) (vertices x 11) := by
  have hp : (0 : ℝ) < (b287.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b287.lo by decide +kernel)
  have h := hp.trans_le (range287 x hx).1
  have he : f287 x = orient (vertices x 3) (vertices x 21) (vertices x 11) := by
    simp only [f287, f281, f280, f35, f6, f3, f2]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_24_0 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 9) (vertices x 4) (vertices x 16) := by
  have hp : (0 : ℝ) < (b245.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b245.lo by decide +kernel)
  have h := hp.trans_le (range245 x hx).1
  have he : f245 x = orient (vertices x 9) (vertices x 4) (vertices x 16) := by
    simp only [f245, f244, f243, f242, f105, f71, f5, f3, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_24_1 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 9) (vertices x 16) (vertices x 5) := by
  have hp : (0 : ℝ) < (b245.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b245.lo by decide +kernel)
  have h := hp.trans_le (range245 x hx).1
  have he : f245 x = orient (vertices x 9) (vertices x 16) (vertices x 5) := by
    simp only [f245, f244, f243, f242, f105, f71, f5, f3, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_24_2 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 9) (vertices x 4) (vertices x 5) := by
  have hp : (0 : ℝ) < (b336.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b336.lo by decide +kernel)
  have h := hp.trans_le (range336 x hx).1
  have he : f336 x = orient (vertices x 9) (vertices x 4) (vertices x 5) := by
    simp only [f336, f335, f334, f292, f291, f290, f243, f242, f228, f219, f5, f4, f3, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_24_3 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 4) (vertices x 16) (vertices x 5) := by
  have hp : (0 : ℝ) < (b339.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b339.lo by decide +kernel)
  have h := hp.trans_le (range339 x hx).1
  have he : f339 x = orient (vertices x 4) (vertices x 16) (vertices x 5) := by
    simp only [f339, f338, f337, f292, f291, f290, f228, f219, f105, f5, f4, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_25_0 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 17) (vertices x 6) (vertices x 21) := by
  have hp : (0 : ℝ) < (b74.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b74.lo by decide +kernel)
  have h := hp.trans_le (range74 x hx).1
  have he : f74 x = orient (vertices x 17) (vertices x 6) (vertices x 21) := by
    simp only [f74, f73, f72, f71, f67, f66, f65, f60, f59, f58, f57, f56, f55, f35, f19, f6, f5, f4, f2]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_25_1 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 17) (vertices x 21) (vertices x 5) := by
  have hp : (0 : ℝ) < (b226.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b226.lo by decide +kernel)
  have h := hp.trans_le (range226 x hx).1
  have he : f226 x = orient (vertices x 17) (vertices x 21) (vertices x 5) := by
    simp only [f226, f125, f124, f116, f111, f110, f105, f5, f4, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h
end
end DiskCovering.N12.Upper.GeometrySigns.GeometryBounds
