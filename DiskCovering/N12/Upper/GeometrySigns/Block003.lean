module

public import DiskCovering.N12.Upper.Input
public import DiskCovering.N12.Upper.GeometryRanges.Block007

@[expose] public section

set_option maxHeartbeats 1000000

namespace DiskCovering.N12.Upper.GeometrySigns.GeometryBounds
open GeometryRanges.GeometryBounds (range299 range330 range333 range336 range347 range413 range425 range432 range442 range453 range458 range460 range461 range463)
open Root (Params RootBox activeWitnesses anchors centersAt)
open DiskCovering.N12.Upper.GeometryBounds (b299 b330 b333 b336 b347 b413 b425 b432 b442 b453 b458 b460 b461 b463 f0 f1 f105 f107 f116 f146 f19 f2 f219 f228 f242 f243 f247 f248 f252 f253 f255 f256 f258 f259 f271 f272 f280 f281 f282 f283 f284 f288 f289 f290 f291 f292 f293 f294 f295 f296 f297 f298 f299 f3 f308 f309 f318 f319 f328 f329 f330 f331 f332 f333 f334 f335 f336 f344 f345 f346 f347 f35 f352 f354 f363 f366 f367 f368 f369 f370 f371 f372 f373 f374 f375 f376 f387 f389 f390 f391 f397 f398 f399 f4 f400 f401 f402 f403 f404 f405 f406 f407 f408 f409 f410 f411 f412 f413 f414 f415 f416 f417 f418 f419 f420 f421 f422 f423 f424 f425 f426 f427 f428 f429 f430 f431 f432 f433 f434 f435 f436 f437 f438 f439 f440 f441 f442 f443 f444 f445 f446 f447 f448 f449 f450 f451 f452 f453 f454 f455 f456 f457 f458 f459 f460 f461 f462 f463 f5 f6 f71 f88)
open Geometry.Rod (orient)
open Geometry.Basic (cross vsub)
open Exact.Interval
noncomputable section

attribute [local simp] Exact.Certificate.vecCons_eq_fastVecCons Exact.Certificate.fastVecCons

theorem core_3 (x : Params) (hx : RootBox x) :
    0 < orient (centersAt x 1) (centersAt x 2) (centersAt x 11) := by
  have hp : (0 : ℝ) < (b299.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b299.lo by decide +kernel)
  have h := hp.trans_le (range299 x hx).1
  have he : f299 x = orient (centersAt x 1) (centersAt x 2) (centersAt x 11) := by
    simp only [f299, f298, f297, f296, f295, f294, f293, f292, f291, f290, f289, f288, f248, f247, f243, f242, f35, f19, f6, f5, f4, f3, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem core_4 (x : Params) (hx : RootBox x) :
    0 < orient (centersAt x 2) (centersAt x 3) (centersAt x 11) := by
  have hp : (0 : ℝ) < (b333.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b333.lo by decide +kernel)
  have h := hp.trans_le (range333 x hx).1
  have he : f333 x = orient (centersAt x 2) (centersAt x 3) (centersAt x 11) := by
    simp only [f333, f332, f331, f319, f318, f309, f308, f284, f283, f282, f281, f280, f272, f259, f258, f256, f255, f253, f252, f248, f247, f243, f242, f146, f88, f35, f19, f6, f5, f4, f3, f2, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem slack_4_2 (x : Params) (hx : RootBox x) :
    0 < (x 0)^2 - sqDist (coreWitnesses x 4) (centersAt x 2) := by
  have hp : (0 : ℝ) < (b413.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b413.lo by decide +kernel)
  have h := hp.trans_le (range413 x hx).1
  have he : f413 x = (x 0)^2 - sqDist (coreWitnesses x 4) (centersAt x 2) := by
    simp only [f413, f412, f411, f410, f409, f408, f407, f406, f405, f404, f403, f402, f401, f400, f399, f398, f397, f376, f375, f374, f373, f372, f371, f370, f369, f368, f367, f366, f363, f354, f291, f290, f116, f107, f105, f88, f6, f5, f4, f1, f0]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem slack_4_3 (x : Params) (hx : RootBox x) :
    0 < (x 0)^2 - sqDist (coreWitnesses x 4) (centersAt x 3) := by
  have hp : (0 : ℝ) < (b425.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b425.lo by decide +kernel)
  have h := hp.trans_le (range425 x hx).1
  have he : f425 x = (x 0)^2 - sqDist (coreWitnesses x 4) (centersAt x 3) := by
    simp only [f425, f424, f423, f422, f421, f420, f419, f418, f417, f416, f415, f414, f400, f398, f397, f354, f352, f88, f6, f2, f0]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem slack_4_11 (x : Params) (hx : RootBox x) :
    0 < (x 0)^2 - sqDist (coreWitnesses x 4) (centersAt x 11) := by
  have hp : (0 : ℝ) < (b432.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b432.lo by decide +kernel)
  have h := hp.trans_le (range432 x hx).1
  have he : f432 x = (x 0)^2 - sqDist (coreWitnesses x 4) (centersAt x 11) := by
    simp only [f432, f431, f430, f429, f428, f427, f426, f402, f398, f397, f391, f390, f389, f387, f354, f345, f344, f88, f6, f3, f0]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem core_5 (x : Params) (hx : RootBox x) :
    0 < orient (centersAt x 3) (centersAt x 4) (centersAt x 9) := by
  have hp : (0 : ℝ) < (b330.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b330.lo by decide +kernel)
  have h := hp.trans_le (range330 x hx).1
  have he : f330 x = orient (centersAt x 3) (centersAt x 4) (centersAt x 9) := by
    simp only [f330, f329, f328, f282, f281, f280, f272, f271, f259, f258, f256, f255, f243, f242, f35, f19, f6, f5, f4, f3, f2, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem slack_5_3 (x : Params) (hx : RootBox x) :
    0 < (x 0)^2 - sqDist (coreWitnesses x 5) (centersAt x 3) := by
  have hp : (0 : ℝ) < (b442.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b442.lo by decide +kernel)
  have h := hp.trans_le (range442 x hx).1
  have he : f442 x = (x 0)^2 - sqDist (coreWitnesses x 5) (centersAt x 3) := by
    simp only [f442, f441, f440, f439, f438, f437, f436, f435, f434, f433, f420, f419, f418, f417, f415, f354, f352, f88, f6, f2, f0]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem slack_5_4 (x : Params) (hx : RootBox x) :
    0 < (x 0)^2 - sqDist (coreWitnesses x 5) (centersAt x 4) := by
  have hp : (0 : ℝ) < (b453.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b453.lo by decide +kernel)
  have h := hp.trans_le (range453 x hx).1
  have he : f453 x = (x 0)^2 - sqDist (coreWitnesses x 5) (centersAt x 4) := by
    simp only [f453, f452, f451, f450, f449, f448, f447, f446, f445, f444, f443, f433, f372, f367, f366, f354, f291, f290, f116, f105, f71, f5, f4, f1, f0]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem slack_5_9 (x : Params) (hx : RootBox x) :
    0 < (x 0)^2 - sqDist (coreWitnesses x 5) (centersAt x 9) := by
  have hp : (0 : ℝ) < (b458.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b458.lo by decide +kernel)
  have h := hp.trans_le (range458 x hx).1
  have he : f458 x = (x 0)^2 - sqDist (coreWitnesses x 5) (centersAt x 9) := by
    simp only [f458, f457, f456, f455, f454, f445, f433, f354, f344, f71, f3, f0]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem core_6 (x : Params) (hx : RootBox x) :
    0 < orient (centersAt x 3) (centersAt x 9) (centersAt x 11) := by
  have hp : (0 : ℝ) < (b347.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b347.lo by decide +kernel)
  have h := hp.trans_le (range347 x hx).1
  have he : f347 x = orient (centersAt x 3) (centersAt x 9) (centersAt x 11) := by
    simp only [f347, f346, f345, f344, f281, f280, f19, f6, f3, f2]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem core_7 (x : Params) (hx : RootBox x) :
    0 < orient (centersAt x 4) (centersAt x 5) (centersAt x 9) := by
  have hp : (0 : ℝ) < (b336.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b336.lo by decide +kernel)
  have h := hp.trans_le (range336 x hx).1
  have he : f336 x = orient (centersAt x 4) (centersAt x 5) (centersAt x 9) := by
    simp only [f336, f335, f334, f292, f291, f290, f243, f242, f228, f219, f5, f4, f3, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem core_8 (x : Params) (hx : RootBox x) :
    0 < orient (centersAt x 5) (centersAt x 6) (centersAt x 9) := by
  have hp : (0 : ℝ) < (b330.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b330.lo by decide +kernel)
  have h := hp.trans_le (range330 x hx).1
  have he : f330 x = orient (centersAt x 5) (centersAt x 6) (centersAt x 9) := by
    simp only [f330, f329, f328, f282, f281, f280, f272, f271, f259, f258, f256, f255, f243, f242, f35, f19, f6, f5, f4, f3, f2, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem slack_8_5 (x : Params) (hx : RootBox x) :
    0 < (x 0)^2 - sqDist (coreWitnesses x 8) (centersAt x 5) := by
  have hp : (0 : ℝ) < (b453.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b453.lo by decide +kernel)
  have h := hp.trans_le (range453 x hx).1
  have he : f453 x = (x 0)^2 - sqDist (coreWitnesses x 8) (centersAt x 5) := by
    simp only [f453, f452, f451, f450, f449, f448, f447, f446, f445, f444, f443, f433, f372, f367, f366, f354, f291, f290, f116, f105, f71, f5, f4, f1, f0]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem slack_8_6 (x : Params) (hx : RootBox x) :
    0 < (x 0)^2 - sqDist (coreWitnesses x 8) (centersAt x 6) := by
  have hp : (0 : ℝ) < (b442.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b442.lo by decide +kernel)
  have h := hp.trans_le (range442 x hx).1
  have he : f442 x = (x 0)^2 - sqDist (coreWitnesses x 8) (centersAt x 6) := by
    simp only [f442, f441, f440, f439, f438, f437, f436, f435, f434, f433, f420, f419, f418, f417, f415, f354, f352, f88, f6, f2, f0]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem slack_8_9 (x : Params) (hx : RootBox x) :
    0 < (x 0)^2 - sqDist (coreWitnesses x 8) (centersAt x 9) := by
  have hp : (0 : ℝ) < (b458.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b458.lo by decide +kernel)
  have h := hp.trans_le (range458 x hx).1
  have he : f458 x = (x 0)^2 - sqDist (coreWitnesses x 8) (centersAt x 9) := by
    simp only [f458, f457, f456, f455, f454, f445, f433, f354, f344, f71, f3, f0]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem core_9 (x : Params) (hx : RootBox x) :
    0 < orient (centersAt x 6) (centersAt x 7) (centersAt x 10) := by
  have hp : (0 : ℝ) < (b333.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b333.lo by decide +kernel)
  have h := hp.trans_le (range333 x hx).1
  have he : f333 x = orient (centersAt x 6) (centersAt x 7) (centersAt x 10) := by
    simp only [f333, f332, f331, f319, f318, f309, f308, f284, f283, f282, f281, f280, f272, f259, f258, f256, f255, f253, f252, f248, f247, f243, f242, f146, f88, f35, f19, f6, f5, f4, f3, f2, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem slack_9_6 (x : Params) (hx : RootBox x) :
    0 < (x 0)^2 - sqDist (coreWitnesses x 9) (centersAt x 6) := by
  have hp : (0 : ℝ) < (b425.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b425.lo by decide +kernel)
  have h := hp.trans_le (range425 x hx).1
  have he : f425 x = (x 0)^2 - sqDist (coreWitnesses x 9) (centersAt x 6) := by
    simp only [f425, f424, f423, f422, f421, f420, f419, f418, f417, f416, f415, f414, f400, f398, f397, f354, f352, f88, f6, f2, f0]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem slack_9_7 (x : Params) (hx : RootBox x) :
    0 < (x 0)^2 - sqDist (coreWitnesses x 9) (centersAt x 7) := by
  have hp : (0 : ℝ) < (b413.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b413.lo by decide +kernel)
  have h := hp.trans_le (range413 x hx).1
  have he : f413 x = (x 0)^2 - sqDist (coreWitnesses x 9) (centersAt x 7) := by
    simp only [f413, f412, f411, f410, f409, f408, f407, f406, f405, f404, f403, f402, f401, f400, f399, f398, f397, f376, f375, f374, f373, f372, f371, f370, f369, f368, f367, f366, f363, f354, f291, f290, f116, f107, f105, f88, f6, f5, f4, f1, f0]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem slack_9_10 (x : Params) (hx : RootBox x) :
    0 < (x 0)^2 - sqDist (coreWitnesses x 9) (centersAt x 10) := by
  have hp : (0 : ℝ) < (b432.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b432.lo by decide +kernel)
  have h := hp.trans_le (range432 x hx).1
  have he : f432 x = (x 0)^2 - sqDist (coreWitnesses x 9) (centersAt x 10) := by
    simp only [f432, f431, f430, f429, f428, f427, f426, f402, f398, f397, f391, f390, f389, f387, f354, f345, f344, f88, f6, f3, f0]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem core_10 (x : Params) (hx : RootBox x) :
    0 < orient (centersAt x 6) (centersAt x 10) (centersAt x 9) := by
  have hp : (0 : ℝ) < (b347.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b347.lo by decide +kernel)
  have h := hp.trans_le (range347 x hx).1
  have he : f347 x = orient (centersAt x 6) (centersAt x 10) (centersAt x 9) := by
    simp only [f347, f346, f345, f344, f281, f280, f19, f6, f3, f2]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem core_11 (x : Params) (hx : RootBox x) :
    0 < orient (centersAt x 7) (centersAt x 8) (centersAt x 10) := by
  have hp : (0 : ℝ) < (b299.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b299.lo by decide +kernel)
  have h := hp.trans_le (range299 x hx).1
  have he : f299 x = orient (centersAt x 7) (centersAt x 8) (centersAt x 10) := by
    simp only [f299, f298, f297, f296, f295, f294, f293, f292, f291, f290, f289, f288, f248, f247, f243, f242, f35, f19, f6, f5, f4, f3, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem core_12 (x : Params) (hx : RootBox x) :
    0 < orient (centersAt x 9) (centersAt x 10) (centersAt x 11) := by
  have hp : (0 : ℝ) < (b460.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b460.lo by decide +kernel)
  have h := hp.trans_le (range460 x hx).1
  have he : f460 x = orient (centersAt x 9) (centersAt x 10) (centersAt x 11) := by
    simp only [f460, f459, f345, f344, f6, f3]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem slack_12_9 (x : Params) (hx : RootBox x) :
    0 < (x 0)^2 - sqDist (coreWitnesses x 12) (centersAt x 9) := by
  have hp : (0 : ℝ) < (b461.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b461.lo by decide +kernel)
  have h := hp.trans_le (range461 x hx).1
  have he : f461 x = (x 0)^2 - sqDist (coreWitnesses x 12) (centersAt x 9) := by
    simp only [f461, f455, f354, f344, f71, f3, f0]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem slack_12_10 (x : Params) (hx : RootBox x) :
    0 < (x 0)^2 - sqDist (coreWitnesses x 12) (centersAt x 10) := by
  have hp : (0 : ℝ) < (b463.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b463.lo by decide +kernel)
  have h := hp.trans_le (range463 x hx).1
  have he : f463 x = (x 0)^2 - sqDist (coreWitnesses x 12) (centersAt x 10) := by
    simp only [f463, f462, f391, f390, f389, f354, f345, f344, f88, f6, f3, f0]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem slack_12_11 (x : Params) (hx : RootBox x) :
    0 < (x 0)^2 - sqDist (coreWitnesses x 12) (centersAt x 11) := by
  have hp : (0 : ℝ) < (b463.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b463.lo by decide +kernel)
  have h := hp.trans_le (range463 x hx).1
  have he : f463 x = (x 0)^2 - sqDist (coreWitnesses x 12) (centersAt x 11) := by
    simp only [f463, f462, f391, f390, f389, f354, f345, f344, f88, f6, f3, f0]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h
end
end DiskCovering.N12.Upper.GeometrySigns.GeometryBounds
