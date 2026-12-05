module

public import DiskCovering.N27.Upper.CoordinateBindings

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace DiskCovering.N27.Upper.Circuit
open scoped DiskCovering.ArithmeticDAG


noncomputable section
open Configuration Chart

theorem center0_binding (z : Root.Vector) : (u95 z,u99 z) = weightedCenters z 0 := by
  simp only [weightedCenters, 
    Matrix.cons_val]
  simp only [← coordinate_a z, ← coordinate_b z]
  ext <;> simp only [u99, u98, u97, u96, u95, u94, u93, u92, u91, u10,
    Rat.cast_one, Rat.cast_zero, zero_mul, one_mul, zero_add, add_zero]

theorem center0_x (z : Root.Vector) : u95 z = (weightedCenters z 0).1 := congrArg Prod.fst (center0_binding z)
theorem center0_y (z : Root.Vector) : u99 z = (weightedCenters z 0).2 := congrArg Prod.snd (center0_binding z)

theorem center1_binding (z : Root.Vector) : (u95 z,u117 z) = weightedCenters z 1 := by
  simp only [weightedCenters, 
    Matrix.cons_val]
  simp only [← coordinate_a z, ← coordinate_b z]
  ext <;> simp only [u117, u116, u115, u97, u96, u95, u94, u93, u92, u91, u10,
    Rat.cast_one, Rat.cast_zero, Rat.cast_neg, zero_mul, one_mul, zero_add, add_zero]

theorem center1_x (z : Root.Vector) : u95 z = (weightedCenters z 1).1 := congrArg Prod.fst (center1_binding z)
theorem center1_y (z : Root.Vector) : u117 z = (weightedCenters z 1).2 := congrArg Prod.snd (center1_binding z)

theorem center2_binding (z : Root.Vector) : (u124 z,u128 z) = weightedCenters z 2 := by
  simp only [weightedCenters, 
    Matrix.cons_val]
  simp only [← coordinate_c z, ← coordinate_d z]
  ext <;> simp only [u128, u127, u126, u125, u124, u123, u122, u121, u91, u10,
    Rat.cast_one, Rat.cast_zero, zero_mul, one_mul, zero_add, add_zero]

theorem center2_x (z : Root.Vector) : u124 z = (weightedCenters z 2).1 := congrArg Prod.fst (center2_binding z)
theorem center2_y (z : Root.Vector) : u128 z = (weightedCenters z 2).2 := congrArg Prod.snd (center2_binding z)

theorem center3_binding (z : Root.Vector) : (u162 z,u163 z) = weightedCenters z 3 := by
  simp only [weightedCenters, 
    Matrix.cons_val]
  simp only [← coordinate_e z]
  ext <;> simp only [u163, u162, u161, u159, u154, u153, u111, u100, u91,
    Rat.cast_zero, div_eq_mul_inv, mul_zero, zero_add, add_zero] <;> ring

theorem center3_x (z : Root.Vector) : u162 z = (weightedCenters z 3).1 := congrArg Prod.fst (center3_binding z)
theorem center3_y (z : Root.Vector) : u163 z = (weightedCenters z 3).2 := congrArg Prod.snd (center3_binding z)

theorem center4_binding (z : Root.Vector) : (u138 z,u143 z) = weightedCenters z 4 := by
  simp only [weightedCenters, 
    Matrix.cons_val]
  simp only [← coordinate_c z, ← coordinate_d z]
  ext <;> simp only [u143, u142, u138, u137, u134, u133, u130, u129, u111, u106, u100, u91,
    Rat.cast_zero, div_eq_mul_inv, one_mul, zero_add] <;> ring

theorem center4_x (z : Root.Vector) : u138 z = (weightedCenters z 4).1 := congrArg Prod.fst (center4_binding z)
theorem center4_y (z : Root.Vector) : u143 z = (weightedCenters z 4).2 := congrArg Prod.snd (center4_binding z)

theorem center5_binding (z : Root.Vector) : (u105 z,u110 z) = weightedCenters z 5 := by
  simp only [weightedCenters, 
    Matrix.cons_val]
  simp only [← coordinate_a z, ← coordinate_b z]
  ext <;> simp only [u110, u109, u108, u107, u106, u105, u104, u103, u102, u101, u100, u91,
    Rat.cast_zero, div_eq_mul_inv, one_mul, zero_add] <;> ring

theorem center5_x (z : Root.Vector) : u105 z = (weightedCenters z 5).1 := congrArg Prod.fst (center5_binding z)
theorem center5_y (z : Root.Vector) : u110 z = (weightedCenters z 5).2 := congrArg Prod.snd (center5_binding z)

theorem center6_binding (z : Root.Vector) : (u113 z,u119 z) = weightedCenters z 6 := by
  simp only [weightedCenters, 
    Matrix.cons_val]
  simp only [← coordinate_a z, ← coordinate_b z]
  ext <;> simp only [u119, u118, u113, u112, u111, u108, u107, u106, u102, u101, u100, u91,
    Rat.cast_zero, div_eq_mul_inv, one_mul, zero_add] <;> ring

theorem center6_x (z : Root.Vector) : u113 z = (weightedCenters z 6).1 := congrArg Prod.fst (center6_binding z)
theorem center6_y (z : Root.Vector) : u119 z = (weightedCenters z 6).2 := congrArg Prod.snd (center6_binding z)

theorem center7_binding (z : Root.Vector) : (u132 z,u136 z) = weightedCenters z 7 := by
  simp only [weightedCenters, 
    Matrix.cons_val]
  simp only [← coordinate_c z, ← coordinate_d z]
  ext <;> simp only [u136, u135, u134, u133, u132, u131, u130, u129, u106, u103, u100, u91,
    Rat.cast_zero, div_eq_mul_inv, one_mul, zero_add] <;> ring

theorem center7_x (z : Root.Vector) : u132 z = (weightedCenters z 7).1 := congrArg Prod.fst (center7_binding z)
theorem center7_y (z : Root.Vector) : u136 z = (weightedCenters z 7).2 := congrArg Prod.snd (center7_binding z)

theorem center8_binding (z : Root.Vector) : (u148 z,u152 z) = weightedCenters z 8 := by
  simp only [weightedCenters, 
    Matrix.cons_val]
  simp only [← coordinate_e z]
  ext <;> simp only [u152, u151, u150, u149, u148, u147, u146, u145, u91, u10,
    Rat.cast_one, Rat.cast_zero, zero_mul, mul_zero, one_mul, zero_add, add_zero]

theorem center8_x (z : Root.Vector) : u148 z = (weightedCenters z 8).1 := congrArg Prod.fst (center8_binding z)
theorem center8_y (z : Root.Vector) : u152 z = (weightedCenters z 8).2 := congrArg Prod.snd (center8_binding z)

theorem center9_binding (z : Root.Vector) : (u132 z,u144 z) = weightedCenters z 9 := by
  simp only [weightedCenters, 
    Matrix.cons_val]
  simp only [← coordinate_c z, ← coordinate_d z]
  ext <;> simp only [u144, u142, u132, u131, u130, u129, u106, u103, u100, u91,
    Rat.cast_zero, div_eq_mul_inv, one_mul, zero_add] <;> ring

theorem center9_x (z : Root.Vector) : u132 z = (weightedCenters z 9).1 := congrArg Prod.fst (center9_binding z)
theorem center9_y (z : Root.Vector) : u144 z = (weightedCenters z 9).2 := congrArg Prod.snd (center9_binding z)

theorem center10_binding (z : Root.Vector) : (u113 z,u114 z) = weightedCenters z 10 := by
  simp only [weightedCenters, 
    Matrix.cons_val]
  simp only [← coordinate_a z, ← coordinate_b z]
  ext <;> simp only [u114, u113, u112, u111, u109, u102, u101, u100, u91,
    Rat.cast_zero, div_eq_mul_inv, zero_add] <;> ring

theorem center10_x (z : Root.Vector) : u113 z = (weightedCenters z 10).1 := congrArg Prod.fst (center10_binding z)
theorem center10_y (z : Root.Vector) : u114 z = (weightedCenters z 10).2 := congrArg Prod.snd (center10_binding z)

theorem center11_binding (z : Root.Vector) : (u105 z,u120 z) = weightedCenters z 11 := by
  simp only [weightedCenters, 
    Matrix.cons_val]
  simp only [← coordinate_a z, ← coordinate_b z]
  ext <;> simp only [u120, u118, u106, u105, u104, u103, u102, u101, u100, u91,
    Rat.cast_zero, div_eq_mul_inv, one_mul, zero_add] <;> ring

theorem center11_x (z : Root.Vector) : u105 z = (weightedCenters z 11).1 := congrArg Prod.fst (center11_binding z)
theorem center11_y (z : Root.Vector) : u120 z = (weightedCenters z 11).2 := congrArg Prod.snd (center11_binding z)

theorem center12_binding (z : Root.Vector) : (u138 z,u139 z) = weightedCenters z 12 := by
  simp only [weightedCenters, 
    Matrix.cons_val]
  simp only [← coordinate_c z, ← coordinate_d z]
  ext <;> simp only [u139, u138, u137, u135, u130, u129, u111, u100, u91,
    Rat.cast_zero, div_eq_mul_inv, zero_add] <;> ring

theorem center12_x (z : Root.Vector) : u138 z = (weightedCenters z 12).1 := congrArg Prod.fst (center12_binding z)
theorem center12_y (z : Root.Vector) : u139 z = (weightedCenters z 12).2 := congrArg Prod.snd (center12_binding z)

theorem center13_binding (z : Root.Vector) : (u156 z,u160 z) = weightedCenters z 13 := by
  simp only [weightedCenters, 
    Matrix.cons_val]
  simp only [← coordinate_e z]
  ext <;> simp only [u160, u159, u158, u157, u156, u155, u154, u153, u106, u103, u100, u91,
    Rat.cast_zero, div_eq_mul_inv, mul_zero, one_mul, zero_add, add_zero] <;> ring

theorem center13_x (z : Root.Vector) : u156 z = (weightedCenters z 13).1 := congrArg Prod.fst (center13_binding z)
theorem center13_y (z : Root.Vector) : u160 z = (weightedCenters z 13).2 := congrArg Prod.snd (center13_binding z)

theorem center14_binding (z : Root.Vector) : (u124 z,u141 z) = weightedCenters z 14 := by
  simp only [weightedCenters, 
    Matrix.cons_val]
  simp only [← coordinate_c z, ← coordinate_d z]
  ext <;> simp only [u141, u140, u126, u125, u124, u123, u122, u121, u115, u91, u10,
    Rat.cast_one, Rat.cast_zero, Rat.cast_neg, zero_mul, one_mul, zero_add, add_zero]

theorem center14_x (z : Root.Vector) : u124 z = (weightedCenters z 14).1 := congrArg Prod.fst (center14_binding z)
theorem center14_y (z : Root.Vector) : u141 z = (weightedCenters z 14).2 := congrArg Prod.snd (center14_binding z)

theorem center15_binding (z : Root.Vector) : (u172 z,u175 z) = weightedCenters z 15 := by
  simp only [weightedCenters, 
    Matrix.cons_val]
  simp only [← coordinate_f z]
  ext <;> simp only [u175, u174, u173, u172, u171, u170, u159, u155, u106, u103, u100, u91,
    Rat.cast_zero, div_eq_mul_inv, mul_zero, one_mul, zero_add, add_zero] <;> ring

theorem center15_x (z : Root.Vector) : u172 z = (weightedCenters z 15).1 := congrArg Prod.fst (center15_binding z)
theorem center15_y (z : Root.Vector) : u175 z = (weightedCenters z 15).2 := congrArg Prod.snd (center15_binding z)

theorem center16_binding (z : Root.Vector) : (u176 z,u177 z) = weightedCenters z 16 := by
  simp only [weightedCenters, 
    Matrix.cons_val]
  simp only [← coordinate_f z]
  ext <;> simp only [u177, u176, u171, u170, u161, u159, u111, u100, u91,
    Rat.cast_zero, div_eq_mul_inv, mul_zero, zero_add, add_zero] <;> ring

theorem center16_x (z : Root.Vector) : u176 z = (weightedCenters z 16).1 := congrArg Prod.fst (center16_binding z)
theorem center16_y (z : Root.Vector) : u177 z = (weightedCenters z 16).2 := congrArg Prod.snd (center16_binding z)

theorem center17_binding (z : Root.Vector) : (u166 z,u169 z) = weightedCenters z 17 := by
  simp only [weightedCenters, 
    Matrix.cons_val]
  simp only [← coordinate_f z]
  ext <;> simp only [u169, u168, u167, u166, u165, u164, u151, u147, u91, u10,
    Rat.cast_one, Rat.cast_zero, zero_mul, mul_zero, one_mul, zero_add, add_zero]

theorem center17_x (z : Root.Vector) : u166 z = (weightedCenters z 17).1 := congrArg Prod.fst (center17_binding z)
theorem center17_y (z : Root.Vector) : u169 z = (weightedCenters z 17).2 := congrArg Prod.snd (center17_binding z)

theorem center18_binding (z : Root.Vector) : (u181 z,u185 z) = weightedCenters z 18 := by
  simp only [weightedCenters, 
    Matrix.cons_val]
  simp only [← coordinate_g z, ← coordinate_h z]
  ext <;> simp only [u185, u184, u183, u182, u181, u180, u179, u178, u91, u10,
    Rat.cast_one, Rat.cast_zero, zero_mul, one_mul, zero_add, add_zero]

theorem center18_x (z : Root.Vector) : u181 z = (weightedCenters z 18).1 := congrArg Prod.fst (center18_binding z)
theorem center18_y (z : Root.Vector) : u185 z = (weightedCenters z 18).2 := congrArg Prod.snd (center18_binding z)

theorem center19_binding (z : Root.Vector) : (u204 z,u207 z) = weightedCenters z 19 := by
  simp only [weightedCenters, 
    Matrix.cons_val]
  simp only [← coordinate_j z]
  ext <;> simp only [u207, u206, u205, u204, u203, u202, u151, u147, u91, u10,
    Rat.cast_one, Rat.cast_zero, zero_mul, mul_zero, one_mul, zero_add, add_zero]

theorem center19_x (z : Root.Vector) : u204 z = (weightedCenters z 19).1 := congrArg Prod.fst (center19_binding z)
theorem center19_y (z : Root.Vector) : u207 z = (weightedCenters z 19).2 := congrArg Prod.snd (center19_binding z)

theorem center20_binding (z : Root.Vector) : (u181 z,u198 z) = weightedCenters z 20 := by
  simp only [weightedCenters, 
    Matrix.cons_val]
  simp only [← coordinate_g z, ← coordinate_h z]
  ext <;> simp only [u198, u197, u183, u182, u181, u180, u179, u178, u115, u91, u10,
    Rat.cast_one, Rat.cast_zero, Rat.cast_neg, zero_mul, one_mul, zero_add, add_zero]

theorem center20_x (z : Root.Vector) : u181 z = (weightedCenters z 20).1 := congrArg Prod.fst (center20_binding z)
theorem center20_y (z : Root.Vector) : u198 z = (weightedCenters z 20).2 := congrArg Prod.snd (center20_binding z)

theorem center21_binding (z : Root.Vector) : (u189 z,u193 z) = weightedCenters z 21 := by
  simp only [weightedCenters, 
    Matrix.cons_val]
  simp only [← coordinate_g z, ← coordinate_h z]
  ext <;> simp only [u193, u192, u191, u190, u189, u188, u187, u186, u106, u103, u100, u91,
    Rat.cast_zero, div_eq_mul_inv, one_mul, zero_add] <;> ring

theorem center21_x (z : Root.Vector) : u189 z = (weightedCenters z 21).1 := congrArg Prod.fst (center21_binding z)
theorem center21_y (z : Root.Vector) : u193 z = (weightedCenters z 21).2 := congrArg Prod.snd (center21_binding z)

theorem center22_binding (z : Root.Vector) : (u210 z,u213 z) = weightedCenters z 22 := by
  simp only [weightedCenters, 
    Matrix.cons_val]
  simp only [← coordinate_j z]
  ext <;> simp only [u213, u212, u211, u210, u209, u208, u159, u155, u106, u103, u100, u91,
    Rat.cast_zero, div_eq_mul_inv, mul_zero, one_mul, zero_add, add_zero] <;> ring

theorem center22_x (z : Root.Vector) : u210 z = (weightedCenters z 22).1 := congrArg Prod.fst (center22_binding z)
theorem center22_y (z : Root.Vector) : u213 z = (weightedCenters z 22).2 := congrArg Prod.snd (center22_binding z)

theorem center23_binding (z : Root.Vector) : (u195 z,u200 z) = weightedCenters z 23 := by
  simp only [weightedCenters, 
    Matrix.cons_val]
  simp only [← coordinate_g z, ← coordinate_h z]
  ext <;> simp only [u200, u199, u195, u194, u191, u190, u187, u186, u111, u106, u100, u91,
    Rat.cast_zero, div_eq_mul_inv, one_mul, zero_add] <;> ring

theorem center23_x (z : Root.Vector) : u195 z = (weightedCenters z 23).1 := congrArg Prod.fst (center23_binding z)
theorem center23_y (z : Root.Vector) : u200 z = (weightedCenters z 23).2 := congrArg Prod.snd (center23_binding z)

theorem center24_binding (z : Root.Vector) : (u195 z,u196 z) = weightedCenters z 24 := by
  simp only [weightedCenters, 
    Matrix.cons_val]
  simp only [← coordinate_g z, ← coordinate_h z]
  ext <;> simp only [u196, u195, u194, u192, u187, u186, u111, u100, u91,
    Rat.cast_zero, div_eq_mul_inv, zero_add] <;> ring

theorem center24_x (z : Root.Vector) : u195 z = (weightedCenters z 24).1 := congrArg Prod.fst (center24_binding z)
theorem center24_y (z : Root.Vector) : u196 z = (weightedCenters z 24).2 := congrArg Prod.snd (center24_binding z)

theorem center25_binding (z : Root.Vector) : (u214 z,u215 z) = weightedCenters z 25 := by
  simp only [weightedCenters, 
    Matrix.cons_val]
  simp only [← coordinate_j z]
  ext <;> simp only [u215, u214, u209, u208, u161, u159, u111, u100, u91,
    Rat.cast_zero, div_eq_mul_inv, mul_zero, zero_add, add_zero] <;> ring

theorem center25_x (z : Root.Vector) : u214 z = (weightedCenters z 25).1 := congrArg Prod.fst (center25_binding z)
theorem center25_y (z : Root.Vector) : u215 z = (weightedCenters z 25).2 := congrArg Prod.snd (center25_binding z)

theorem center26_binding (z : Root.Vector) : (u189 z,u201 z) = weightedCenters z 26 := by
  simp only [weightedCenters, 
    Matrix.cons_val]
  simp only [← coordinate_g z, ← coordinate_h z]
  ext <;> simp only [u201, u199, u189, u188, u187, u186, u106, u103, u100, u91,
    Rat.cast_zero, div_eq_mul_inv, one_mul, zero_add] <;> ring

theorem center26_x (z : Root.Vector) : u189 z = (weightedCenters z 26).1 := congrArg Prod.fst (center26_binding z)
theorem center26_y (z : Root.Vector) : u201 z = (weightedCenters z 26).2 := congrArg Prod.snd (center26_binding z)

theorem anchor0_binding (z : Root.Vector) : (u235 z,u238 z) = weightedAnchors z 0 := by
  simp only [weightedAnchors, anchorSeed, act,
    Matrix.cons_val]
  ext <;> simp only [u238, u237, u236, u235, u234, u233, u151, u147, u91, u10,
    Rat.cast_one, Rat.cast_zero, mul_zero, mul_one, zero_add, add_zero]

theorem anchor0_x (z : Root.Vector) : u235 z = (weightedAnchors z 0).1 := congrArg Prod.fst (anchor0_binding z)
theorem anchor0_y (z : Root.Vector) : u238 z = (weightedAnchors z 0).2 := congrArg Prod.snd (anchor0_binding z)

theorem anchor1_binding (z : Root.Vector) : (u242 z,u246 z) = weightedAnchors z 1 := by
  simp only [weightedAnchors, anchorSeed, act,
    Matrix.cons_val]
  simp only [← q14_binding z]
  ext <;> simp only [u246, u245, u244, u243, u242, u241, u240, u239, u115, u91, u10,
    Rat.cast_one, Rat.cast_zero, Rat.cast_neg, zero_mul, one_mul, zero_add, add_zero]

theorem anchor1_x (z : Root.Vector) : u242 z = (weightedAnchors z 1).1 := congrArg Prod.fst (anchor1_binding z)
theorem anchor1_y (z : Root.Vector) : u246 z = (weightedAnchors z 1).2 := congrArg Prod.snd (anchor1_binding z)

theorem anchor2_binding (z : Root.Vector) : (u250 z,u254 z) = weightedAnchors z 2 := by
  simp only [weightedAnchors, anchorSeed, act,
    Matrix.cons_val]
  simp only [← q2_binding z]
  ext <;> simp only [u254, u253, u252, u251, u250, u249, u248, u247, u91, u10,
    Rat.cast_one, Rat.cast_zero, zero_mul, one_mul, zero_add, add_zero]

theorem anchor2_x (z : Root.Vector) : u250 z = (weightedAnchors z 2).1 := congrArg Prod.fst (anchor2_binding z)
theorem anchor2_y (z : Root.Vector) : u254 z = (weightedAnchors z 2).2 := congrArg Prod.snd (anchor2_binding z)

theorem anchor3_binding (z : Root.Vector) : (u258 z,u262 z) = weightedAnchors z 3 := by
  simp only [weightedAnchors, anchorSeed, act,
    Matrix.cons_val]
  simp only [← q2_binding z]
  ext <;> simp only [u262, u261, u260, u259, u258, u257, u256, u255, u111, u106, u100, u91,
    Rat.cast_zero, div_eq_mul_inv, one_mul, zero_add] <;> ring

theorem anchor3_x (z : Root.Vector) : u258 z = (weightedAnchors z 3).1 := congrArg Prod.fst (anchor3_binding z)
theorem anchor3_y (z : Root.Vector) : u262 z = (weightedAnchors z 3).2 := congrArg Prod.snd (anchor3_binding z)

theorem anchor4_binding (z : Root.Vector) : (u266 z,u270 z) = weightedAnchors z 4 := by
  simp only [weightedAnchors, anchorSeed, act,
    Matrix.cons_val]
  simp only [← q14_binding z]
  ext <;> simp only [u270, u269, u268, u267, u266, u265, u264, u263, u106, u103, u100, u91,
    Rat.cast_zero, div_eq_mul_inv, one_mul, zero_add] <;> ring

theorem anchor4_x (z : Root.Vector) : u266 z = (weightedAnchors z 4).1 := congrArg Prod.fst (anchor4_binding z)
theorem anchor4_y (z : Root.Vector) : u270 z = (weightedAnchors z 4).2 := congrArg Prod.snd (anchor4_binding z)

theorem anchor5_binding (z : Root.Vector) : (u273 z,u276 z) = weightedAnchors z 5 := by
  simp only [weightedAnchors, anchorSeed, act,
    Matrix.cons_val]
  ext <;> simp only [u276, u275, u274, u273, u272, u271, u159, u155, u106, u103, u100, u91, u10,
    Rat.cast_one, Rat.cast_zero, div_eq_mul_inv, mul_zero, one_mul, mul_one, zero_add, add_zero] <;> ring

theorem anchor5_x (z : Root.Vector) : u273 z = (weightedAnchors z 5).1 := congrArg Prod.fst (anchor5_binding z)
theorem anchor5_y (z : Root.Vector) : u276 z = (weightedAnchors z 5).2 := congrArg Prod.snd (anchor5_binding z)

theorem anchor6_binding (z : Root.Vector) : (u278 z,u280 z) = weightedAnchors z 6 := by
  simp only [weightedAnchors, anchorSeed, act,
    Matrix.cons_val]
  simp only [← q14_binding z]
  ext <;> simp only [u280, u279, u278, u277, u268, u267, u264, u263, u111, u106, u100, u91,
    Rat.cast_zero, div_eq_mul_inv, one_mul, zero_add] <;> ring

theorem anchor6_x (z : Root.Vector) : u278 z = (weightedAnchors z 6).1 := congrArg Prod.fst (anchor6_binding z)
theorem anchor6_y (z : Root.Vector) : u280 z = (weightedAnchors z 6).2 := congrArg Prod.snd (anchor6_binding z)

theorem anchor7_binding (z : Root.Vector) : (u282 z,u284 z) = weightedAnchors z 7 := by
  simp only [weightedAnchors, anchorSeed, act,
    Matrix.cons_val]
  simp only [← q2_binding z]
  ext <;> simp only [u284, u283, u282, u281, u260, u259, u256, u255, u106, u103, u100, u91,
    Rat.cast_zero, div_eq_mul_inv, one_mul, zero_add] <;> ring

theorem anchor7_x (z : Root.Vector) : u282 z = (weightedAnchors z 7).1 := congrArg Prod.fst (anchor7_binding z)
theorem anchor7_y (z : Root.Vector) : u284 z = (weightedAnchors z 7).2 := congrArg Prod.snd (anchor7_binding z)

theorem anchor8_binding (z : Root.Vector) : (u282 z,u285 z) = weightedAnchors z 8 := by
  simp only [weightedAnchors, anchorSeed, act,
    Matrix.cons_val]
  simp only [← q2_binding z]
  ext <;> simp only [u285, u282, u281, u261, u256, u255, u106, u103, u100, u91,
    Rat.cast_zero, div_eq_mul_inv, one_mul, zero_add] <;> ring

theorem anchor8_x (z : Root.Vector) : u282 z = (weightedAnchors z 8).1 := congrArg Prod.fst (anchor8_binding z)
theorem anchor8_y (z : Root.Vector) : u285 z = (weightedAnchors z 8).2 := congrArg Prod.snd (anchor8_binding z)

theorem anchor9_binding (z : Root.Vector) : (u278 z,u286 z) = weightedAnchors z 9 := by
  simp only [weightedAnchors, anchorSeed, act,
    Matrix.cons_val]
  simp only [← q14_binding z]
  ext <;> simp only [u286, u278, u277, u269, u264, u263, u111, u100, u91,
    Rat.cast_zero, div_eq_mul_inv, zero_add] <;> ring

theorem anchor9_x (z : Root.Vector) : u278 z = (weightedAnchors z 9).1 := congrArg Prod.fst (anchor9_binding z)
theorem anchor9_y (z : Root.Vector) : u286 z = (weightedAnchors z 9).2 := congrArg Prod.snd (anchor9_binding z)

theorem anchor10_binding (z : Root.Vector) : (u287 z,u288 z) = weightedAnchors z 10 := by
  simp only [weightedAnchors, anchorSeed, act,
    Matrix.cons_val]
  ext <;> simp only [u288, u287, u272, u271, u161, u159, u111, u100, u91, u10,
    Rat.cast_one, Rat.cast_zero, div_eq_mul_inv, mul_zero, mul_one, zero_add, add_zero] <;> ring

theorem anchor10_x (z : Root.Vector) : u287 z = (weightedAnchors z 10).1 := congrArg Prod.fst (anchor10_binding z)
theorem anchor10_y (z : Root.Vector) : u288 z = (weightedAnchors z 10).2 := congrArg Prod.snd (anchor10_binding z)

theorem anchor11_binding (z : Root.Vector) : (u266 z,u289 z) = weightedAnchors z 11 := by
  simp only [weightedAnchors, anchorSeed, act,
    Matrix.cons_val]
  simp only [← q14_binding z]
  ext <;> simp only [u289, u279, u266, u265, u264, u263, u106, u103, u100, u91,
    Rat.cast_zero, div_eq_mul_inv, one_mul, zero_add] <;> ring

theorem anchor11_x (z : Root.Vector) : u266 z = (weightedAnchors z 11).1 := congrArg Prod.fst (anchor11_binding z)
theorem anchor11_y (z : Root.Vector) : u289 z = (weightedAnchors z 11).2 := congrArg Prod.snd (anchor11_binding z)

theorem anchor12_binding (z : Root.Vector) : (u258 z,u290 z) = weightedAnchors z 12 := by
  simp only [weightedAnchors, anchorSeed, act,
    Matrix.cons_val]
  simp only [← q2_binding z]
  ext <;> simp only [u290, u283, u258, u257, u256, u255, u111, u100, u91,
    Rat.cast_zero, div_eq_mul_inv, zero_add] <;> ring

theorem anchor12_x (z : Root.Vector) : u258 z = (weightedAnchors z 12).1 := congrArg Prod.fst (anchor12_binding z)
theorem anchor12_y (z : Root.Vector) : u290 z = (weightedAnchors z 12).2 := congrArg Prod.snd (anchor12_binding z)

theorem anchor13_binding (z : Root.Vector) : (u250 z,u292 z) = weightedAnchors z 13 := by
  simp only [weightedAnchors, anchorSeed, act,
    Matrix.cons_val]
  simp only [← q2_binding z]
  ext <;> simp only [u292, u291, u252, u251, u250, u249, u248, u247, u115, u91, u10,
    Rat.cast_one, Rat.cast_zero, Rat.cast_neg, zero_mul, one_mul, zero_add, add_zero]

theorem anchor13_x (z : Root.Vector) : u250 z = (weightedAnchors z 13).1 := congrArg Prod.fst (anchor13_binding z)
theorem anchor13_y (z : Root.Vector) : u292 z = (weightedAnchors z 13).2 := congrArg Prod.snd (anchor13_binding z)

theorem anchor14_binding (z : Root.Vector) : (u242 z,u294 z) = weightedAnchors z 14 := by
  simp only [weightedAnchors, anchorSeed, act,
    Matrix.cons_val]
  simp only [← q14_binding z]
  ext <;> simp only [u294, u293, u244, u243, u242, u241, u240, u239, u91, u10,
    Rat.cast_one, Rat.cast_zero, zero_mul, one_mul, zero_add, add_zero]

theorem anchor14_x (z : Root.Vector) : u242 z = (weightedAnchors z 14).1 := congrArg Prod.fst (anchor14_binding z)
theorem anchor14_y (z : Root.Vector) : u294 z = (weightedAnchors z 14).2 := congrArg Prod.snd (anchor14_binding z)

theorem witness0_binding (z : Root.Vector) : (u338 z,u347 z) = weightedWitnesses z 0 := by
  simp only [weightedWitnesses, act,
    Matrix.cons_val]
  change (u338 z,u347 z) = circumcenter (weightedCenters z 0) (weightedCenters z 1) (weightedCenters z 19)
  rw [← center0_binding z,← center1_binding z,← center19_binding z]
  ext <;> simp only [u347, u346, u345, u344, u343, u342, u341, u340, u339, u338, u337, u336, u335, u334, u333, u332, u331, u330, u329, u328, u327, u326, u325, u324, u323, u322, u321, u320, u319, u318, u317, u316, u315, u314, u313, u16, u12, circumcenter, Chart.weightedNorm, Chart.weightedDot, Rat.cast_ofNat, div_eq_mul_inv, sub_eq_add_neg, ]

theorem witness0_x (z : Root.Vector) : u338 z = (weightedWitnesses z 0).1 := congrArg Prod.fst (witness0_binding z)
theorem witness0_y (z : Root.Vector) : u347 z = (weightedWitnesses z 0).2 := congrArg Prod.snd (witness0_binding z)

theorem witness1_binding (z : Root.Vector) : (u351 z,u355 z) = weightedWitnesses z 1 := by
  simp only [weightedWitnesses, act,
    Matrix.cons_val]
  simp only [← representative0_binding z, ]
  ext <;> simp only [u355, u354, u353, u352, u351, u350, u349, u348, u91, u10, Rat.cast_one, Rat.cast_zero, zero_mul, one_mul, zero_add, add_zero]

theorem witness1_x (z : Root.Vector) : u351 z = (weightedWitnesses z 1).1 := congrArg Prod.fst (witness1_binding z)
theorem witness1_y (z : Root.Vector) : u355 z = (weightedWitnesses z 1).2 := congrArg Prod.snd (witness1_binding z)

theorem witness2_binding (z : Root.Vector) : (u359 z,u363 z) = weightedWitnesses z 2 := by
  simp only [weightedWitnesses, act,
    Matrix.cons_val]
  simp only [← representative1_binding z, ]
  ext <;> simp only [u363, u362, u361, u360, u359, u358, u357, u356, u91, u10, Rat.cast_one, Rat.cast_zero, zero_mul, one_mul, zero_add, add_zero]

theorem witness2_x (z : Root.Vector) : u359 z = (weightedWitnesses z 2).1 := congrArg Prod.fst (witness2_binding z)
theorem witness2_y (z : Root.Vector) : u363 z = (weightedWitnesses z 2).2 := congrArg Prod.snd (witness2_binding z)

theorem witness3_binding (z : Root.Vector) : (u351 z,u365 z) = weightedWitnesses z 3 := by
  simp only [weightedWitnesses, act,
    Matrix.cons_val]
  simp only [← representative0_binding z, ]
  ext <;> simp only [u365, u364, u353, u352, u351, u350, u349, u348, u115, u91, u10, Rat.cast_one, Rat.cast_zero, Rat.cast_neg, zero_mul, one_mul, zero_add, add_zero]

theorem witness3_x (z : Root.Vector) : u351 z = (weightedWitnesses z 3).1 := congrArg Prod.fst (witness3_binding z)
theorem witness3_y (z : Root.Vector) : u365 z = (weightedWitnesses z 3).2 := congrArg Prod.snd (witness3_binding z)

theorem witness4_binding (z : Root.Vector) : (u359 z,u367 z) = weightedWitnesses z 4 := by
  simp only [weightedWitnesses, act,
    Matrix.cons_val]
  simp only [← representative1_binding z, ]
  ext <;> simp only [u367, u366, u361, u360, u359, u358, u357, u356, u115, u91, u10, Rat.cast_one, Rat.cast_zero, Rat.cast_neg, zero_mul, one_mul, zero_add, add_zero]

theorem witness4_x (z : Root.Vector) : u359 z = (weightedWitnesses z 4).1 := congrArg Prod.fst (witness4_binding z)
theorem witness4_y (z : Root.Vector) : u367 z = (weightedWitnesses z 4).2 := congrArg Prod.snd (witness4_binding z)

theorem witness5_binding (z : Root.Vector) : (u393 z,u401 z) = weightedWitnesses z 5 := by
  simp only [weightedWitnesses, act,
    Matrix.cons_val]
  change (u393 z,u401 z) = circumcenter (weightedCenters z 2) (weightedCenters z 3) (weightedCenters z 20)
  rw [← center2_binding z,← center3_binding z,← center20_binding z]
  ext <;> simp only [u401, u400, u399, u398, u397, u396, u395, u394, u393, u392, u391, u390, u389, u388, u387, u386, u385, u384, u383, u382, u381, u380, u379, u378, u377, u376, u375, u374, u373, u372, u371, u370, u369, u368, u343, u16, u12, circumcenter, Chart.weightedNorm, Chart.weightedDot, Rat.cast_ofNat, div_eq_mul_inv, sub_eq_add_neg, ]

theorem witness5_x (z : Root.Vector) : u393 z = (weightedWitnesses z 5).1 := congrArg Prod.fst (witness5_binding z)
theorem witness5_y (z : Root.Vector) : u401 z = (weightedWitnesses z 5).2 := congrArg Prod.snd (witness5_binding z)

theorem witness6_binding (z : Root.Vector) : (u427 z,u435 z) = weightedWitnesses z 6 := by
  simp only [weightedWitnesses, act,
    Matrix.cons_val]
  change (u427 z,u435 z) = circumcenter (weightedCenters z 3) (weightedCenters z 4) (weightedCenters z 21)
  rw [← center3_binding z,← center4_binding z,← center21_binding z]
  ext <;> simp only [u435, u434, u433, u432, u431, u430, u429, u428, u427, u426, u425, u424, u423, u422, u421, u420, u419, u418, u417, u416, u415, u414, u413, u412, u411, u410, u409, u408, u407, u406, u405, u404, u403, u402, u343, u16, u12, circumcenter, Chart.weightedNorm, Chart.weightedDot, Rat.cast_ofNat, div_eq_mul_inv, sub_eq_add_neg, ]

theorem witness6_x (z : Root.Vector) : u427 z = (weightedWitnesses z 6).1 := congrArg Prod.fst (witness6_binding z)
theorem witness6_y (z : Root.Vector) : u435 z = (weightedWitnesses z 6).2 := congrArg Prod.snd (witness6_binding z)

theorem witness7_binding (z : Root.Vector) : (u439 z,u441 z) = weightedWitnesses z 7 := by
  simp only [weightedWitnesses, act,
    Matrix.cons_val]
  simp only [← representative2_binding z, ]
  ext <;> simp only [u441, u440, u439, u438, u437, u436, u91, u10, Rat.cast_one, Rat.cast_zero, zero_mul, one_mul, zero_add, add_zero]

theorem witness7_x (z : Root.Vector) : u439 z = (weightedWitnesses z 7).1 := congrArg Prod.fst (witness7_binding z)
theorem witness7_y (z : Root.Vector) : u441 z = (weightedWitnesses z 7).2 := congrArg Prod.snd (witness7_binding z)

theorem witness8_binding (z : Root.Vector) : (u445 z,u449 z) = weightedWitnesses z 8 := by
  simp only [weightedWitnesses, act,
    Matrix.cons_val]
  simp only [← representative0_binding z, ]
  ext <;> simp only [u449, u448, u447, u446, u445, u444, u443, u442, u106, u103, u100, u91, Rat.cast_zero, div_eq_mul_inv, one_mul, zero_add] <;> ring

theorem witness8_x (z : Root.Vector) : u445 z = (weightedWitnesses z 8).1 := congrArg Prod.fst (witness8_binding z)
theorem witness8_y (z : Root.Vector) : u449 z = (weightedWitnesses z 8).2 := congrArg Prod.snd (witness8_binding z)

theorem witness9_binding (z : Root.Vector) : (u475 z,u483 z) = weightedWitnesses z 9 := by
  simp only [weightedWitnesses, act,
    Matrix.cons_val]
  change (u475 z,u483 z) = circumcenter (weightedCenters z 5) (weightedCenters z 6) (weightedCenters z 22)
  rw [← center5_binding z,← center6_binding z,← center22_binding z]
  ext <;> simp only [u483, u482, u481, u480, u479, u478, u477, u476, u475, u474, u473, u472, u471, u470, u469, u468, u467, u466, u465, u464, u463, u462, u461, u460, u459, u458, u457, u456, u455, u454, u453, u452, u451, u450, u343, u16, u12, circumcenter, Chart.weightedNorm, Chart.weightedDot, Rat.cast_ofNat, div_eq_mul_inv, sub_eq_add_neg, ]

theorem witness9_x (z : Root.Vector) : u475 z = (weightedWitnesses z 9).1 := congrArg Prod.fst (witness9_binding z)
theorem witness9_y (z : Root.Vector) : u483 z = (weightedWitnesses z 9).2 := congrArg Prod.snd (witness9_binding z)

theorem witness10_binding (z : Root.Vector) : (u487 z,u491 z) = weightedWitnesses z 10 := by
  simp only [weightedWitnesses, act,
    Matrix.cons_val]
  simp only [← representative1_binding z, ]
  ext <;> simp only [u491, u490, u489, u488, u487, u486, u485, u484, u106, u103, u100, u91, Rat.cast_zero, div_eq_mul_inv, one_mul, zero_add] <;> ring

theorem witness10_x (z : Root.Vector) : u487 z = (weightedWitnesses z 10).1 := congrArg Prod.fst (witness10_binding z)
theorem witness10_y (z : Root.Vector) : u491 z = (weightedWitnesses z 10).2 := congrArg Prod.snd (witness10_binding z)

theorem witness11_binding (z : Root.Vector) : (u493 z,u495 z) = weightedWitnesses z 11 := by
  simp only [weightedWitnesses, act,
    Matrix.cons_val]
  simp only [← representative0_binding z, ]
  ext <;> simp only [u495, u494, u493, u492, u447, u446, u443, u442, u111, u106, u100, u91, Rat.cast_zero, div_eq_mul_inv, one_mul, zero_add] <;> ring

theorem witness11_x (z : Root.Vector) : u493 z = (weightedWitnesses z 11).1 := congrArg Prod.fst (witness11_binding z)
theorem witness11_y (z : Root.Vector) : u495 z = (weightedWitnesses z 11).2 := congrArg Prod.snd (witness11_binding z)

theorem witness12_binding (z : Root.Vector) : (u497 z,u499 z) = weightedWitnesses z 12 := by
  simp only [weightedWitnesses, act,
    Matrix.cons_val]
  simp only [← representative1_binding z, ]
  ext <;> simp only [u499, u498, u497, u496, u489, u488, u485, u484, u111, u106, u100, u91, Rat.cast_zero, div_eq_mul_inv, one_mul, zero_add] <;> ring

theorem witness12_x (z : Root.Vector) : u497 z = (weightedWitnesses z 12).1 := congrArg Prod.fst (witness12_binding z)
theorem witness12_y (z : Root.Vector) : u499 z = (weightedWitnesses z 12).2 := congrArg Prod.snd (witness12_binding z)

theorem witness13_binding (z : Root.Vector) : (u525 z,u533 z) = weightedWitnesses z 13 := by
  simp only [weightedWitnesses, act,
    Matrix.cons_val]
  change (u525 z,u533 z) = circumcenter (weightedCenters z 7) (weightedCenters z 8) (weightedCenters z 23)
  rw [← center7_binding z,← center8_binding z,← center23_binding z]
  ext <;> simp only [u533, u532, u531, u530, u529, u528, u527, u526, u525, u524, u523, u522, u521, u520, u519, u518, u517, u516, u515, u514, u513, u512, u511, u510, u509, u508, u507, u506, u505, u504, u503, u502, u501, u500, u343, u16, u12, circumcenter, Chart.weightedNorm, Chart.weightedDot, Rat.cast_ofNat, div_eq_mul_inv, sub_eq_add_neg, ]

theorem witness13_x (z : Root.Vector) : u525 z = (weightedWitnesses z 13).1 := congrArg Prod.fst (witness13_binding z)
theorem witness13_y (z : Root.Vector) : u533 z = (weightedWitnesses z 13).2 := congrArg Prod.snd (witness13_binding z)

theorem witness14_binding (z : Root.Vector) : (u559 z,u567 z) = weightedWitnesses z 14 := by
  simp only [weightedWitnesses, act,
    Matrix.cons_val]
  change (u559 z,u567 z) = circumcenter (weightedCenters z 8) (weightedCenters z 9) (weightedCenters z 24)
  rw [← center8_binding z,← center9_binding z,← center24_binding z]
  ext <;> simp only [u567, u566, u565, u564, u563, u562, u561, u560, u559, u558, u557, u556, u555, u554, u553, u552, u551, u550, u549, u548, u547, u546, u545, u544, u543, u542, u541, u540, u539, u538, u537, u536, u535, u534, u343, u16, u12, circumcenter, Chart.weightedNorm, Chart.weightedDot, Rat.cast_ofNat, div_eq_mul_inv, sub_eq_add_neg, ]

theorem witness14_x (z : Root.Vector) : u559 z = (weightedWitnesses z 14).1 := congrArg Prod.fst (witness14_binding z)
theorem witness14_y (z : Root.Vector) : u567 z = (weightedWitnesses z 14).2 := congrArg Prod.snd (witness14_binding z)

theorem witness15_binding (z : Root.Vector) : (u571 z,u574 z) = weightedWitnesses z 15 := by
  simp only [weightedWitnesses, act,
    Matrix.cons_val]
  simp only [← representative2_binding z, ]
  ext <;> simp only [u574, u573, u572, u571, u570, u569, u568, u106, u103, u100, u91, Rat.cast_zero, div_eq_mul_inv, one_mul, zero_add] <;> ring

theorem witness15_x (z : Root.Vector) : u571 z = (weightedWitnesses z 15).1 := congrArg Prod.fst (witness15_binding z)
theorem witness15_y (z : Root.Vector) : u574 z = (weightedWitnesses z 15).2 := congrArg Prod.snd (witness15_binding z)

theorem witness16_binding (z : Root.Vector) : (u493 z,u575 z) = weightedWitnesses z 16 := by
  simp only [weightedWitnesses, act,
    Matrix.cons_val]
  simp only [← representative0_binding z, ]
  ext <;> simp only [u575, u493, u492, u448, u443, u442, u111, u100, u91, Rat.cast_zero, div_eq_mul_inv, zero_add] <;> ring

theorem witness16_x (z : Root.Vector) : u493 z = (weightedWitnesses z 16).1 := congrArg Prod.fst (witness16_binding z)
theorem witness16_y (z : Root.Vector) : u575 z = (weightedWitnesses z 16).2 := congrArg Prod.snd (witness16_binding z)

theorem witness17_binding (z : Root.Vector) : (u601 z,u609 z) = weightedWitnesses z 17 := by
  simp only [weightedWitnesses, act,
    Matrix.cons_val]
  change (u601 z,u609 z) = circumcenter (weightedCenters z 10) (weightedCenters z 11) (weightedCenters z 25)
  rw [← center10_binding z,← center11_binding z,← center25_binding z]
  ext <;> simp only [u609, u608, u607, u606, u605, u604, u603, u602, u601, u600, u599, u598, u597, u596, u595, u594, u593, u592, u591, u590, u589, u588, u587, u586, u585, u584, u583, u582, u581, u580, u579, u578, u577, u576, u343, u16, u12, circumcenter, Chart.weightedNorm, Chart.weightedDot, Rat.cast_ofNat, div_eq_mul_inv, sub_eq_add_neg, ]

theorem witness17_x (z : Root.Vector) : u601 z = (weightedWitnesses z 17).1 := congrArg Prod.fst (witness17_binding z)
theorem witness17_y (z : Root.Vector) : u609 z = (weightedWitnesses z 17).2 := congrArg Prod.snd (witness17_binding z)

theorem witness18_binding (z : Root.Vector) : (u497 z,u610 z) = weightedWitnesses z 18 := by
  simp only [weightedWitnesses, act,
    Matrix.cons_val]
  simp only [← representative1_binding z, ]
  ext <;> simp only [u610, u497, u496, u490, u485, u484, u111, u100, u91, Rat.cast_zero, div_eq_mul_inv, zero_add] <;> ring

theorem witness18_x (z : Root.Vector) : u497 z = (weightedWitnesses z 18).1 := congrArg Prod.fst (witness18_binding z)
theorem witness18_y (z : Root.Vector) : u610 z = (weightedWitnesses z 18).2 := congrArg Prod.snd (witness18_binding z)

theorem witness19_binding (z : Root.Vector) : (u445 z,u611 z) = weightedWitnesses z 19 := by
  simp only [weightedWitnesses, act,
    Matrix.cons_val]
  simp only [← representative0_binding z, ]
  ext <;> simp only [u611, u494, u445, u444, u443, u442, u106, u103, u100, u91, Rat.cast_zero, div_eq_mul_inv, one_mul, zero_add] <;> ring

theorem witness19_x (z : Root.Vector) : u445 z = (weightedWitnesses z 19).1 := congrArg Prod.fst (witness19_binding z)
theorem witness19_y (z : Root.Vector) : u611 z = (weightedWitnesses z 19).2 := congrArg Prod.snd (witness19_binding z)

theorem witness20_binding (z : Root.Vector) : (u487 z,u612 z) = weightedWitnesses z 20 := by
  simp only [weightedWitnesses, act,
    Matrix.cons_val]
  simp only [← representative1_binding z, ]
  ext <;> simp only [u612, u498, u487, u486, u485, u484, u106, u103, u100, u91, Rat.cast_zero, div_eq_mul_inv, one_mul, zero_add] <;> ring

theorem witness20_x (z : Root.Vector) : u487 z = (weightedWitnesses z 20).1 := congrArg Prod.fst (witness20_binding z)
theorem witness20_y (z : Root.Vector) : u612 z = (weightedWitnesses z 20).2 := congrArg Prod.snd (witness20_binding z)

theorem witness21_binding (z : Root.Vector) : (u638 z,u646 z) = weightedWitnesses z 21 := by
  simp only [weightedWitnesses, act,
    Matrix.cons_val]
  change (u638 z,u646 z) = circumcenter (weightedCenters z 12) (weightedCenters z 13) (weightedCenters z 26)
  rw [← center12_binding z,← center13_binding z,← center26_binding z]
  ext <;> simp only [u646, u645, u644, u643, u642, u641, u640, u639, u638, u637, u636, u635, u634, u633, u632, u631, u630, u629, u628, u627, u626, u625, u624, u623, u622, u621, u620, u619, u618, u617, u616, u615, u614, u613, u343, u16, u12, circumcenter, Chart.weightedNorm, Chart.weightedDot, Rat.cast_ofNat, div_eq_mul_inv, sub_eq_add_neg, ]

theorem witness21_x (z : Root.Vector) : u638 z = (weightedWitnesses z 21).1 := congrArg Prod.fst (witness21_binding z)
theorem witness21_y (z : Root.Vector) : u646 z = (weightedWitnesses z 21).2 := congrArg Prod.snd (witness21_binding z)

theorem witness22_binding (z : Root.Vector) : (u672 z,u680 z) = weightedWitnesses z 22 := by
  simp only [weightedWitnesses, act,
    Matrix.cons_val]
  change (u672 z,u680 z) = circumcenter (weightedCenters z 13) (weightedCenters z 14) (weightedCenters z 18)
  rw [← center13_binding z,← center14_binding z,← center18_binding z]
  ext <;> simp only [u680, u679, u678, u677, u676, u675, u674, u673, u672, u671, u670, u669, u668, u667, u666, u665, u664, u663, u662, u661, u660, u659, u658, u657, u656, u655, u654, u653, u652, u651, u650, u649, u648, u647, u343, u16, u12, circumcenter, Chart.weightedNorm, Chart.weightedDot, Rat.cast_ofNat, div_eq_mul_inv, sub_eq_add_neg, ]

theorem witness22_x (z : Root.Vector) : u672 z = (weightedWitnesses z 22).1 := congrArg Prod.fst (witness22_binding z)
theorem witness22_y (z : Root.Vector) : u680 z = (weightedWitnesses z 22).2 := congrArg Prod.snd (witness22_binding z)

theorem witness23_binding (z : Root.Vector) : (u682 z,u683 z) = weightedWitnesses z 23 := by
  simp only [weightedWitnesses, act,
    Matrix.cons_val]
  simp only [← representative2_binding z, ]
  ext <;> simp only [u683, u682, u681, u569, u568, u111, u100, u91, Rat.cast_zero, div_eq_mul_inv, zero_add] <;> ring

theorem witness23_x (z : Root.Vector) : u682 z = (weightedWitnesses z 23).1 := congrArg Prod.fst (witness23_binding z)
theorem witness23_y (z : Root.Vector) : u683 z = (weightedWitnesses z 23).2 := congrArg Prod.snd (witness23_binding z)

theorem witness24_binding (z : Root.Vector) : (u709 z,u717 z) = weightedWitnesses z 24 := by
  simp only [weightedWitnesses, act,
    Matrix.cons_val]
  change (u709 z,u717 z) = circumcenter (weightedCenters z 15) (weightedCenters z 16) (weightedCenters z 17)
  rw [← center15_binding z,← center16_binding z,← center17_binding z]
  ext <;> simp only [u717, u716, u715, u714, u713, u712, u711, u710, u709, u708, u707, u706, u705, u704, u703, u702, u701, u700, u699, u698, u697, u696, u695, u694, u693, u692, u691, u690, u689, u688, u687, u686, u685, u684, u343, u16, u12, circumcenter, Chart.weightedNorm, Chart.weightedDot, Rat.cast_ofNat, div_eq_mul_inv, sub_eq_add_neg, ]

theorem witness24_x (z : Root.Vector) : u709 z = (weightedWitnesses z 24).1 := congrArg Prod.fst (witness24_binding z)
theorem witness24_y (z : Root.Vector) : u717 z = (weightedWitnesses z 24).2 := congrArg Prod.snd (witness24_binding z)

theorem witness25_binding (z : Root.Vector) : (u720 z,u723 z) = weightedWitnesses z 25 := by
  simp only [weightedWitnesses, act,
    Matrix.cons_val]
  simp only [← representative3_binding z]
  ext <;> simp only [u723, u722, u721, u720, u719, u718, u151, u147, u91, u10, Rat.cast_one, Rat.cast_zero, zero_mul, mul_zero, one_mul, zero_add, add_zero]

theorem witness25_x (z : Root.Vector) : u720 z = (weightedWitnesses z 25).1 := congrArg Prod.fst (witness25_binding z)
theorem witness25_y (z : Root.Vector) : u723 z = (weightedWitnesses z 25).2 := congrArg Prod.snd (witness25_binding z)

theorem witness26_binding (z : Root.Vector) : (u726 z,u727 z) = weightedWitnesses z 26 := by
  simp only [weightedWitnesses, act,
    Matrix.cons_val]
  simp only [← representative3_binding z]
  ext <;> simp only [u727, u726, u725, u724, u161, u159, u111, u100, u91, Rat.cast_zero, div_eq_mul_inv, mul_zero, zero_add, add_zero] <;> ring

theorem witness26_x (z : Root.Vector) : u726 z = (weightedWitnesses z 26).1 := congrArg Prod.fst (witness26_binding z)
theorem witness26_y (z : Root.Vector) : u727 z = (weightedWitnesses z 26).2 := congrArg Prod.snd (witness26_binding z)

theorem witness27_binding (z : Root.Vector) : (u751 z,u759 z) = weightedWitnesses z 27 := by
  simp only [weightedWitnesses, act,
    Matrix.cons_val]
  change (u751 z,u759 z) = circumcenter (weightedCenters z 15) (weightedCenters z 18) (weightedCenters z 19)
  rw [← center15_binding z,← center18_binding z,← center19_binding z]
  ext <;> simp only [u759, u758, u757, u756, u755, u754, u753, u752, u751, u750, u749, u748, u747, u746, u745, u744, u743, u742, u741, u740, u739, u738, u737, u736, u735, u734, u733, u732, u731, u730, u729, u728, u686, u684, u343, u16, u12, circumcenter, Chart.weightedNorm, Chart.weightedDot, Rat.cast_ofNat, div_eq_mul_inv, sub_eq_add_neg, ]

theorem witness27_x (z : Root.Vector) : u751 z = (weightedWitnesses z 27).1 := congrArg Prod.fst (witness27_binding z)
theorem witness27_y (z : Root.Vector) : u759 z = (weightedWitnesses z 27).2 := congrArg Prod.snd (witness27_binding z)

theorem witness28_binding (z : Root.Vector) : (u763 z,u767 z) = weightedWitnesses z 28 := by
  simp only [weightedWitnesses, act,
    Matrix.cons_val]
  simp only [← representative4_binding z]
  ext <;> simp only [u767, u766, u765, u764, u763, u762, u761, u760, u91, u10, Rat.cast_one, Rat.cast_zero, zero_mul, one_mul, zero_add, add_zero]

theorem witness28_x (z : Root.Vector) : u763 z = (weightedWitnesses z 28).1 := congrArg Prod.fst (witness28_binding z)
theorem witness28_y (z : Root.Vector) : u767 z = (weightedWitnesses z 28).2 := congrArg Prod.snd (witness28_binding z)

theorem witness29_binding (z : Root.Vector) : (u791 z,u799 z) = weightedWitnesses z 29 := by
  simp only [weightedWitnesses, act,
    Matrix.cons_val]
  change (u791 z,u799 z) = circumcenter (weightedCenters z 15) (weightedCenters z 25) (weightedCenters z 26)
  rw [← center15_binding z,← center25_binding z,← center26_binding z]
  ext <;> simp only [u799, u798, u797, u796, u795, u794, u793, u792, u791, u790, u789, u788, u787, u786, u785, u784, u783, u782, u781, u780, u779, u778, u777, u776, u775, u774, u773, u772, u771, u770, u769, u768, u686, u684, u343, u16, u12, circumcenter, Chart.weightedNorm, Chart.weightedDot, Rat.cast_ofNat, div_eq_mul_inv, sub_eq_add_neg, ]

theorem witness29_x (z : Root.Vector) : u791 z = (weightedWitnesses z 29).1 := congrArg Prod.fst (witness29_binding z)
theorem witness29_y (z : Root.Vector) : u799 z = (weightedWitnesses z 29).2 := congrArg Prod.snd (witness29_binding z)

theorem witness30_binding (z : Root.Vector) : (u800 z,u803 z) = weightedWitnesses z 30 := by
  simp only [weightedWitnesses, act,
    Matrix.cons_val]
  simp only [← representative3_binding z]
  ext <;> simp only [u803, u802, u801, u800, u725, u724, u159, u155, u106, u103, u100, u91, Rat.cast_zero, div_eq_mul_inv, mul_zero, one_mul, zero_add, add_zero] <;> ring

theorem witness30_x (z : Root.Vector) : u800 z = (weightedWitnesses z 30).1 := congrArg Prod.fst (witness30_binding z)
theorem witness30_y (z : Root.Vector) : u803 z = (weightedWitnesses z 30).2 := congrArg Prod.snd (witness30_binding z)

theorem witness31_binding (z : Root.Vector) : (u829 z,u837 z) = weightedWitnesses z 31 := by
  simp only [weightedWitnesses, act,
    Matrix.cons_val]
  change (u829 z,u837 z) = circumcenter (weightedCenters z 16) (weightedCenters z 19) (weightedCenters z 20)
  rw [← center16_binding z,← center19_binding z,← center20_binding z]
  ext <;> simp only [u837, u836, u835, u834, u833, u832, u831, u830, u829, u828, u827, u826, u825, u824, u823, u822, u821, u820, u819, u818, u817, u816, u815, u814, u813, u812, u811, u810, u809, u808, u807, u806, u805, u804, u343, u16, u12, circumcenter, Chart.weightedNorm, Chart.weightedDot, Rat.cast_ofNat, div_eq_mul_inv, sub_eq_add_neg, ]

theorem witness31_x (z : Root.Vector) : u829 z = (weightedWitnesses z 31).1 := congrArg Prod.fst (witness31_binding z)
theorem witness31_y (z : Root.Vector) : u837 z = (weightedWitnesses z 31).2 := congrArg Prod.snd (witness31_binding z)

theorem witness32_binding (z : Root.Vector) : (u841 z,u845 z) = weightedWitnesses z 32 := by
  simp only [weightedWitnesses, act,
    Matrix.cons_val]
  simp only [← representative4_binding z]
  ext <;> simp only [u845, u844, u843, u842, u841, u840, u839, u838, u106, u103, u100, u91, Rat.cast_zero, div_eq_mul_inv, one_mul, zero_add] <;> ring

theorem witness32_x (z : Root.Vector) : u841 z = (weightedWitnesses z 32).1 := congrArg Prod.fst (witness32_binding z)
theorem witness32_y (z : Root.Vector) : u845 z = (weightedWitnesses z 32).2 := congrArg Prod.snd (witness32_binding z)

theorem witness33_binding (z : Root.Vector) : (u869 z,u877 z) = weightedWitnesses z 33 := by
  simp only [weightedWitnesses, act,
    Matrix.cons_val]
  change (u869 z,u877 z) = circumcenter (weightedCenters z 16) (weightedCenters z 21) (weightedCenters z 22)
  rw [← center16_binding z,← center21_binding z,← center22_binding z]
  ext <;> simp only [u877, u876, u875, u874, u873, u872, u871, u870, u869, u868, u867, u866, u865, u864, u863, u862, u861, u860, u859, u858, u857, u856, u855, u854, u853, u852, u851, u850, u849, u848, u847, u846, u806, u804, u343, u16, u12, circumcenter, Chart.weightedNorm, Chart.weightedDot, Rat.cast_ofNat, div_eq_mul_inv, sub_eq_add_neg, ]

theorem witness33_x (z : Root.Vector) : u869 z = (weightedWitnesses z 33).1 := congrArg Prod.fst (witness33_binding z)
theorem witness33_y (z : Root.Vector) : u877 z = (weightedWitnesses z 33).2 := congrArg Prod.snd (witness33_binding z)

theorem witness34_binding (z : Root.Vector) : (u903 z,u911 z) = weightedWitnesses z 34 := by
  simp only [weightedWitnesses, act,
    Matrix.cons_val]
  change (u903 z,u911 z) = circumcenter (weightedCenters z 17) (weightedCenters z 22) (weightedCenters z 23)
  rw [← center17_binding z,← center22_binding z,← center23_binding z]
  ext <;> simp only [u911, u910, u909, u908, u907, u906, u905, u904, u903, u902, u901, u900, u899, u898, u897, u896, u895, u894, u893, u892, u891, u890, u889, u888, u887, u886, u885, u884, u883, u882, u881, u880, u879, u878, u343, u16, u12, circumcenter, Chart.weightedNorm, Chart.weightedDot, Rat.cast_ofNat, div_eq_mul_inv, sub_eq_add_neg, ]

theorem witness34_x (z : Root.Vector) : u903 z = (weightedWitnesses z 34).1 := congrArg Prod.fst (witness34_binding z)
theorem witness34_y (z : Root.Vector) : u911 z = (weightedWitnesses z 34).2 := congrArg Prod.snd (witness34_binding z)

theorem witness35_binding (z : Root.Vector) : (u913 z,u914 z) = weightedWitnesses z 35 := by
  simp only [weightedWitnesses, act,
    Matrix.cons_val]
  simp only [← representative4_binding z]
  ext <;> simp only [u914, u913, u912, u844, u839, u838, u111, u100, u91, Rat.cast_zero, div_eq_mul_inv, zero_add] <;> ring

theorem witness35_x (z : Root.Vector) : u913 z = (weightedWitnesses z 35).1 := congrArg Prod.fst (witness35_binding z)
theorem witness35_y (z : Root.Vector) : u914 z = (weightedWitnesses z 35).2 := congrArg Prod.snd (witness35_binding z)

theorem witness36_binding (z : Root.Vector) : (u936 z,u944 z) = weightedWitnesses z 36 := by
  simp only [weightedWitnesses, act,
    Matrix.cons_val]
  change (u936 z,u944 z) = circumcenter (weightedCenters z 17) (weightedCenters z 24) (weightedCenters z 25)
  rw [← center17_binding z,← center24_binding z,← center25_binding z]
  ext <;> simp only [u944, u943, u942, u941, u940, u939, u938, u937, u936, u935, u934, u933, u932, u931, u930, u929, u928, u927, u926, u925, u924, u923, u922, u921, u920, u919, u918, u917, u916, u915, u893, u882, u880, u878, u343, u16, u12, circumcenter, Chart.weightedNorm, Chart.weightedDot, Rat.cast_ofNat, div_eq_mul_inv, sub_eq_add_neg, ]

theorem witness36_x (z : Root.Vector) : u936 z = (weightedWitnesses z 36).1 := congrArg Prod.fst (witness36_binding z)
theorem witness36_y (z : Root.Vector) : u944 z = (weightedWitnesses z 36).2 := congrArg Prod.snd (witness36_binding z)

end

end DiskCovering.N27.Upper.Circuit
