module

public import DiskCovering.N27.Root.PreconditionerData
public import DiskCovering.N27.Root.CircuitLevels

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace DiskCovering.N27.Root.Circuit
open CircuitDerivatives.Circuit (drv146_0 drv146_1 drv146_2 drv146_3 drv146_4 drv77_0 drv77_1 drv77_2 drv77_3 drv77_4 drv95_0 drv95_1 drv95_2 drv95_3 drv95_4)
noncomputable section

/-- Node aliases of the inherited, already checked constraint bindings. -/
theorem node_level0_binding (z : Vector) : n77 z = DiskCovering.N27.Root.Chart.f1 z :=
  level0_binding z

theorem node_level1_binding (z : Vector) : n95 z = DiskCovering.N27.Root.Chart.f2 z :=
  level1_binding z

theorem node_level2_binding (z : Vector) : n146 z = DiskCovering.N27.Root.Chart.f3 z :=
  level2_binding z

theorem partial00_binding (z : Vector) (hz : InBox z) :
    n244 z = DiskCovering.N27.Root.Chart.partialDerivative z 0 0 := by
  have hd := drv77_0 z hz
  simpa [DiskCovering.N27.Root.Chart.partialDerivative, DiskCovering.N27.Root.Chart.chartIndex, DiskCovering.N27.Root.Chart.levels, node_level0_binding] using hd.deriv.symm

theorem partial01_binding (z : Vector) (hz : InBox z) :
    n489 z = DiskCovering.N27.Root.Chart.partialDerivative z 0 1 := by
  have hd := drv77_1 z hz
  simpa [DiskCovering.N27.Root.Chart.partialDerivative, DiskCovering.N27.Root.Chart.chartIndex, DiskCovering.N27.Root.Chart.levels, node_level0_binding] using hd.deriv.symm

theorem partial02_binding (z : Vector) (hz : InBox z) :
    n618 z = DiskCovering.N27.Root.Chart.partialDerivative z 0 2 := by
  have hd := drv77_2 z hz
  simpa [DiskCovering.N27.Root.Chart.partialDerivative, DiskCovering.N27.Root.Chart.chartIndex, DiskCovering.N27.Root.Chart.levels, node_level0_binding] using hd.deriv.symm

theorem partial03_binding (z : Vector) (hz : InBox z) :
    n716 z = DiskCovering.N27.Root.Chart.partialDerivative z 0 3 := by
  have hd := drv77_3 z hz
  simpa [DiskCovering.N27.Root.Chart.partialDerivative, DiskCovering.N27.Root.Chart.chartIndex, DiskCovering.N27.Root.Chart.levels, node_level0_binding] using hd.deriv.symm

theorem partial04_binding (z : Vector) (hz : InBox z) :
    n716 z = DiskCovering.N27.Root.Chart.partialDerivative z 0 4 := by
  have hd := drv77_4 z hz
  simpa [DiskCovering.N27.Root.Chart.partialDerivative, DiskCovering.N27.Root.Chart.chartIndex, DiskCovering.N27.Root.Chart.levels, node_level0_binding] using hd.deriv.symm

theorem partial10_binding (z : Vector) (hz : InBox z) :
    n304 z = DiskCovering.N27.Root.Chart.partialDerivative z 1 0 := by
  have hd := drv95_0 z hz
  simpa [DiskCovering.N27.Root.Chart.partialDerivative, DiskCovering.N27.Root.Chart.chartIndex, DiskCovering.N27.Root.Chart.levels, node_level1_binding] using hd.deriv.symm

theorem partial11_binding (z : Vector) (hz : InBox z) :
    n511 z = DiskCovering.N27.Root.Chart.partialDerivative z 1 1 := by
  have hd := drv95_1 z hz
  simpa [DiskCovering.N27.Root.Chart.partialDerivative, DiskCovering.N27.Root.Chart.chartIndex, DiskCovering.N27.Root.Chart.levels, node_level1_binding] using hd.deriv.symm

theorem partial12_binding (z : Vector) (hz : InBox z) :
    n647 z = DiskCovering.N27.Root.Chart.partialDerivative z 1 2 := by
  have hd := drv95_2 z hz
  simpa [DiskCovering.N27.Root.Chart.partialDerivative, DiskCovering.N27.Root.Chart.chartIndex, DiskCovering.N27.Root.Chart.levels, node_level1_binding] using hd.deriv.symm

theorem partial13_binding (z : Vector) (hz : InBox z) :
    n753 z = DiskCovering.N27.Root.Chart.partialDerivative z 1 3 := by
  have hd := drv95_3 z hz
  simpa [DiskCovering.N27.Root.Chart.partialDerivative, DiskCovering.N27.Root.Chart.chartIndex, DiskCovering.N27.Root.Chart.levels, node_level1_binding] using hd.deriv.symm

theorem partial14_binding (z : Vector) (hz : InBox z) :
    n839 z = DiskCovering.N27.Root.Chart.partialDerivative z 1 4 := by
  have hd := drv95_4 z hz
  simpa [DiskCovering.N27.Root.Chart.partialDerivative, DiskCovering.N27.Root.Chart.chartIndex, DiskCovering.N27.Root.Chart.levels, node_level1_binding] using hd.deriv.symm

theorem partial20_binding (z : Vector) (hz : InBox z) :
    n418 z = DiskCovering.N27.Root.Chart.partialDerivative z 2 0 := by
  have hd := drv146_0 z hz
  simpa [DiskCovering.N27.Root.Chart.partialDerivative, DiskCovering.N27.Root.Chart.chartIndex, DiskCovering.N27.Root.Chart.levels, node_level2_binding] using hd.deriv.symm

theorem partial21_binding (z : Vector) (hz : InBox z) :
    n572 z = DiskCovering.N27.Root.Chart.partialDerivative z 2 1 := by
  have hd := drv146_1 z hz
  simpa [DiskCovering.N27.Root.Chart.partialDerivative, DiskCovering.N27.Root.Chart.chartIndex, DiskCovering.N27.Root.Chart.levels, node_level2_binding] using hd.deriv.symm

theorem partial22_binding (z : Vector) (hz : InBox z) :
    n708 z = DiskCovering.N27.Root.Chart.partialDerivative z 2 2 := by
  have hd := drv146_2 z hz
  simpa [DiskCovering.N27.Root.Chart.partialDerivative, DiskCovering.N27.Root.Chart.chartIndex, DiskCovering.N27.Root.Chart.levels, node_level2_binding] using hd.deriv.symm

theorem partial23_binding (z : Vector) (hz : InBox z) :
    n826 z = DiskCovering.N27.Root.Chart.partialDerivative z 2 3 := by
  have hd := drv146_3 z hz
  simpa [DiskCovering.N27.Root.Chart.partialDerivative, DiskCovering.N27.Root.Chart.chartIndex, DiskCovering.N27.Root.Chart.levels, node_level2_binding] using hd.deriv.symm

theorem partial24_binding (z : Vector) (hz : InBox z) :
    n900 z = DiskCovering.N27.Root.Chart.partialDerivative z 2 4 := by
  have hd := drv146_4 z hz
  simpa [DiskCovering.N27.Root.Chart.partialDerivative, DiskCovering.N27.Root.Chart.chartIndex, DiskCovering.N27.Root.Chart.levels, node_level2_binding] using hd.deriv.symm

private theorem multiplierIndex0_binding :
    DiskCovering.N27.Root.Chart.multiplierIndex 0 = (5 : Fin 8) := rfl

private theorem multiplierIndex1_binding :
    DiskCovering.N27.Root.Chart.multiplierIndex 1 = (6 : Fin 8) := rfl

private theorem multiplierIndex2_binding :
    DiskCovering.N27.Root.Chart.multiplierIndex 2 = (7 : Fin 8) := rfl

theorem stationary0_binding (z : Vector) (hz : InBox z) :
    F3 z = DiskCovering.N27.Root.Chart.stationary z 0 := by
  simp only [F3, n421, n420, n419, n306, n305, n246, n245, n196, n147, n7, n6, n5, partial00_binding z hz, partial10_binding z hz, partial20_binding z hz,
    DiskCovering.N27.Root.Chart.stationary, Fin.sum_univ_succ, Fin.reduceEq,
    multiplierIndex0_binding, 
    Rat.cast_zero, 
    sub_eq_add_neg]
  norm_num ;
    simp only [multiplierIndex1_binding, multiplierIndex2_binding] ;
    ring

theorem stationary1_binding (z : Vector) (hz : InBox z) :
    F4 z = DiskCovering.N27.Root.Chart.stationary z 1 := by
  simp only [F4, n575, n574, n573, n513, n512, n491, n490, n196, n147, n7, n6, n5, partial01_binding z hz, partial11_binding z hz, partial21_binding z hz,
    DiskCovering.N27.Root.Chart.stationary, Fin.sum_univ_succ, Fin.reduceEq,
    multiplierIndex0_binding, 
    Rat.cast_zero, 
    sub_eq_add_neg]
  norm_num ;
    simp only [multiplierIndex1_binding, multiplierIndex2_binding] ;
    ring

theorem stationary2_binding (z : Vector) (hz : InBox z) :
    F5 z = DiskCovering.N27.Root.Chart.stationary z 2 := by
  simp only [F5, n711, n710, n709, n649, n648, n620, n619, n196, n147, n7, n6, n5, partial02_binding z hz, partial12_binding z hz, partial22_binding z hz,
    DiskCovering.N27.Root.Chart.stationary, Fin.sum_univ_succ, Fin.reduceEq,
    multiplierIndex0_binding, 
    Rat.cast_zero, 
    sub_eq_add_neg]
  norm_num ;
    simp only [multiplierIndex1_binding, multiplierIndex2_binding] ;
    ring

theorem stationary3_binding (z : Vector) (hz : InBox z) :
    F6 z = DiskCovering.N27.Root.Chart.stationary z 3 := by
  simp only [F6, n829, n828, n827, n755, n754, n718, n717, n196, n147, n7, n6, n5, partial03_binding z hz, partial13_binding z hz, partial23_binding z hz,
    DiskCovering.N27.Root.Chart.stationary, Fin.sum_univ_succ, Fin.reduceEq,
    multiplierIndex0_binding, 
    Rat.cast_zero, 
    sub_eq_add_neg]
  norm_num ;
    simp only [multiplierIndex1_binding, multiplierIndex2_binding] ;
    ring

theorem stationary4_binding (z : Vector) (hz : InBox z) :
    F7 z = DiskCovering.N27.Root.Chart.stationary z 4 := by
  simp only [F7, n903, n902, n901, n841, n840, n718, n717, n147, n31, n10, n7, n6, n5, partial04_binding z hz, partial14_binding z hz, partial24_binding z hz,
    DiskCovering.N27.Root.Chart.stationary, Fin.sum_univ_succ, 
    multiplierIndex0_binding, 
    Rat.cast_one, Rat.cast_zero, 
    sub_eq_add_neg]
  norm_num ;
    simp only [multiplierIndex1_binding, multiplierIndex2_binding] ;
    ring

def system (z : Vector) : Vector := ![F0 z, F1 z, F2 z, F3 z, F4 z, F5 z, F6 z, F7 z]

theorem system_binding (z : Vector) (hz : InBox z) : system z = DiskCovering.N27.Root.Chart.system z := by
  ext i
  fin_cases i
  · exact level0_binding z
  · exact level1_binding z
  · exact level2_binding z
  · exact stationary0_binding z hz
  · exact stationary1_binding z hz
  · exact stationary2_binding z hz
  · exact stationary3_binding z hz
  · exact stationary4_binding z hz

theorem T0_formula (z : Vector) :
    T0 z = z 0 - ∑ j : Fin 8, (preconditionerQ 0 j : ℝ)*system z j := by
  simp only [T0, n4971, n4970, n4969, n4968, n4967, n4966, n4965, n4964, n4963, n4962, n4961, n4960, n4959, n4958, n4957, n4956, n4955, n4954, n4953, n4952, n4951, n4950, n4949, n4948, n4947, n147, n0,
    system, F0, F1, F2, F3, F4, F5, F6, F7, preconditionerQ,
    Fin.sum_univ_succ, Fin.reduceSucc, Matrix.cons_val,
    sub_eq_add_neg, Rat.cast_zero]
  norm_num ; ring

theorem T1_formula (z : Vector) :
    T1 z = z 1 - ∑ j : Fin 8, (preconditionerQ 1 j : ℝ)*system z j := by
  simp only [T1, n4994, n4993, n4992, n4991, n4990, n4989, n4988, n4987, n4986, n4985, n4984, n4983, n4982, n4981, n4980, n4979, n4978, n4977, n4976, n4975, n4974, n4973, n4972, n4968, n4959, n147, n1,
    system, F0, F1, F2, F3, F4, F5, F6, F7, preconditionerQ,
    Fin.sum_univ_succ, Fin.reduceSucc, Matrix.cons_val,
    sub_eq_add_neg, Rat.cast_zero]
  norm_num ; ring

theorem T2_formula (z : Vector) :
    T2 z = z 2 - ∑ j : Fin 8, (preconditionerQ 2 j : ℝ)*system z j := by
  simp only [T2, n5016, n5015, n5014, n5013, n5012, n5011, n5010, n5009, n5008, n5007, n5006, n5005, n5004, n5003, n5002, n5001, n5000, n4999, n4998, n4997, n4996, n4995, n4986, n4968, n4962, n147, n2,
    system, F0, F1, F2, F3, F4, F5, F6, F7, preconditionerQ,
    Fin.sum_univ_succ, Fin.reduceSucc, Matrix.cons_val,
    sub_eq_add_neg, Rat.cast_zero]
  norm_num ; ring

theorem T3_formula (z : Vector) :
    T3 z = z 3 - ∑ j : Fin 8, (preconditionerQ 3 j : ℝ)*system z j := by
  simp only [T3, n5037, n5036, n5035, n5034, n5033, n5032, n5031, n5030, n5029, n5028, n5027, n5026, n5025, n5024, n5023, n5022, n5021, n5020, n5019, n5018, n5017, n5011, n4989, n4968, n4965, n147, n3,
    system, F0, F1, F2, F3, F4, F5, F6, F7, preconditionerQ,
    Fin.sum_univ_succ, Fin.reduceSucc, Matrix.cons_val,
    sub_eq_add_neg, Rat.cast_zero]
  norm_num ; ring

theorem T4_formula (z : Vector) :
    T4 z = z 4 - ∑ j : Fin 8, (preconditionerQ 4 j : ℝ)*system z j := by
  simp only [T4, n5057, n5056, n5055, n5054, n5053, n5052, n5051, n5050, n5049, n5048, n5047, n5046, n5045, n5044, n5043, n5042, n5041, n5040, n5039, n5038, n4968, n147, n4,
    system, F0, F1, F2, F3, F4, F5, F6, F7, preconditionerQ,
    Fin.sum_univ_succ, Fin.reduceSucc, Matrix.cons_val,
    sub_eq_add_neg, Rat.cast_zero]
  norm_num ; ring

theorem T5_formula (z : Vector) :
    T5 z = z 5 - ∑ j : Fin 8, (preconditionerQ 5 j : ℝ)*system z j := by
  simp only [T5, n5078, n5077, n5076, n5075, n5074, n5073, n5072, n5071, n5070, n5069, n5068, n5067, n5066, n5065, n5064, n5063, n5062, n5061, n5060, n5059, n5058, n5038, n5017, n4995, n4972, n4947, n147, n5,
    system, F0, F1, F2, F3, F4, F5, F6, F7, preconditionerQ,
    Fin.sum_univ_succ, Fin.reduceSucc, Matrix.cons_val,
    sub_eq_add_neg, Rat.cast_zero]
  norm_num ; ring

theorem T6_formula (z : Vector) :
    T6 z = z 6 - ∑ j : Fin 8, (preconditionerQ 6 j : ℝ)*system z j := by
  simp only [T6, n5098, n5097, n5096, n5095, n5094, n5093, n5092, n5091, n5090, n5089, n5088, n5087, n5086, n5085, n5084, n5083, n5082, n5081, n5080, n5079, n5061, n5041, n5020, n4998, n4975, n4950, n147, n6,
    system, F0, F1, F2, F3, F4, F5, F6, F7, preconditionerQ,
    Fin.sum_univ_succ, Fin.reduceSucc, Matrix.cons_val,
    sub_eq_add_neg, Rat.cast_zero]
  norm_num ; ring

theorem T7_formula (z : Vector) :
    T7 z = z 7 - ∑ j : Fin 8, (preconditionerQ 7 j : ℝ)*system z j := by
  simp only [T7, n5117, n5116, n5115, n5114, n5113, n5112, n5111, n5110, n5109, n5108, n5107, n5106, n5105, n5104, n5103, n5102, n5101, n5100, n5099, n5084, n5064, n5044, n5023, n5001, n4978, n4953, n147, n7,
    system, F0, F1, F2, F3, F4, F5, F6, F7, preconditionerQ,
    Fin.sum_univ_succ, Fin.reduceSucc, Matrix.cons_val,
    sub_eq_add_neg, Rat.cast_zero]
  norm_num ; ring

end
end DiskCovering.N27.Root.Circuit
