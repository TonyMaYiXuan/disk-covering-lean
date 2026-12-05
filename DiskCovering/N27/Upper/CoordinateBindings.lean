module

public import DiskCovering.N27.Upper.Circuit
public import DiskCovering.N27.Upper.Contacts

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace DiskCovering.N27.Upper.Circuit
open scoped DiskCovering.ArithmeticDAG


noncomputable section
open Configuration Chart

theorem coordinate_a (z : Root.Vector) : u61 z = Configuration.a z := by
  simp only [u61, u60, u56, u55, u54, u53, u52, u51, u50, u12, u10, u4, u3, Configuration.a, Chart.unit, Rat.cast_ofNat, Rat.cast_one, div_eq_mul_inv, sub_eq_add_neg, ]

theorem coordinate_b (z : Root.Vector) : u62 z = Configuration.b z := by
  simp only [u62, u58, u57, u55, u54, u51, u50, u16, u12, u10, u4, u3, Configuration.b, Chart.unit, Rat.cast_ofNat, Rat.cast_one, div_eq_mul_inv, sub_eq_add_neg, ]

theorem coordinate_c (z : Root.Vector) : u79 z = Configuration.c z := by
  simp only [u79, u78, u77, u76, u75, u74, u71, u70, u69, u68, u67, u66, u65, u64, u63, u62, u61, u60, u58, u57, u56, u55, u54, u53, u52, u51, u50, u47, u46, u45, u44, u43, u42, u41, u31, u30, u29, u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u4, u3, u2, u1, u0, Configuration.a, Configuration.b, Configuration.c, Configuration.reflectionDen, Configuration.reflectedX, Chart.D, Chart.E, Chart.F, Chart.J, Chart.G, Chart.unit, Rat.cast_ofNat, Rat.cast_one, div_eq_mul_inv, sub_eq_add_neg, pow_two, ] ; ring

theorem coordinate_d (z : Root.Vector) : u85 z = Configuration.d z := by
  simp only [u85, u84, u83, u82, u81, u80, u73, u72, u69, u67, u66, u65, u64, u63, u62, u61, u60, u58, u57, u56, u55, u54, u53, u52, u51, u50, u49, u48, u46, u45, u42, u41, u36, u35, u34, u33, u32, u31, u28, u24, u20, u19, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u4, u3, u2, u1, u0, Configuration.a, Configuration.b, Configuration.d, Configuration.reflectionDen, Configuration.reflectedY, Chart.D, Chart.E, Chart.F, Chart.H, Chart.unit, Rat.cast_ofNat, Rat.cast_one, div_eq_mul_inv, sub_eq_add_neg, pow_two, ] ; ring

theorem coordinate_e (z : Root.Vector) : u86 z = Configuration.e z := by
  simp only [u86, u40, u39, u38, u37, u36, u35, u34, u33, u32, u31, u30, u29, u28, u27, u26, u25, u24, u23, u22, u20, u19, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u4, u1, u0, Configuration.e, Chart.D, Chart.E, Chart.F, Chart.G, Chart.H, Chart.outer, Rat.cast_ofNat, Rat.cast_one, div_eq_mul_inv, sub_eq_add_neg, ]

theorem coordinate_f (z : Root.Vector) : u87 z = Configuration.f z := by
  simp only [u87, u20, u19, u18, u17, u16, u11, u10, u9, u8, u4, u0, Configuration.f, Chart.D, Chart.F, Rat.cast_ofNat, Rat.cast_one, div_eq_mul_inv, ]

theorem coordinate_g (z : Root.Vector) : u88 z = Configuration.g z := by
  simp only [u88, u30, u29, u28, u27, u26, u25, u24, u23, u22, u20, u19, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u4, u1, u0, Configuration.g, Chart.D, Chart.E, Chart.F, Chart.G, Rat.cast_ofNat, Rat.cast_one, div_eq_mul_inv, sub_eq_add_neg, ]

theorem coordinate_h (z : Root.Vector) : u89 z = Configuration.h z := by
  simp only [u89, u36, u35, u34, u33, u32, u31, u28, u24, u20, u19, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u4, u1, u0, Configuration.h, Chart.D, Chart.E, Chart.F, Chart.H, Rat.cast_ofNat, Rat.cast_one, div_eq_mul_inv, sub_eq_add_neg, ]

theorem coordinate_j (z : Root.Vector) : u90 z = Configuration.j z := by
  simp only [u90, u21, u19, u17, u16, u11, u10, u9, u8, u4, u0, Configuration.j, Chart.D, Chart.J, Rat.cast_ofNat, Rat.cast_one, div_eq_mul_inv, ]

theorem q14_binding (z : Root.Vector) : (u71 z,u73 z) = q14 z := by
  simp only [q14, c0, ← coordinate_a z, ← coordinate_b z, ]
  ext <;> simp only [u73, u72, u71, u70, u69, u68, u67, u66, u65, u64, u63, u31, u16, u12, u10, reflection,
    Chart.weightedNorm, Chart.weightedDot, 
    Rat.cast_ofNat, Rat.cast_one, div_eq_mul_inv, sub_eq_add_neg, zero_mul, mul_zero, one_mul, add_zero] <;> ring

theorem q2_binding (z : Root.Vector) : (u229 z,u232 z) = q2 z := by
  simp only [q2, c2, ← q14_binding z, ← coordinate_c z, ← coordinate_d z, ]
  ext <;> simp only [u232, u231, u230, u229, u228, u227, u226, u225, u224, u223, u222, u221, u220, u219, u218, u217, u216, u80, u16, u12, reflection,
    Chart.weightedNorm, Chart.weightedDot, 
    Rat.cast_ofNat, div_eq_mul_inv, sub_eq_add_neg, ]

theorem representative0_binding (z : Root.Vector) :
    (u298 z,u302 z) = representativeWitness z 0 := by
  simp only [representativeWitness, Matrix.cons_val]
  ext <;> simp only [u302, u301, u300, u299, u298, u297, u296, u295, u59, u49, u48, u47, u46, u45, u44, u43, u42, u41, u21, u19, u17, u16, u12, u11, u10, u9, u8, u4, u2, u0, Chart.D, Chart.J, Chart.P, Chart.unit, Rat.cast_ofNat, Rat.cast_one, div_eq_mul_inv, sub_eq_add_neg]
  · rw [coordinate_a, coordinate_g]
  · rw [coordinate_b, coordinate_h]

theorem representative1_binding (z : Root.Vector) :
    (u296 z,u300 z) = representativeWitness z 1 := by
  simp only [representativeWitness, Matrix.cons_val]
  ext <;> simp only [u300, u296, u59, u49, u48, u47, u46, u45, u44, u43, u42, u41, u21, u19, u17, u16, u12, u11, u10, u9, u8, u4, u2, u0, Chart.D, Chart.J, Chart.P, Chart.unit, Rat.cast_ofNat, Rat.cast_one, div_eq_mul_inv, sub_eq_add_neg, ]

theorem representative2_binding (z : Root.Vector) :
    (u305 z,u305 z) = representativeWitness z 2 := by
  simp only [representativeWitness, Matrix.cons_val]
  ext <;> simp only [u305, u304, u303, u24, u16, u4, Rat.cast_ofNat, div_eq_mul_inv, coordinate_e]

theorem representative3_binding (z : Root.Vector) :
    (u307 z,u91 z) = representativeWitness z 3 := by
  simp only [representativeWitness, Matrix.cons_val]
  ext <;> simp only [u307, u306, u91, u4, Rat.cast_zero, sub_eq_add_neg]
  rw [coordinate_j]

theorem representative4_binding (z : Root.Vector) :
    (u310 z,u312 z) = representativeWitness z 4 := by
  simp only [representativeWitness, Matrix.cons_val]
  ext <;> simp only [u312, u311, u310, u309, u308, u306, u24, u16, u4, Rat.cast_ofNat, div_eq_mul_inv, sub_eq_add_neg, coordinate_f]

end

end DiskCovering.N27.Upper.Circuit
