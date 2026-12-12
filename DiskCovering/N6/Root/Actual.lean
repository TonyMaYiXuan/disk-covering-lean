module

public import DiskCovering.N6.Root.Definition

@[expose] public section

/-! Domain and contact identities for the unique actual six-disk root. -/

namespace DiskCovering.N6.Root
open DiskCovering.N6.Root.RootCircuit Derivatives.RootCircuit Ranges.RootCircuit
noncomputable section

def a : ℝ := exactRoot.1.1
def b : ℝ := exactRoot.1.2

theorem a_pos : 0 < a := by
  have h : (0:ℝ) < (((aCenter-boxRadius : ℚ) : ℝ)) := by norm_num [aCenter,boxRadius]
  exact lt_of_lt_of_le h exactRoot_mem.1

theorem b_pos : 0 < b := by
  have h : (0:ℝ) < (((bCenter-boxRadius : ℚ) : ℝ)) := by norm_num [bCenter,boxRadius]
  exact lt_of_lt_of_le h exactRoot_mem.2.2.1

theorem radius_pos : 0 < radius := by
  have h : (0:ℝ) < (((rCenter-boxRadius : ℚ) : ℝ)) := by norm_num [rCenter,boxRadius]
  exact lt_of_lt_of_le h exactRoot_mem.2.2.2.2.1

theorem radius_lt_one : radius < 1 := by
  have h : (((rCenter+boxRadius : ℚ) : ℝ)) < 1 := by norm_num [rCenter,boxRadius]
  exact lt_of_le_of_lt exactRoot_mem.2.2.2.2.2 h

theorem root_contact_zero : contactResidual a b radius = 0 := by
  have h := congrArg (fun p : Point3 => p.1.1) exactRoot_zero
  simpa [rootSystem,a,b,radius] using h

theorem radicand1_nonneg : 0 ≤ 1-(x1 a radius)^2 := by
  have h : 0 ≤ n16 exactRoot := le_trans (by norm_num [b16]) (range16 exactRoot exactRoot_mem).1
  simpa only [n16,n15,n14,n4,Rat.cast_one,(coordinate_bindings exactRoot).1,a,radius,pow_two,sub_eq_add_neg] using h

theorem radicand2_nonneg : 0 ≤ 1-(x2 b radius)^2 := by
  have h : 0 ≤ n26 exactRoot := le_trans (by norm_num [b26]) (range26 exactRoot exactRoot_mem).1
  simpa only [n26,n25,n24,n4,Rat.cast_one,(coordinate_bindings exactRoot).2.2.1,b,radius,pow_two,sub_eq_add_neg] using h

theorem radicand3_nonneg : 0 ≤ radius^2-((a+b)/2)^2 := by
  have h : 0 ≤ n37 exactRoot := le_trans (by norm_num [b37]) (range37 exactRoot exactRoot_mem).1
  simpa only [n37,n36,n35,n34,n33,n32,n30,n10,n6,n4,n2,n1,n0,
    a,b,radius,pow_two,div_eq_mul_inv,Rat.cast_ofNat,Rat.cast_one,sub_eq_add_neg,one_mul] using h

theorem radius_radicand_nonneg : 0 ≤ 1-radius^2 := by
  have h : 0 ≤ n48 exactRoot := le_trans (by norm_num [b48]) (range48 exactRoot exactRoot_mem).1
  simpa only [n48,n7,n6,n4,n2,Rat.cast_one,radius,pow_two,sub_eq_add_neg] using h

/-- All contact identities hold for the unique actual root, with no domain premise. -/
theorem actual_contacts :
    sqDist (point1 a radius) (0,0) = 1 ∧
    sqDist (point2 b radius) (0,0) = 1 ∧
    sqDist (point5 a radius) (0,0) = 1 ∧
    sqDist (point1 a radius) (pointA a) = radius^2 ∧
    sqDist (point1 a radius) (pointD a radius) = radius^2 ∧
    sqDist (point2 b radius) (pointB b) = radius^2 ∧
    sqDist (point2 b radius) (pointC a b radius) = radius^2 ∧
    sqDist (point3 a b radius) (pointA a) = radius^2 ∧
    sqDist (point3 a b radius) (pointB b) = radius^2 ∧
    sqDist (point3 a b radius) (pointC a b radius) = radius^2 ∧
    sqDist (point5 a radius) (pointD a radius) = radius^2 ∧
    sqDist (point5 a radius) (pointC a b radius) = radius^2 :=
  actual_contact_identities a_pos.ne' b_pos.ne' radicand1_nonneg radicand2_nonneg
    radicand3_nonneg radius_radicand_nonneg root_contact_zero

end
end DiskCovering.N6.Root
