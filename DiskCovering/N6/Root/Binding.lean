module

public import DiskCovering.N6.Root.Circuit

@[expose] public section

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace DiskCovering.N6.Root.RootCircuit
open Derivatives.RootCircuit (d69_0 d69_1)
open Exact.Interval
noncomputable section

theorem coordinate_bindings (p : Point3) :
    n13 p = x1 p.1.1 p.2 ∧ n17 p = y1 p.1.1 p.2 ∧
    n23 p = x2 p.1.2 p.2 ∧ n27 p = y2 p.1.2 p.2 ∧
    n41 p = x4 p.1.1 p.1.2 p.2 ∧ n42 p = y4 p.1.1 p.1.2 p.2 ∧
    n52 p = x5 p.1.1 p.2 ∧ n56 p = y5 p.1.1 p.2 := by
  have hx1 : n13 p = x1 p.1.1 p.2 := by
    simp only [n13,n12,n11,n10,n9,n8,n7,n6,n5,n4,n3,n0,n2,x1,
      pow_two,div_eq_mul_inv,Rat.cast_ofNat,Rat.cast_one,sub_eq_add_neg]
    simp only [add_comm,add_left_comm,mul_comm]
  have hy1 : n17 p = y1 p.1.1 p.2 := by
    simp only [n17,n16,n15,n14,n4,Rat.cast_one,hx1,y1,pow_two,sub_eq_add_neg]
  have hx2 : n23 p = x2 p.1.2 p.2 := by
    simp only [n23,n22,n21,n20,n19,n18,n7,n6,n4,n10,n1,n2,x2,
      pow_two,div_eq_mul_inv,Rat.cast_ofNat,Rat.cast_one,sub_eq_add_neg]
    simp only [add_comm,add_left_comm,mul_comm]
  have hy2 : n27 p = y2 p.1.2 p.2 := by
    simp only [n27,n26,n25,n24,n4,Rat.cast_one,hx2,y2,pow_two,sub_eq_add_neg]
  have hx3 : n31 p = x3 p.1.1 p.1.2 := by
    simp only [n31,n30,n29,n28,n10,n1,n0,x3,div_eq_mul_inv,Rat.cast_ofNat,sub_eq_add_neg]
  have hy3 : n38 p = y3 p.1.1 p.1.2 p.2 := by
    simp only [n38,n37,n36,n35,n34,n33,n32,n30,n10,n6,n4,n2,n1,n0,y3,
      pow_two,div_eq_mul_inv,Rat.cast_ofNat,Rat.cast_one,sub_eq_add_neg,one_mul]
  have hx4 : n41 p = x4 p.1.1 p.1.2 p.2 := by
    simp only [n41,n40,n39,n1,hx2,hx3,x4,sub_eq_add_neg]
  have hy4 : n42 p = y4 p.1.1 p.1.2 p.2 := by
    simp only [n42,hy2,hy3,y4]
  have hfactor : n46 p = 1-2*p.2^2 := by
    simp only [n46,n45,n44,n43,n10,n4,n2,Rat.cast_ofNat,Rat.cast_one,
      pow_two,sub_eq_add_neg]
    simp only [mul_comm,mul_assoc]
  have hrad : n49 p = Real.sqrt (1-p.2^2) := by
    simp only [n49,n48,n7,n6,n4,n2,Rat.cast_one,pow_two,sub_eq_add_neg]
  have hrot : n50 p = 2*p.2*Real.sqrt (1-p.2^2) := by
    simp only [n50,n43,n10,n2,Rat.cast_ofNat,hrad]
    simp only [mul_comm,mul_assoc]
  have hx5 : n52 p = x5 p.1.1 p.2 := by
    simp only [n52,n51,n47,hx1,hy1,hfactor,hrot,x5]
  have hy5 : n56 p = y5 p.1.1 p.2 := by
    simp only [n56,n55,n54,n53,hx1,hy1,hfactor,hrot,y5,sub_eq_add_neg]
  exact ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩

theorem g_binding (p : Point3) : n69 p = contactResidual p.1.1 p.1.2 p.2 := by
  obtain ⟨_, _, _, _, hx4, hy4, hx5, hy5⟩ := coordinate_bindings p
  simp only [n69,n68,n67,n66,n65,n64,n63,n62,n61,n60,n59,n58,n57,n4,n2,
    hx4,hy4,hx5,hy5,contactResidual,point5,pointC,sqDist,pow_two,sub_eq_add_neg,
    Rat.cast_one,one_mul]

theorem F0_binding (p : Point3) : F0 p = contactResidual p.1.1 p.1.2 p.2 := by
  exact g_binding p

theorem F1_binding (p : Point3) (hp : InRootBox p) :
    F1 p = deriv (fun u => contactResidual u p.1.2 p.2) p.1.1 := by
  have hd := d69_0 p hp
  simpa only [F1, g_binding] using hd.deriv.symm

theorem F2_binding (p : Point3) (hp : InRootBox p) :
    F2 p = deriv (fun u => contactResidual p.1.1 u p.2) p.1.2 := by
  have hd := d69_1 p hp
  simpa only [F2, g_binding] using hd.deriv.symm

theorem T0_formula (p : Point3) :
    T0 p = p.1.1-((a00:ℝ)*F0 p + (a01:ℝ)*F1 p + (a02:ℝ)*F2 p) := by
  simp only [T0,n0, n70, n278, n279, n280, n281, n282, n283, n284, n285, n286, n287, n308,F0,F1,F2,a00,a01,a02,sub_eq_add_neg]
  ring

theorem T1_formula (p : Point3) :
    T1 p = p.1.2-((a10:ℝ)*F0 p + (a11:ℝ)*F1 p + (a12:ℝ)*F2 p) := by
  simp only [T1,n1, n70, n288, n289, n290, n291, n292, n293, n294, n295, n296, n297, n309,F0,F1,F2,a10,a11,a12,sub_eq_add_neg]
  ring

theorem T2_formula (p : Point3) :
    T2 p = p.2-((a20:ℝ)*F0 p + (a21:ℝ)*F1 p + (a22:ℝ)*F2 p) := by
  simp only [T2,n2, n70, n298, n299, n300, n301, n302, n303, n304, n305, n306, n307, n310,F0,F1,F2,a20,a21,a22,sub_eq_add_neg]
  ring

end
end DiskCovering.N6.Root.RootCircuit
