module

public import DiskCovering.N6.Lower.Fan.HarmonicData
public import DiskCovering.N6.Lower.Fan.ResponseCircuit
public import DiskCovering.N6.Lower.Fan.Stress

@[expose] public section

/-! Binding of the exact response circuit to the original fan graph.
No inverse approximation or perturbation premise remains. The normalized
and raw weights have precisely the same harmonic realizations. -/

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace DiskCovering.N6.Lower.Fan.Response

open scoped BigOperators Matrix
noncomputable section

def parameters (p : Point3) : HarmonicData.Parameters :=
  ⟨StressCircuit.u p,StressCircuit.v p,StressCircuit.wc p,
   StressCircuit.xc p,StressCircuit.y p,StressCircuit.z p,StressCircuit.ell p⟩

/-- Basis lookup through the underlying bounded index. -/
theorem basis_eval (i j : Anchor) :
    HarmonicData.basis i j = if j.val = i.val then (1 : ℝ) else 0 := by
  simp only [HarmonicData.basis, Fin.ext_iff]

theorem da_binding (p : Point3) : ResponseCircuit.h9 p =
    HarmonicData.da (parameters p) := by
  simp only [ResponseCircuit.h9, ResponseCircuit.h8, ResponseCircuit.h7, ResponseCircuit.h5,
    ResponseCircuit.h0, HarmonicData.da, parameters]; norm_num [basis_eval]; ring

theorem db_binding (p : Point3) : ResponseCircuit.h11 p =
    HarmonicData.db (parameters p) := by
  simp only [ResponseCircuit.h11, ResponseCircuit.h8, ResponseCircuit.h10, ResponseCircuit.h6,
    ResponseCircuit.h4, HarmonicData.db, parameters]; norm_num [basis_eval]; ring

theorem dc_binding (p : Point3) : ResponseCircuit.h14 p =
    HarmonicData.dc (parameters p) := by
  simp only [ResponseCircuit.h14, ResponseCircuit.h13, ResponseCircuit.h12, ResponseCircuit.h3,
    ResponseCircuit.h2, HarmonicData.dc, parameters]; norm_num [basis_eval]

theorem K_binding (p : Point3) : ResponseCircuit.h21 p =
    HarmonicData.K (parameters p) := by
  simp only [ResponseCircuit.h21, ResponseCircuit.h20, ResponseCircuit.h19, ResponseCircuit.h18,
    ResponseCircuit.h6, ResponseCircuit.h17, ResponseCircuit.h16, ResponseCircuit.h15,
    ResponseCircuit.h5, da_binding, db_binding, HarmonicData.K, parameters, div_eq_mul_inv, pow_two]

theorem L_binding (p : Point3) : ResponseCircuit.h29 p =
    HarmonicData.L (parameters p) := by
  simp only [ResponseCircuit.h29, ResponseCircuit.h28, ResponseCircuit.h27, ResponseCircuit.h26,
    ResponseCircuit.h25, ResponseCircuit.h24, ResponseCircuit.h23, ResponseCircuit.h13,
    ResponseCircuit.h22, ResponseCircuit.h6, ResponseCircuit.h5, dc_binding, K_binding, HarmonicData.L,
    parameters, div_eq_mul_inv, sub_eq_add_neg]; norm_num [basis_eval]

theorem den_binding (p : Point3) : ResponseCircuit.h33 p =
    HarmonicData.denominator (parameters p) := by
  simp only [ResponseCircuit.h33, ResponseCircuit.h32, ResponseCircuit.h31, ResponseCircuit.h30,
    K_binding, L_binding, HarmonicData.denominator, parameters, pow_two, sub_eq_add_neg]

theorem qPlus0_binding (p : Point3) : ResponseCircuit.h53 p =
    HarmonicData.qPlus (parameters p) (HarmonicData.basis (0 : Anchor)) := by
  simp only [ResponseCircuit.h53, ResponseCircuit.h52, ResponseCircuit.h51, ResponseCircuit.h50,
    ResponseCircuit.h49, ResponseCircuit.h48, ResponseCircuit.h47, ResponseCircuit.h46,
    ResponseCircuit.h45, ResponseCircuit.h19, ResponseCircuit.h44, ResponseCircuit.h4,
    ResponseCircuit.h6, ResponseCircuit.h43, ResponseCircuit.h42, ResponseCircuit.h24,
    ResponseCircuit.h41, ResponseCircuit.h40, ResponseCircuit.h3, ResponseCircuit.h39,
    ResponseCircuit.h2, ResponseCircuit.h38, ResponseCircuit.h37, ResponseCircuit.h34,
    ResponseCircuit.h13, ResponseCircuit.h36, ResponseCircuit.h16, ResponseCircuit.h35,
    ResponseCircuit.h0, ResponseCircuit.h5, da_binding, db_binding, dc_binding, K_binding, L_binding,
    den_binding, HarmonicData.qPlus, HarmonicData.rhsPlus, HarmonicData.rhsMinus, parameters,
    div_eq_mul_inv]; norm_num [basis_eval]

theorem qPlus1_binding (p : Point3) : ResponseCircuit.h83 p =
    HarmonicData.qPlus (parameters p) (HarmonicData.basis (1 : Anchor)) := by
  simp only [ResponseCircuit.h83, ResponseCircuit.h52, ResponseCircuit.h82, ResponseCircuit.h81,
    ResponseCircuit.h79, ResponseCircuit.h78, ResponseCircuit.h42, ResponseCircuit.h41,
    ResponseCircuit.h39, ResponseCircuit.h80, ResponseCircuit.h77, ResponseCircuit.h47,
    ResponseCircuit.h45, ResponseCircuit.h19, ResponseCircuit.h44, ResponseCircuit.h4,
    ResponseCircuit.h6, ResponseCircuit.h76, ResponseCircuit.h75, ResponseCircuit.h24,
    ResponseCircuit.h74, ResponseCircuit.h40, ResponseCircuit.h3, ResponseCircuit.h73,
    ResponseCircuit.h13, ResponseCircuit.h2, ResponseCircuit.h72, ResponseCircuit.h46,
    ResponseCircuit.h34, ResponseCircuit.h36, ResponseCircuit.h16, ResponseCircuit.h35,
    ResponseCircuit.h0, ResponseCircuit.h5, da_binding, db_binding, dc_binding, K_binding, L_binding,
    den_binding, HarmonicData.qPlus, HarmonicData.rhsPlus, HarmonicData.rhsMinus, parameters,
    div_eq_mul_inv]; norm_num [basis_eval]

theorem qPlus2_binding (p : Point3) : ResponseCircuit.h112 p =
    HarmonicData.qPlus (parameters p) (HarmonicData.basis (2 : Anchor)) := by
  simp only [ResponseCircuit.h112, ResponseCircuit.h52, ResponseCircuit.h111, ResponseCircuit.h110,
    ResponseCircuit.h108, ResponseCircuit.h78, ResponseCircuit.h42, ResponseCircuit.h41,
    ResponseCircuit.h40, ResponseCircuit.h109, ResponseCircuit.h107, ResponseCircuit.h106,
    ResponseCircuit.h37, ResponseCircuit.h45, ResponseCircuit.h19, ResponseCircuit.h44,
    ResponseCircuit.h4, ResponseCircuit.h6, ResponseCircuit.h105, ResponseCircuit.h104,
    ResponseCircuit.h24, ResponseCircuit.h103, ResponseCircuit.h102, ResponseCircuit.h13,
    ResponseCircuit.h3, ResponseCircuit.h39, ResponseCircuit.h2, ResponseCircuit.h72,
    ResponseCircuit.h46, ResponseCircuit.h34, ResponseCircuit.h36, ResponseCircuit.h16,
    ResponseCircuit.h35, ResponseCircuit.h0, ResponseCircuit.h5, da_binding, db_binding, dc_binding,
    K_binding, L_binding, den_binding, HarmonicData.qPlus, HarmonicData.rhsPlus, HarmonicData.rhsMinus,
    parameters, div_eq_mul_inv]; norm_num [basis_eval]

theorem qPlus3_binding (p : Point3) : ResponseCircuit.h135 p =
    HarmonicData.qPlus (parameters p) (HarmonicData.basis (3 : Anchor)) := by
  simp only [ResponseCircuit.h135, ResponseCircuit.h52, ResponseCircuit.h134, ResponseCircuit.h133,
    ResponseCircuit.h131, ResponseCircuit.h105, ResponseCircuit.h104, ResponseCircuit.h103,
    ResponseCircuit.h102, ResponseCircuit.h132, ResponseCircuit.h130, ResponseCircuit.h129,
    ResponseCircuit.h93, ResponseCircuit.h13, ResponseCircuit.h45, ResponseCircuit.h19,
    ResponseCircuit.h44, ResponseCircuit.h4, ResponseCircuit.h6, ResponseCircuit.h78,
    ResponseCircuit.h42, ResponseCircuit.h24, ResponseCircuit.h41, ResponseCircuit.h40,
    ResponseCircuit.h3, ResponseCircuit.h39, ResponseCircuit.h2, ResponseCircuit.h72,
    ResponseCircuit.h46, ResponseCircuit.h34, ResponseCircuit.h36, ResponseCircuit.h16,
    ResponseCircuit.h35, ResponseCircuit.h0, ResponseCircuit.h5, da_binding, db_binding, dc_binding,
    K_binding, L_binding, den_binding, HarmonicData.qPlus, HarmonicData.rhsPlus, HarmonicData.rhsMinus,
    parameters, div_eq_mul_inv]; norm_num [basis_eval]

theorem qPlus4_binding (p : Point3) : ResponseCircuit.h153 p =
    HarmonicData.qPlus (parameters p) (HarmonicData.basis (4 : Anchor)) := by
  simp only [ResponseCircuit.h153, ResponseCircuit.h52, ResponseCircuit.h152, ResponseCircuit.h84,
    ResponseCircuit.h77, ResponseCircuit.h76, ResponseCircuit.h75, ResponseCircuit.h74,
    ResponseCircuit.h73, ResponseCircuit.h13, ResponseCircuit.h85, ResponseCircuit.h79,
    ResponseCircuit.h47, ResponseCircuit.h45, ResponseCircuit.h19, ResponseCircuit.h44,
    ResponseCircuit.h4, ResponseCircuit.h6, ResponseCircuit.h78, ResponseCircuit.h42,
    ResponseCircuit.h24, ResponseCircuit.h41, ResponseCircuit.h40, ResponseCircuit.h3,
    ResponseCircuit.h39, ResponseCircuit.h2, ResponseCircuit.h72, ResponseCircuit.h46,
    ResponseCircuit.h34, ResponseCircuit.h36, ResponseCircuit.h16, ResponseCircuit.h35,
    ResponseCircuit.h0, ResponseCircuit.h5, da_binding, db_binding, dc_binding, K_binding, L_binding,
    den_binding, HarmonicData.qPlus, HarmonicData.rhsPlus, HarmonicData.rhsMinus, parameters,
    div_eq_mul_inv]; norm_num [basis_eval]

theorem qPlus5_binding (p : Point3) : ResponseCircuit.h173 p =
    HarmonicData.qPlus (parameters p) (HarmonicData.basis (5 : Anchor)) := by
  simp only [ResponseCircuit.h173, ResponseCircuit.h52, ResponseCircuit.h172, ResponseCircuit.h171,
    ResponseCircuit.h170, ResponseCircuit.h169, ResponseCircuit.h47, ResponseCircuit.h46,
    ResponseCircuit.h45, ResponseCircuit.h19, ResponseCircuit.h44, ResponseCircuit.h4,
    ResponseCircuit.h6, ResponseCircuit.h168, ResponseCircuit.h42, ResponseCircuit.h24,
    ResponseCircuit.h41, ResponseCircuit.h40, ResponseCircuit.h3, ResponseCircuit.h39,
    ResponseCircuit.h2, ResponseCircuit.h167, ResponseCircuit.h93, ResponseCircuit.h13,
    ResponseCircuit.h34, ResponseCircuit.h36, ResponseCircuit.h16, ResponseCircuit.h35,
    ResponseCircuit.h0, ResponseCircuit.h5, da_binding, db_binding, dc_binding, K_binding, L_binding,
    den_binding, HarmonicData.qPlus, HarmonicData.rhsPlus, HarmonicData.rhsMinus, parameters,
    div_eq_mul_inv]; norm_num [basis_eval]

theorem qMinus0_binding (p : Point3) : ResponseCircuit.h55 p =
    HarmonicData.qMinus (parameters p) (HarmonicData.basis (0 : Anchor)) := by
  simp only [ResponseCircuit.h55, ResponseCircuit.h52, ResponseCircuit.h54, ResponseCircuit.h49,
    ResponseCircuit.h50, ResponseCircuit.h48, ResponseCircuit.h47, ResponseCircuit.h46,
    ResponseCircuit.h45, ResponseCircuit.h19, ResponseCircuit.h44, ResponseCircuit.h4,
    ResponseCircuit.h6, ResponseCircuit.h43, ResponseCircuit.h42, ResponseCircuit.h24,
    ResponseCircuit.h41, ResponseCircuit.h40, ResponseCircuit.h3, ResponseCircuit.h39,
    ResponseCircuit.h2, ResponseCircuit.h38, ResponseCircuit.h37, ResponseCircuit.h34,
    ResponseCircuit.h13, ResponseCircuit.h36, ResponseCircuit.h16, ResponseCircuit.h35,
    ResponseCircuit.h0, ResponseCircuit.h5, da_binding, db_binding, dc_binding, K_binding, L_binding,
    den_binding, HarmonicData.qMinus, HarmonicData.rhsPlus, HarmonicData.rhsMinus, parameters,
    div_eq_mul_inv]; norm_num [basis_eval]

theorem qMinus1_binding (p : Point3) : ResponseCircuit.h87 p =
    HarmonicData.qMinus (parameters p) (HarmonicData.basis (1 : Anchor)) := by
  simp only [ResponseCircuit.h87, ResponseCircuit.h52, ResponseCircuit.h86, ResponseCircuit.h85,
    ResponseCircuit.h79, ResponseCircuit.h78, ResponseCircuit.h42, ResponseCircuit.h41,
    ResponseCircuit.h39, ResponseCircuit.h84, ResponseCircuit.h77, ResponseCircuit.h47,
    ResponseCircuit.h45, ResponseCircuit.h19, ResponseCircuit.h44, ResponseCircuit.h4,
    ResponseCircuit.h6, ResponseCircuit.h76, ResponseCircuit.h75, ResponseCircuit.h24,
    ResponseCircuit.h74, ResponseCircuit.h40, ResponseCircuit.h3, ResponseCircuit.h73,
    ResponseCircuit.h13, ResponseCircuit.h2, ResponseCircuit.h72, ResponseCircuit.h46,
    ResponseCircuit.h34, ResponseCircuit.h36, ResponseCircuit.h16, ResponseCircuit.h35,
    ResponseCircuit.h0, ResponseCircuit.h5, da_binding, db_binding, dc_binding, K_binding, L_binding,
    den_binding, HarmonicData.qMinus, HarmonicData.rhsPlus, HarmonicData.rhsMinus, parameters,
    div_eq_mul_inv]; norm_num [basis_eval]

theorem qMinus2_binding (p : Point3) : ResponseCircuit.h116 p =
    HarmonicData.qMinus (parameters p) (HarmonicData.basis (2 : Anchor)) := by
  simp only [ResponseCircuit.h116, ResponseCircuit.h52, ResponseCircuit.h115, ResponseCircuit.h114,
    ResponseCircuit.h108, ResponseCircuit.h78, ResponseCircuit.h42, ResponseCircuit.h41,
    ResponseCircuit.h40, ResponseCircuit.h113, ResponseCircuit.h107, ResponseCircuit.h106,
    ResponseCircuit.h37, ResponseCircuit.h45, ResponseCircuit.h19, ResponseCircuit.h44,
    ResponseCircuit.h4, ResponseCircuit.h6, ResponseCircuit.h105, ResponseCircuit.h104,
    ResponseCircuit.h24, ResponseCircuit.h103, ResponseCircuit.h102, ResponseCircuit.h13,
    ResponseCircuit.h3, ResponseCircuit.h39, ResponseCircuit.h2, ResponseCircuit.h72,
    ResponseCircuit.h46, ResponseCircuit.h34, ResponseCircuit.h36, ResponseCircuit.h16,
    ResponseCircuit.h35, ResponseCircuit.h0, ResponseCircuit.h5, da_binding, db_binding, dc_binding,
    K_binding, L_binding, den_binding, HarmonicData.qMinus, HarmonicData.rhsPlus, HarmonicData.rhsMinus,
    parameters, div_eq_mul_inv]; norm_num [basis_eval]

theorem qMinus3_binding (p : Point3) : ResponseCircuit.h139 p =
    HarmonicData.qMinus (parameters p) (HarmonicData.basis (3 : Anchor)) := by
  simp only [ResponseCircuit.h139, ResponseCircuit.h52, ResponseCircuit.h138, ResponseCircuit.h137,
    ResponseCircuit.h131, ResponseCircuit.h105, ResponseCircuit.h104, ResponseCircuit.h103,
    ResponseCircuit.h102, ResponseCircuit.h136, ResponseCircuit.h130, ResponseCircuit.h129,
    ResponseCircuit.h93, ResponseCircuit.h13, ResponseCircuit.h45, ResponseCircuit.h19,
    ResponseCircuit.h44, ResponseCircuit.h4, ResponseCircuit.h6, ResponseCircuit.h78,
    ResponseCircuit.h42, ResponseCircuit.h24, ResponseCircuit.h41, ResponseCircuit.h40,
    ResponseCircuit.h3, ResponseCircuit.h39, ResponseCircuit.h2, ResponseCircuit.h72,
    ResponseCircuit.h46, ResponseCircuit.h34, ResponseCircuit.h36, ResponseCircuit.h16,
    ResponseCircuit.h35, ResponseCircuit.h0, ResponseCircuit.h5, da_binding, db_binding, dc_binding,
    K_binding, L_binding, den_binding, HarmonicData.qMinus, HarmonicData.rhsPlus, HarmonicData.rhsMinus,
    parameters, div_eq_mul_inv]; norm_num [basis_eval]

theorem qMinus4_binding (p : Point3) : ResponseCircuit.h155 p =
    HarmonicData.qMinus (parameters p) (HarmonicData.basis (4 : Anchor)) := by
  simp only [ResponseCircuit.h155, ResponseCircuit.h52, ResponseCircuit.h154, ResponseCircuit.h80,
    ResponseCircuit.h77, ResponseCircuit.h76, ResponseCircuit.h75, ResponseCircuit.h74,
    ResponseCircuit.h73, ResponseCircuit.h13, ResponseCircuit.h81, ResponseCircuit.h79,
    ResponseCircuit.h47, ResponseCircuit.h45, ResponseCircuit.h19, ResponseCircuit.h44,
    ResponseCircuit.h4, ResponseCircuit.h6, ResponseCircuit.h78, ResponseCircuit.h42,
    ResponseCircuit.h24, ResponseCircuit.h41, ResponseCircuit.h40, ResponseCircuit.h3,
    ResponseCircuit.h39, ResponseCircuit.h2, ResponseCircuit.h72, ResponseCircuit.h46,
    ResponseCircuit.h34, ResponseCircuit.h36, ResponseCircuit.h16, ResponseCircuit.h35,
    ResponseCircuit.h0, ResponseCircuit.h5, da_binding, db_binding, dc_binding, K_binding, L_binding,
    den_binding, HarmonicData.qMinus, HarmonicData.rhsPlus, HarmonicData.rhsMinus, parameters,
    div_eq_mul_inv]; norm_num [basis_eval]

theorem qMinus5_binding (p : Point3) : ResponseCircuit.h175 p =
    HarmonicData.qMinus (parameters p) (HarmonicData.basis (5 : Anchor)) := by
  simp only [ResponseCircuit.h175, ResponseCircuit.h52, ResponseCircuit.h174, ResponseCircuit.h170,
    ResponseCircuit.h171, ResponseCircuit.h169, ResponseCircuit.h47, ResponseCircuit.h46,
    ResponseCircuit.h45, ResponseCircuit.h19, ResponseCircuit.h44, ResponseCircuit.h4,
    ResponseCircuit.h6, ResponseCircuit.h168, ResponseCircuit.h42, ResponseCircuit.h24,
    ResponseCircuit.h41, ResponseCircuit.h40, ResponseCircuit.h3, ResponseCircuit.h39,
    ResponseCircuit.h2, ResponseCircuit.h167, ResponseCircuit.h93, ResponseCircuit.h13,
    ResponseCircuit.h34, ResponseCircuit.h36, ResponseCircuit.h16, ResponseCircuit.h35,
    ResponseCircuit.h0, ResponseCircuit.h5, da_binding, db_binding, dc_binding, K_binding, L_binding,
    den_binding, HarmonicData.qMinus, HarmonicData.rhsPlus, HarmonicData.rhsMinus, parameters,
    div_eq_mul_inv]; norm_num [basis_eval]

end
end DiskCovering.N6.Lower.Fan.Response
