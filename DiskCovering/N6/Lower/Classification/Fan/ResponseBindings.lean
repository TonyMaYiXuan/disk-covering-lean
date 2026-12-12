module

public import DiskCovering.N6.Lower.Classification.Fan.HarmonicData
public import DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit
public import DiskCovering.N6.Lower.Classification.Fan.Stress

@[expose] public section

/-! Binding of the exact response circuit to the original fan graph.
No inverse approximation or perturbation premise remains. The normalized
and raw weights have precisely the same harmonic realizations. -/

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace DiskCovering.N6.Lower.Classification.Fan.Response
open Root (Point3)

open scoped BigOperators Matrix
noncomputable section

def parameters (p : Point3) : DiskCovering.N6.Lower.Classification.Fan.HarmonicData.Parameters :=
  ⟨DiskCovering.N6.Lower.Classification.Fan.StressCircuit.u p,DiskCovering.N6.Lower.Classification.Fan.StressCircuit.v p,DiskCovering.N6.Lower.Classification.Fan.StressCircuit.wc p,
   DiskCovering.N6.Lower.Classification.Fan.StressCircuit.xc p,DiskCovering.N6.Lower.Classification.Fan.StressCircuit.y p,DiskCovering.N6.Lower.Classification.Fan.StressCircuit.z p,DiskCovering.N6.Lower.Classification.Fan.StressCircuit.ell p⟩

/-- Basis lookup through the underlying bounded index. -/
theorem basis_eval (i j : Anchor) :
    DiskCovering.N6.Lower.Classification.Fan.HarmonicData.basis i j = if j.val = i.val then (1 : ℝ) else 0 := by
  simp only [DiskCovering.N6.Lower.Classification.Fan.HarmonicData.basis, Fin.ext_iff]

theorem da_binding (p : Point3) : DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h9 p =
    DiskCovering.N6.Lower.Classification.Fan.HarmonicData.da (parameters p) := by
  simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h9, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h8, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h7, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h5,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h0, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.da, parameters]; norm_num [basis_eval]; ring

theorem db_binding (p : Point3) : DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h11 p =
    DiskCovering.N6.Lower.Classification.Fan.HarmonicData.db (parameters p) := by
  simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h11, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h8, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h10, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h6,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h4, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.db, parameters]; norm_num [basis_eval]; ring

theorem dc_binding (p : Point3) : DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h14 p =
    DiskCovering.N6.Lower.Classification.Fan.HarmonicData.dc (parameters p) := by
  simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h14, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h13, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h12, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h3,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h2, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.dc, parameters]; norm_num [basis_eval]

theorem K_binding (p : Point3) : DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h21 p =
    DiskCovering.N6.Lower.Classification.Fan.HarmonicData.K (parameters p) := by
  simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h21, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h20, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h19, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h18,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h6, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h17, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h16, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h15,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h5, da_binding, db_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.K, parameters, div_eq_mul_inv, pow_two]

theorem L_binding (p : Point3) : DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h29 p =
    DiskCovering.N6.Lower.Classification.Fan.HarmonicData.L (parameters p) := by
  simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h29, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h28, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h27, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h26,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h25, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h24, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h23, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h13,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h22, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h6, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h5, dc_binding, K_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.L,
    parameters, div_eq_mul_inv, sub_eq_add_neg]; norm_num [basis_eval]

theorem den_binding (p : Point3) : DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h33 p =
    DiskCovering.N6.Lower.Classification.Fan.HarmonicData.denominator (parameters p) := by
  simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h33, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h32, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h31, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h30,
    K_binding, L_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.denominator, parameters, pow_two, sub_eq_add_neg]

theorem qPlus0_binding (p : Point3) : DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h53 p =
    DiskCovering.N6.Lower.Classification.Fan.HarmonicData.qPlus (parameters p) (DiskCovering.N6.Lower.Classification.Fan.HarmonicData.basis (0 : Anchor)) := by
  simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h53, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h52, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h51, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h50,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h49, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h48, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h47, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h46,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h45, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h19, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h44, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h4,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h6, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h43, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h42, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h24,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h41, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h40, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h3, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h39,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h2, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h38, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h37, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h13, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h36, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h16, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h35,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h0, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h5, da_binding, db_binding, dc_binding, K_binding, L_binding,
    den_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.qPlus, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.rhsPlus, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.rhsMinus, parameters,
    div_eq_mul_inv]; norm_num [basis_eval]

theorem qPlus1_binding (p : Point3) : DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h83 p =
    DiskCovering.N6.Lower.Classification.Fan.HarmonicData.qPlus (parameters p) (DiskCovering.N6.Lower.Classification.Fan.HarmonicData.basis (1 : Anchor)) := by
  simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h83, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h52, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h82, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h81,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h79, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h78, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h42, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h41,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h39, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h80, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h77, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h47,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h45, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h19, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h44, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h4,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h6, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h76, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h75, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h24,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h74, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h40, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h3, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h73,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h13, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h2, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h72, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h46,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h36, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h16, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h35,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h0, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h5, da_binding, db_binding, dc_binding, K_binding, L_binding,
    den_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.qPlus, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.rhsPlus, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.rhsMinus, parameters,
    div_eq_mul_inv]; norm_num [basis_eval]

theorem qPlus2_binding (p : Point3) : DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h112 p =
    DiskCovering.N6.Lower.Classification.Fan.HarmonicData.qPlus (parameters p) (DiskCovering.N6.Lower.Classification.Fan.HarmonicData.basis (2 : Anchor)) := by
  simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h112, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h52, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h111, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h110,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h108, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h78, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h42, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h41,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h40, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h109, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h107, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h106,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h37, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h45, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h19, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h44,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h4, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h6, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h105, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h104,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h24, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h103, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h102, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h13,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h3, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h39, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h2, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h72,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h46, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h36, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h16,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h35, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h0, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h5, da_binding, db_binding, dc_binding,
    K_binding, L_binding, den_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.qPlus, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.rhsPlus, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.rhsMinus,
    parameters, div_eq_mul_inv]; norm_num [basis_eval]

theorem qPlus3_binding (p : Point3) : DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h135 p =
    DiskCovering.N6.Lower.Classification.Fan.HarmonicData.qPlus (parameters p) (DiskCovering.N6.Lower.Classification.Fan.HarmonicData.basis (3 : Anchor)) := by
  simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h135, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h52, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h134, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h133,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h131, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h105, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h104, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h103,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h102, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h132, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h130, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h129,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h93, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h13, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h45, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h19,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h44, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h4, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h6, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h78,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h42, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h24, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h41, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h40,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h3, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h39, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h2, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h72,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h46, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h36, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h16,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h35, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h0, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h5, da_binding, db_binding, dc_binding,
    K_binding, L_binding, den_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.qPlus, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.rhsPlus, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.rhsMinus,
    parameters, div_eq_mul_inv]; norm_num [basis_eval]

theorem qPlus4_binding (p : Point3) : DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h153 p =
    DiskCovering.N6.Lower.Classification.Fan.HarmonicData.qPlus (parameters p) (DiskCovering.N6.Lower.Classification.Fan.HarmonicData.basis (4 : Anchor)) := by
  simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h153, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h52, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h152, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h84,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h77, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h76, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h75, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h74,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h73, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h13, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h85, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h79,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h47, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h45, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h19, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h44,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h4, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h6, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h78, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h42,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h24, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h41, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h40, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h3,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h39, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h2, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h72, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h46,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h36, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h16, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h35,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h0, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h5, da_binding, db_binding, dc_binding, K_binding, L_binding,
    den_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.qPlus, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.rhsPlus, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.rhsMinus, parameters,
    div_eq_mul_inv]; norm_num [basis_eval]

theorem qPlus5_binding (p : Point3) : DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h173 p =
    DiskCovering.N6.Lower.Classification.Fan.HarmonicData.qPlus (parameters p) (DiskCovering.N6.Lower.Classification.Fan.HarmonicData.basis (5 : Anchor)) := by
  simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h173, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h52, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h172, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h171,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h170, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h169, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h47, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h46,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h45, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h19, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h44, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h4,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h6, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h168, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h42, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h24,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h41, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h40, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h3, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h39,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h2, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h167, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h93, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h13,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h36, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h16, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h35,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h0, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h5, da_binding, db_binding, dc_binding, K_binding, L_binding,
    den_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.qPlus, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.rhsPlus, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.rhsMinus, parameters,
    div_eq_mul_inv]; norm_num [basis_eval]

theorem qMinus0_binding (p : Point3) : DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h55 p =
    DiskCovering.N6.Lower.Classification.Fan.HarmonicData.qMinus (parameters p) (DiskCovering.N6.Lower.Classification.Fan.HarmonicData.basis (0 : Anchor)) := by
  simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h55, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h52, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h54, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h49,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h50, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h48, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h47, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h46,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h45, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h19, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h44, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h4,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h6, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h43, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h42, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h24,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h41, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h40, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h3, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h39,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h2, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h38, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h37, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h13, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h36, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h16, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h35,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h0, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h5, da_binding, db_binding, dc_binding, K_binding, L_binding,
    den_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.qMinus, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.rhsPlus, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.rhsMinus, parameters,
    div_eq_mul_inv]; norm_num [basis_eval]

theorem qMinus1_binding (p : Point3) : DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h87 p =
    DiskCovering.N6.Lower.Classification.Fan.HarmonicData.qMinus (parameters p) (DiskCovering.N6.Lower.Classification.Fan.HarmonicData.basis (1 : Anchor)) := by
  simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h87, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h52, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h86, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h85,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h79, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h78, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h42, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h41,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h39, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h84, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h77, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h47,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h45, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h19, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h44, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h4,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h6, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h76, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h75, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h24,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h74, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h40, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h3, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h73,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h13, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h2, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h72, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h46,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h36, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h16, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h35,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h0, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h5, da_binding, db_binding, dc_binding, K_binding, L_binding,
    den_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.qMinus, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.rhsPlus, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.rhsMinus, parameters,
    div_eq_mul_inv]; norm_num [basis_eval]

theorem qMinus2_binding (p : Point3) : DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h116 p =
    DiskCovering.N6.Lower.Classification.Fan.HarmonicData.qMinus (parameters p) (DiskCovering.N6.Lower.Classification.Fan.HarmonicData.basis (2 : Anchor)) := by
  simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h116, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h52, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h115, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h114,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h108, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h78, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h42, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h41,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h40, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h113, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h107, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h106,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h37, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h45, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h19, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h44,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h4, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h6, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h105, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h104,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h24, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h103, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h102, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h13,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h3, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h39, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h2, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h72,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h46, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h36, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h16,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h35, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h0, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h5, da_binding, db_binding, dc_binding,
    K_binding, L_binding, den_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.qMinus, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.rhsPlus, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.rhsMinus,
    parameters, div_eq_mul_inv]; norm_num [basis_eval]

theorem qMinus3_binding (p : Point3) : DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h139 p =
    DiskCovering.N6.Lower.Classification.Fan.HarmonicData.qMinus (parameters p) (DiskCovering.N6.Lower.Classification.Fan.HarmonicData.basis (3 : Anchor)) := by
  simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h139, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h52, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h138, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h137,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h131, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h105, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h104, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h103,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h102, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h136, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h130, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h129,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h93, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h13, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h45, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h19,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h44, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h4, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h6, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h78,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h42, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h24, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h41, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h40,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h3, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h39, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h2, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h72,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h46, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h36, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h16,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h35, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h0, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h5, da_binding, db_binding, dc_binding,
    K_binding, L_binding, den_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.qMinus, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.rhsPlus, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.rhsMinus,
    parameters, div_eq_mul_inv]; norm_num [basis_eval]

theorem qMinus4_binding (p : Point3) : DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h155 p =
    DiskCovering.N6.Lower.Classification.Fan.HarmonicData.qMinus (parameters p) (DiskCovering.N6.Lower.Classification.Fan.HarmonicData.basis (4 : Anchor)) := by
  simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h155, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h52, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h154, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h80,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h77, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h76, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h75, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h74,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h73, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h13, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h81, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h79,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h47, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h45, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h19, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h44,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h4, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h6, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h78, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h42,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h24, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h41, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h40, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h3,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h39, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h2, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h72, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h46,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h36, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h16, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h35,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h0, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h5, da_binding, db_binding, dc_binding, K_binding, L_binding,
    den_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.qMinus, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.rhsPlus, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.rhsMinus, parameters,
    div_eq_mul_inv]; norm_num [basis_eval]

theorem qMinus5_binding (p : Point3) : DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h175 p =
    DiskCovering.N6.Lower.Classification.Fan.HarmonicData.qMinus (parameters p) (DiskCovering.N6.Lower.Classification.Fan.HarmonicData.basis (5 : Anchor)) := by
  simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h175, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h52, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h174, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h170,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h171, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h169, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h47, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h46,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h45, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h19, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h44, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h4,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h6, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h168, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h42, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h24,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h41, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h40, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h3, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h39,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h2, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h167, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h93, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h13,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h36, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h16, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h35,
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h0, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h5, da_binding, db_binding, dc_binding, K_binding, L_binding,
    den_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.qMinus, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.rhsPlus, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.rhsMinus, parameters,
    div_eq_mul_inv]; norm_num [basis_eval]

end
end DiskCovering.N6.Lower.Classification.Fan.Response
