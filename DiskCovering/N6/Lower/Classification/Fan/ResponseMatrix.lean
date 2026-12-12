module

public import DiskCovering.N6.Lower.Classification.Fan.ResponseBindings

@[expose] public section

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace DiskCovering.N6.Lower.Classification.Fan.Response
open Root (Point3)
open scoped BigOperators Matrix
noncomputable section

theorem T_binding (p : Point3) :
    DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.T p = DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) := by
  funext i j
  fin_cases i <;> fin_cases j
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h60 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (0 : Free) (0 : Anchor)
    simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h60, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h16, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h59, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h58,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h57, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h5, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h56, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h37,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h13, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h0, da_binding, qPlus0_binding,
      qMinus0_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, Matrix.cons_val_zero, parameters,
      div_eq_mul_inv]; norm_num [basis_eval]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h92 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (0 : Free) (1 : Anchor)
    simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h92, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h16, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h91, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h90,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h89, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h5, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h88, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h46,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h0, da_binding, qPlus1_binding, qMinus1_binding,
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, Matrix.cons_val_zero, parameters, div_eq_mul_inv]; norm_num [basis_eval]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h120 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (0 : Free) (2 : Anchor)
    simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h120, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h16, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h119, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h118,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h117, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h5, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h88, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h46,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h0, da_binding, qPlus2_binding, qMinus2_binding,
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, Matrix.cons_val_zero, parameters, div_eq_mul_inv]; norm_num [basis_eval]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h143 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (0 : Free) (3 : Anchor)
    simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h143, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h16, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h142, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h141,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h140, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h5, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h88, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h46,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h0, da_binding, qPlus3_binding, qMinus3_binding,
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, Matrix.cons_val_zero, parameters, div_eq_mul_inv]; norm_num [basis_eval]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h159 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (0 : Free) (4 : Anchor)
    simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h159, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h16, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h158, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h157,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h156, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h5, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h88, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h46,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h0, da_binding, qPlus4_binding, qMinus4_binding,
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, Matrix.cons_val_zero, parameters, div_eq_mul_inv]; norm_num [basis_eval]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h180 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (0 : Free) (5 : Anchor)
    simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h180, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h16, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h179, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h178,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h177, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h5, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h176, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h93,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h13, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h0, da_binding, qPlus5_binding,
      qMinus5_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, Matrix.cons_val_zero, parameters,
      div_eq_mul_inv]; norm_num [basis_eval]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h62 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (1 : Free) (0 : Anchor)
    simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h62, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h61, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h8, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h37,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h13, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, parameters,
      div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h94 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (1 : Free) (1 : Anchor)
    simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h94, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h61, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h8, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h93,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h13, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, parameters,
      div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h71 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (1 : Free) (2 : Anchor)
    simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h71, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h61, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h8, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h46,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h71 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (1 : Free) (3 : Anchor)
    simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h71, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h61, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h8, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h46,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h71 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (1 : Free) (4 : Anchor)
    simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h71, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h61, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h8, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h46,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h71 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (1 : Free) (5 : Anchor)
    simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h71, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h61, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h8, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h46,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h64 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (2 : Free) (0 : Anchor)
    simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h64, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h24, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h63, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h41,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h40, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h3, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h39, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h2, dc_binding, qPlus0_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve,
      parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h96 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (2 : Free) (1 : Anchor)
    simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h96, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h24, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h95, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h74,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h40, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h3, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h73,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h13, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h2, dc_binding, qPlus1_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix,
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h122 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (2 : Free) (2 : Anchor)
    simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h122, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h24, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h121, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h103,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h102, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h13, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h3, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h39,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h2, dc_binding, qPlus2_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix,
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h145 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (2 : Free) (3 : Anchor)
    simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h145, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h24, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h144, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h41,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h40, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h3, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h39, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h2, dc_binding, qPlus3_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve,
      parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h161 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (2 : Free) (4 : Anchor)
    simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h161, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h24, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h160, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h41,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h40, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h3, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h39, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h2, dc_binding, qPlus4_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve,
      parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h182 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (2 : Free) (5 : Anchor)
    simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h182, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h24, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h181, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h41,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h40, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h3, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h39, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h2, dc_binding, qPlus5_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve,
      parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h68 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (3 : Free) (0 : Anchor)
    simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h68, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h19, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h67, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h66,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h57, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h6, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h65, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h46,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h4, db_binding, qPlus0_binding, qMinus0_binding,
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h99 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (3 : Free) (1 : Anchor)
    simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h99, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h19, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h98, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h97,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h89, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h6, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h65, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h46,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h4, db_binding, qPlus1_binding, qMinus1_binding,
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h126 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (3 : Free) (2 : Anchor)
    simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h126, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h19, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h125, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h124,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h117, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h6, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h123, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h37,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h13, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h4, db_binding, qPlus2_binding,
      qMinus2_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h149 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (3 : Free) (3 : Anchor)
    simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h149, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h19, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h148, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h147,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h140, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h6, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h146, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h93,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h13, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h4, db_binding, qPlus3_binding,
      qMinus3_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h164 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (3 : Free) (4 : Anchor)
    simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h164, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h19, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h163, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h162,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h156, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h6, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h65, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h46,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h4, db_binding, qPlus4_binding, qMinus4_binding,
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h185 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (3 : Free) (5 : Anchor)
    simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h185, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h19, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h184, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h183,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h177, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h6, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h65, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h46,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h4, db_binding, qPlus5_binding, qMinus5_binding,
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h70 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (4 : Free) (0 : Anchor)
    simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h70, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h24, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h69, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h41,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h40, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h3, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h39, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h2, dc_binding, qMinus0_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve,
      parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h101 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (4 : Free) (1 : Anchor)
    simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h101, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h24, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h100, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h41,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h40, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h3, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h39, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h2, dc_binding, qMinus1_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve,
      parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h128 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (4 : Free) (2 : Anchor)
    simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h128, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h24, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h127, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h41,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h40, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h3, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h39, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h2, dc_binding, qMinus2_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve,
      parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h151 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (4 : Free) (3 : Anchor)
    simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h151, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h24, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h150, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h103,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h102, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h13, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h3, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h39,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h2, dc_binding, qMinus3_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix,
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h166 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (4 : Free) (4 : Anchor)
    simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h166, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h24, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h165, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h74,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h40, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h3, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h73,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h13, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h2, dc_binding, qMinus4_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix,
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h187 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (4 : Free) (5 : Anchor)
    simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h187, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h24, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h186, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h41,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h40, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h3, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h39, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h2, dc_binding, qMinus5_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve,
      parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h71 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (5 : Free) (0 : Anchor)
    simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h71, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h61, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h8, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h46,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h71 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (5 : Free) (1 : Anchor)
    simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h71, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h61, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h8, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h46,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h71 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (5 : Free) (2 : Anchor)
    simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h71, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h61, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h8, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h46,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h71 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (5 : Free) (3 : Anchor)
    simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h71, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h61, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h8, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h46,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h62 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (5 : Free) (4 : Anchor)
    simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h62, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h61, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h8, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h37,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h13, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, parameters,
      div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h94 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (5 : Free) (5 : Anchor)
    simp only [DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h94, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h61, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h8, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h93,
      DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h13, DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h34, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, parameters,
      div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h53 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (6 : Free) (0 : Anchor)
    simp only [qPlus0_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h83 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (6 : Free) (1 : Anchor)
    simp only [qPlus1_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h112 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (6 : Free) (2 : Anchor)
    simp only [qPlus2_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h135 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (6 : Free) (3 : Anchor)
    simp only [qPlus3_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h153 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (6 : Free) (4 : Anchor)
    simp only [qPlus4_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h173 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (6 : Free) (5 : Anchor)
    simp only [qPlus5_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h55 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (7 : Free) (0 : Anchor)
    simp only [qMinus0_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h87 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (7 : Free) (1 : Anchor)
    simp only [qMinus1_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h116 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (7 : Free) (2 : Anchor)
    simp only [qMinus2_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h139 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (7 : Free) (3 : Anchor)
    simp only [qMinus3_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h155 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (7 : Free) (4 : Anchor)
    simp only [qMinus4_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]
  · change DiskCovering.N6.Lower.Classification.Fan.ResponseCircuit.h175 p =
      DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix (parameters p) (7 : Free) (5 : Anchor)
    simp only [qMinus5_binding, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.matrix, DiskCovering.N6.Lower.Classification.Fan.HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]

end
end DiskCovering.N6.Lower.Classification.Fan.Response
