module

public import DiskCovering.N6.Lower.Fan.ResponseBindings

@[expose] public section

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace DiskCovering.N6.Lower.Fan.Response
open scoped BigOperators Matrix
noncomputable section

theorem T_binding (p : Point3) :
    ResponseCircuit.T p = HarmonicData.matrix (parameters p) := by
  funext i j
  fin_cases i <;> fin_cases j
  · change ResponseCircuit.h60 p =
      HarmonicData.matrix (parameters p) (0 : Free) (0 : Anchor)
    simp only [ResponseCircuit.h60, ResponseCircuit.h16, ResponseCircuit.h59, ResponseCircuit.h58,
      ResponseCircuit.h57, ResponseCircuit.h5, ResponseCircuit.h56, ResponseCircuit.h37,
      ResponseCircuit.h34, ResponseCircuit.h13, ResponseCircuit.h0, da_binding, qPlus0_binding,
      qMinus0_binding, HarmonicData.matrix, HarmonicData.solve, Matrix.cons_val_zero, parameters,
      div_eq_mul_inv]; norm_num [basis_eval]
  · change ResponseCircuit.h92 p =
      HarmonicData.matrix (parameters p) (0 : Free) (1 : Anchor)
    simp only [ResponseCircuit.h92, ResponseCircuit.h16, ResponseCircuit.h91, ResponseCircuit.h90,
      ResponseCircuit.h89, ResponseCircuit.h5, ResponseCircuit.h88, ResponseCircuit.h46,
      ResponseCircuit.h34, ResponseCircuit.h0, da_binding, qPlus1_binding, qMinus1_binding,
      HarmonicData.matrix, HarmonicData.solve, Matrix.cons_val_zero, parameters, div_eq_mul_inv]; norm_num [basis_eval]
  · change ResponseCircuit.h120 p =
      HarmonicData.matrix (parameters p) (0 : Free) (2 : Anchor)
    simp only [ResponseCircuit.h120, ResponseCircuit.h16, ResponseCircuit.h119, ResponseCircuit.h118,
      ResponseCircuit.h117, ResponseCircuit.h5, ResponseCircuit.h88, ResponseCircuit.h46,
      ResponseCircuit.h34, ResponseCircuit.h0, da_binding, qPlus2_binding, qMinus2_binding,
      HarmonicData.matrix, HarmonicData.solve, Matrix.cons_val_zero, parameters, div_eq_mul_inv]; norm_num [basis_eval]
  · change ResponseCircuit.h143 p =
      HarmonicData.matrix (parameters p) (0 : Free) (3 : Anchor)
    simp only [ResponseCircuit.h143, ResponseCircuit.h16, ResponseCircuit.h142, ResponseCircuit.h141,
      ResponseCircuit.h140, ResponseCircuit.h5, ResponseCircuit.h88, ResponseCircuit.h46,
      ResponseCircuit.h34, ResponseCircuit.h0, da_binding, qPlus3_binding, qMinus3_binding,
      HarmonicData.matrix, HarmonicData.solve, Matrix.cons_val_zero, parameters, div_eq_mul_inv]; norm_num [basis_eval]
  · change ResponseCircuit.h159 p =
      HarmonicData.matrix (parameters p) (0 : Free) (4 : Anchor)
    simp only [ResponseCircuit.h159, ResponseCircuit.h16, ResponseCircuit.h158, ResponseCircuit.h157,
      ResponseCircuit.h156, ResponseCircuit.h5, ResponseCircuit.h88, ResponseCircuit.h46,
      ResponseCircuit.h34, ResponseCircuit.h0, da_binding, qPlus4_binding, qMinus4_binding,
      HarmonicData.matrix, HarmonicData.solve, Matrix.cons_val_zero, parameters, div_eq_mul_inv]; norm_num [basis_eval]
  · change ResponseCircuit.h180 p =
      HarmonicData.matrix (parameters p) (0 : Free) (5 : Anchor)
    simp only [ResponseCircuit.h180, ResponseCircuit.h16, ResponseCircuit.h179, ResponseCircuit.h178,
      ResponseCircuit.h177, ResponseCircuit.h5, ResponseCircuit.h176, ResponseCircuit.h93,
      ResponseCircuit.h13, ResponseCircuit.h34, ResponseCircuit.h0, da_binding, qPlus5_binding,
      qMinus5_binding, HarmonicData.matrix, HarmonicData.solve, Matrix.cons_val_zero, parameters,
      div_eq_mul_inv]; norm_num [basis_eval]
  · change ResponseCircuit.h62 p =
      HarmonicData.matrix (parameters p) (1 : Free) (0 : Anchor)
    simp only [ResponseCircuit.h62, ResponseCircuit.h61, ResponseCircuit.h8, ResponseCircuit.h37,
      ResponseCircuit.h34, ResponseCircuit.h13, HarmonicData.matrix, HarmonicData.solve, parameters,
      div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change ResponseCircuit.h94 p =
      HarmonicData.matrix (parameters p) (1 : Free) (1 : Anchor)
    simp only [ResponseCircuit.h94, ResponseCircuit.h61, ResponseCircuit.h8, ResponseCircuit.h93,
      ResponseCircuit.h13, ResponseCircuit.h34, HarmonicData.matrix, HarmonicData.solve, parameters,
      div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change ResponseCircuit.h71 p =
      HarmonicData.matrix (parameters p) (1 : Free) (2 : Anchor)
    simp only [ResponseCircuit.h71, ResponseCircuit.h61, ResponseCircuit.h8, ResponseCircuit.h46,
      ResponseCircuit.h34, HarmonicData.matrix, HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change ResponseCircuit.h71 p =
      HarmonicData.matrix (parameters p) (1 : Free) (3 : Anchor)
    simp only [ResponseCircuit.h71, ResponseCircuit.h61, ResponseCircuit.h8, ResponseCircuit.h46,
      ResponseCircuit.h34, HarmonicData.matrix, HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change ResponseCircuit.h71 p =
      HarmonicData.matrix (parameters p) (1 : Free) (4 : Anchor)
    simp only [ResponseCircuit.h71, ResponseCircuit.h61, ResponseCircuit.h8, ResponseCircuit.h46,
      ResponseCircuit.h34, HarmonicData.matrix, HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change ResponseCircuit.h71 p =
      HarmonicData.matrix (parameters p) (1 : Free) (5 : Anchor)
    simp only [ResponseCircuit.h71, ResponseCircuit.h61, ResponseCircuit.h8, ResponseCircuit.h46,
      ResponseCircuit.h34, HarmonicData.matrix, HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change ResponseCircuit.h64 p =
      HarmonicData.matrix (parameters p) (2 : Free) (0 : Anchor)
    simp only [ResponseCircuit.h64, ResponseCircuit.h24, ResponseCircuit.h63, ResponseCircuit.h41,
      ResponseCircuit.h40, ResponseCircuit.h3, ResponseCircuit.h39, ResponseCircuit.h34,
      ResponseCircuit.h2, dc_binding, qPlus0_binding, HarmonicData.matrix, HarmonicData.solve,
      parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change ResponseCircuit.h96 p =
      HarmonicData.matrix (parameters p) (2 : Free) (1 : Anchor)
    simp only [ResponseCircuit.h96, ResponseCircuit.h24, ResponseCircuit.h95, ResponseCircuit.h74,
      ResponseCircuit.h40, ResponseCircuit.h34, ResponseCircuit.h3, ResponseCircuit.h73,
      ResponseCircuit.h13, ResponseCircuit.h2, dc_binding, qPlus1_binding, HarmonicData.matrix,
      HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change ResponseCircuit.h122 p =
      HarmonicData.matrix (parameters p) (2 : Free) (2 : Anchor)
    simp only [ResponseCircuit.h122, ResponseCircuit.h24, ResponseCircuit.h121, ResponseCircuit.h103,
      ResponseCircuit.h102, ResponseCircuit.h13, ResponseCircuit.h3, ResponseCircuit.h39,
      ResponseCircuit.h34, ResponseCircuit.h2, dc_binding, qPlus2_binding, HarmonicData.matrix,
      HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change ResponseCircuit.h145 p =
      HarmonicData.matrix (parameters p) (2 : Free) (3 : Anchor)
    simp only [ResponseCircuit.h145, ResponseCircuit.h24, ResponseCircuit.h144, ResponseCircuit.h41,
      ResponseCircuit.h40, ResponseCircuit.h3, ResponseCircuit.h39, ResponseCircuit.h34,
      ResponseCircuit.h2, dc_binding, qPlus3_binding, HarmonicData.matrix, HarmonicData.solve,
      parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change ResponseCircuit.h161 p =
      HarmonicData.matrix (parameters p) (2 : Free) (4 : Anchor)
    simp only [ResponseCircuit.h161, ResponseCircuit.h24, ResponseCircuit.h160, ResponseCircuit.h41,
      ResponseCircuit.h40, ResponseCircuit.h3, ResponseCircuit.h39, ResponseCircuit.h34,
      ResponseCircuit.h2, dc_binding, qPlus4_binding, HarmonicData.matrix, HarmonicData.solve,
      parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change ResponseCircuit.h182 p =
      HarmonicData.matrix (parameters p) (2 : Free) (5 : Anchor)
    simp only [ResponseCircuit.h182, ResponseCircuit.h24, ResponseCircuit.h181, ResponseCircuit.h41,
      ResponseCircuit.h40, ResponseCircuit.h3, ResponseCircuit.h39, ResponseCircuit.h34,
      ResponseCircuit.h2, dc_binding, qPlus5_binding, HarmonicData.matrix, HarmonicData.solve,
      parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change ResponseCircuit.h68 p =
      HarmonicData.matrix (parameters p) (3 : Free) (0 : Anchor)
    simp only [ResponseCircuit.h68, ResponseCircuit.h19, ResponseCircuit.h67, ResponseCircuit.h66,
      ResponseCircuit.h57, ResponseCircuit.h6, ResponseCircuit.h65, ResponseCircuit.h46,
      ResponseCircuit.h34, ResponseCircuit.h4, db_binding, qPlus0_binding, qMinus0_binding,
      HarmonicData.matrix, HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change ResponseCircuit.h99 p =
      HarmonicData.matrix (parameters p) (3 : Free) (1 : Anchor)
    simp only [ResponseCircuit.h99, ResponseCircuit.h19, ResponseCircuit.h98, ResponseCircuit.h97,
      ResponseCircuit.h89, ResponseCircuit.h6, ResponseCircuit.h65, ResponseCircuit.h46,
      ResponseCircuit.h34, ResponseCircuit.h4, db_binding, qPlus1_binding, qMinus1_binding,
      HarmonicData.matrix, HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change ResponseCircuit.h126 p =
      HarmonicData.matrix (parameters p) (3 : Free) (2 : Anchor)
    simp only [ResponseCircuit.h126, ResponseCircuit.h19, ResponseCircuit.h125, ResponseCircuit.h124,
      ResponseCircuit.h117, ResponseCircuit.h6, ResponseCircuit.h123, ResponseCircuit.h37,
      ResponseCircuit.h34, ResponseCircuit.h13, ResponseCircuit.h4, db_binding, qPlus2_binding,
      qMinus2_binding, HarmonicData.matrix, HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change ResponseCircuit.h149 p =
      HarmonicData.matrix (parameters p) (3 : Free) (3 : Anchor)
    simp only [ResponseCircuit.h149, ResponseCircuit.h19, ResponseCircuit.h148, ResponseCircuit.h147,
      ResponseCircuit.h140, ResponseCircuit.h6, ResponseCircuit.h146, ResponseCircuit.h93,
      ResponseCircuit.h13, ResponseCircuit.h34, ResponseCircuit.h4, db_binding, qPlus3_binding,
      qMinus3_binding, HarmonicData.matrix, HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change ResponseCircuit.h164 p =
      HarmonicData.matrix (parameters p) (3 : Free) (4 : Anchor)
    simp only [ResponseCircuit.h164, ResponseCircuit.h19, ResponseCircuit.h163, ResponseCircuit.h162,
      ResponseCircuit.h156, ResponseCircuit.h6, ResponseCircuit.h65, ResponseCircuit.h46,
      ResponseCircuit.h34, ResponseCircuit.h4, db_binding, qPlus4_binding, qMinus4_binding,
      HarmonicData.matrix, HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change ResponseCircuit.h185 p =
      HarmonicData.matrix (parameters p) (3 : Free) (5 : Anchor)
    simp only [ResponseCircuit.h185, ResponseCircuit.h19, ResponseCircuit.h184, ResponseCircuit.h183,
      ResponseCircuit.h177, ResponseCircuit.h6, ResponseCircuit.h65, ResponseCircuit.h46,
      ResponseCircuit.h34, ResponseCircuit.h4, db_binding, qPlus5_binding, qMinus5_binding,
      HarmonicData.matrix, HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change ResponseCircuit.h70 p =
      HarmonicData.matrix (parameters p) (4 : Free) (0 : Anchor)
    simp only [ResponseCircuit.h70, ResponseCircuit.h24, ResponseCircuit.h69, ResponseCircuit.h41,
      ResponseCircuit.h40, ResponseCircuit.h3, ResponseCircuit.h39, ResponseCircuit.h34,
      ResponseCircuit.h2, dc_binding, qMinus0_binding, HarmonicData.matrix, HarmonicData.solve,
      parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change ResponseCircuit.h101 p =
      HarmonicData.matrix (parameters p) (4 : Free) (1 : Anchor)
    simp only [ResponseCircuit.h101, ResponseCircuit.h24, ResponseCircuit.h100, ResponseCircuit.h41,
      ResponseCircuit.h40, ResponseCircuit.h3, ResponseCircuit.h39, ResponseCircuit.h34,
      ResponseCircuit.h2, dc_binding, qMinus1_binding, HarmonicData.matrix, HarmonicData.solve,
      parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change ResponseCircuit.h128 p =
      HarmonicData.matrix (parameters p) (4 : Free) (2 : Anchor)
    simp only [ResponseCircuit.h128, ResponseCircuit.h24, ResponseCircuit.h127, ResponseCircuit.h41,
      ResponseCircuit.h40, ResponseCircuit.h3, ResponseCircuit.h39, ResponseCircuit.h34,
      ResponseCircuit.h2, dc_binding, qMinus2_binding, HarmonicData.matrix, HarmonicData.solve,
      parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change ResponseCircuit.h151 p =
      HarmonicData.matrix (parameters p) (4 : Free) (3 : Anchor)
    simp only [ResponseCircuit.h151, ResponseCircuit.h24, ResponseCircuit.h150, ResponseCircuit.h103,
      ResponseCircuit.h102, ResponseCircuit.h13, ResponseCircuit.h3, ResponseCircuit.h39,
      ResponseCircuit.h34, ResponseCircuit.h2, dc_binding, qMinus3_binding, HarmonicData.matrix,
      HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change ResponseCircuit.h166 p =
      HarmonicData.matrix (parameters p) (4 : Free) (4 : Anchor)
    simp only [ResponseCircuit.h166, ResponseCircuit.h24, ResponseCircuit.h165, ResponseCircuit.h74,
      ResponseCircuit.h40, ResponseCircuit.h34, ResponseCircuit.h3, ResponseCircuit.h73,
      ResponseCircuit.h13, ResponseCircuit.h2, dc_binding, qMinus4_binding, HarmonicData.matrix,
      HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change ResponseCircuit.h187 p =
      HarmonicData.matrix (parameters p) (4 : Free) (5 : Anchor)
    simp only [ResponseCircuit.h187, ResponseCircuit.h24, ResponseCircuit.h186, ResponseCircuit.h41,
      ResponseCircuit.h40, ResponseCircuit.h3, ResponseCircuit.h39, ResponseCircuit.h34,
      ResponseCircuit.h2, dc_binding, qMinus5_binding, HarmonicData.matrix, HarmonicData.solve,
      parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change ResponseCircuit.h71 p =
      HarmonicData.matrix (parameters p) (5 : Free) (0 : Anchor)
    simp only [ResponseCircuit.h71, ResponseCircuit.h61, ResponseCircuit.h8, ResponseCircuit.h46,
      ResponseCircuit.h34, HarmonicData.matrix, HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change ResponseCircuit.h71 p =
      HarmonicData.matrix (parameters p) (5 : Free) (1 : Anchor)
    simp only [ResponseCircuit.h71, ResponseCircuit.h61, ResponseCircuit.h8, ResponseCircuit.h46,
      ResponseCircuit.h34, HarmonicData.matrix, HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change ResponseCircuit.h71 p =
      HarmonicData.matrix (parameters p) (5 : Free) (2 : Anchor)
    simp only [ResponseCircuit.h71, ResponseCircuit.h61, ResponseCircuit.h8, ResponseCircuit.h46,
      ResponseCircuit.h34, HarmonicData.matrix, HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change ResponseCircuit.h71 p =
      HarmonicData.matrix (parameters p) (5 : Free) (3 : Anchor)
    simp only [ResponseCircuit.h71, ResponseCircuit.h61, ResponseCircuit.h8, ResponseCircuit.h46,
      ResponseCircuit.h34, HarmonicData.matrix, HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change ResponseCircuit.h62 p =
      HarmonicData.matrix (parameters p) (5 : Free) (4 : Anchor)
    simp only [ResponseCircuit.h62, ResponseCircuit.h61, ResponseCircuit.h8, ResponseCircuit.h37,
      ResponseCircuit.h34, ResponseCircuit.h13, HarmonicData.matrix, HarmonicData.solve, parameters,
      div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change ResponseCircuit.h94 p =
      HarmonicData.matrix (parameters p) (5 : Free) (5 : Anchor)
    simp only [ResponseCircuit.h94, ResponseCircuit.h61, ResponseCircuit.h8, ResponseCircuit.h93,
      ResponseCircuit.h13, ResponseCircuit.h34, HarmonicData.matrix, HarmonicData.solve, parameters,
      div_eq_mul_inv]; dsimp only [Matrix.cons_val]; norm_num [basis_eval]
  · change ResponseCircuit.h53 p =
      HarmonicData.matrix (parameters p) (6 : Free) (0 : Anchor)
    simp only [qPlus0_binding, HarmonicData.matrix, HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]
  · change ResponseCircuit.h83 p =
      HarmonicData.matrix (parameters p) (6 : Free) (1 : Anchor)
    simp only [qPlus1_binding, HarmonicData.matrix, HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]
  · change ResponseCircuit.h112 p =
      HarmonicData.matrix (parameters p) (6 : Free) (2 : Anchor)
    simp only [qPlus2_binding, HarmonicData.matrix, HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]
  · change ResponseCircuit.h135 p =
      HarmonicData.matrix (parameters p) (6 : Free) (3 : Anchor)
    simp only [qPlus3_binding, HarmonicData.matrix, HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]
  · change ResponseCircuit.h153 p =
      HarmonicData.matrix (parameters p) (6 : Free) (4 : Anchor)
    simp only [qPlus4_binding, HarmonicData.matrix, HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]
  · change ResponseCircuit.h173 p =
      HarmonicData.matrix (parameters p) (6 : Free) (5 : Anchor)
    simp only [qPlus5_binding, HarmonicData.matrix, HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]
  · change ResponseCircuit.h55 p =
      HarmonicData.matrix (parameters p) (7 : Free) (0 : Anchor)
    simp only [qMinus0_binding, HarmonicData.matrix, HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]
  · change ResponseCircuit.h87 p =
      HarmonicData.matrix (parameters p) (7 : Free) (1 : Anchor)
    simp only [qMinus1_binding, HarmonicData.matrix, HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]
  · change ResponseCircuit.h116 p =
      HarmonicData.matrix (parameters p) (7 : Free) (2 : Anchor)
    simp only [qMinus2_binding, HarmonicData.matrix, HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]
  · change ResponseCircuit.h139 p =
      HarmonicData.matrix (parameters p) (7 : Free) (3 : Anchor)
    simp only [qMinus3_binding, HarmonicData.matrix, HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]
  · change ResponseCircuit.h155 p =
      HarmonicData.matrix (parameters p) (7 : Free) (4 : Anchor)
    simp only [qMinus4_binding, HarmonicData.matrix, HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]
  · change ResponseCircuit.h175 p =
      HarmonicData.matrix (parameters p) (7 : Free) (5 : Anchor)
    simp only [qMinus5_binding, HarmonicData.matrix, HarmonicData.solve, parameters, div_eq_mul_inv]; dsimp only [Matrix.cons_val]

end
end DiskCovering.N6.Lower.Fan.Response
