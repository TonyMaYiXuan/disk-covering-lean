module

public import DiskCovering.N24.Configuration
public import DiskCovering.N24.Upper.Geometry
public import DiskCovering.Exact.Certificate.FinsetCheck
meta import DiskCovering.N24.Configuration
meta import DiskCovering.N24.Upper.Geometry
meta import DiskCovering.Exact.Certificate.FinsetCheck

@[expose] public section

namespace DiskCovering.N24.Root
open Geometry.Rod (orient)
open Geometry.Basic (cross dot sqNorm vsub)

private noncomputable def place (z : Root.Vector) (a : Root.EPoint) : Point :=
  (a.1.eval z, a.2.eval z)

private theorem eval_plus (a b : Root.Expr 42) (z : Root.Vector) :
    (a + b).eval z = a.eval z + b.eval z := rfl
private theorem eval_minus (a b : Root.Expr 42) (z : Root.Vector) :
    (a - b).eval z = a.eval z - b.eval z := by
  change a.eval z + -b.eval z = _
  exact (sub_eq_add_neg _ _).symm
private theorem eval_times (a b : Root.Expr 42) (z : Root.Vector) :
    (a * b).eval z = a.eval z * b.eval z := rfl
private theorem eval_one (z : Root.Vector) : (1 : Root.Expr 42).eval z = 1 := Rat.cast_one
private theorem eval_two (z : Root.Vector) : (2 : Root.Expr 42).eval z = 2 := by
  change ((2 : ℚ) : ℝ) = 2
  norm_num
private theorem eval_four (z : Root.Vector) : (4 : Root.Expr 42).eval z = 4 := by
  change ((4 : ℚ) : ℝ) = 4
  norm_num
private theorem eval_var (j : Fin 42) (z : Root.Vector) : (Root.Expr.var j).eval z = z j := rfl

private theorem eval_pair (a b : Root.EPoint) (z : Root.Vector) :
    (Root.pairE a b).eval z = Upper.pairResidual (place z a) (place z b) (z 23) := by
  simp only [Root.pairE, Root.dotE, Root.detE, Root.Expr.sq, eval_plus, eval_minus,
    eval_times, eval_one, eval_two, eval_four, eval_var, Upper.pairResidual, place, sqNorm, dot, cross]
  ring

private theorem eval_tri (a b c : Root.EPoint) (z : Root.Vector) :
    (Root.triE a b c).eval z = Upper.triResidual (place z a) (place z b) (place z c) (z 23) := by
  simp only [Root.triE, Root.dotE, Root.detE, Root.subE, Root.Expr.sq,
    eval_plus, eval_minus, eval_times, eval_four, eval_var, Upper.triResidual, place, sqDist, orient, cross, vsub]
  ring

private theorem scales_checked :
    (Finset.univ : Finset (Fin 18)).checkAll (fun k => decide (Root.contactScale k ≠ 0)) = true := by
  native_decide

private theorem scale_ne (k : Fin 18) : (Root.contactScale k : ℝ) ≠ 0 := by
  exact_mod_cast (of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp scales_checked k
    (Finset.mem_univ _)) : Root.contactScale k ≠ 0)

private theorem root_pair (k : Fin 18) (a b : Fin 24)
    (hr : Root.activeContact k = (a,b,none)) :
    Upper.pairResidual (centers a) (centers b) (Root.exactRoot 23) = 0 := by
  have h := Root.exactRoot_constraint k
  rw [Root.constraints, hr] at h
  change (Root.contactScale k : ℝ) *
    (Root.pairE (Root.centerExpr a) (Root.centerExpr b)).eval Root.exactRoot = 0 at h
  rw [eval_pair] at h
  exact (mul_eq_zero.mp h).resolve_left (scale_ne k)

private theorem root_tri (k : Fin 18) (a b c : Fin 24)
    (hr : Root.activeContact k = (a,b,some c)) :
    Upper.triResidual (centers a) (centers b) (centers c) (Root.exactRoot 23) = 0 := by
  have h := Root.exactRoot_constraint k
  rw [Root.constraints, hr] at h
  change (Root.contactScale k : ℝ) *
    (Root.triE (Root.centerExpr a) (Root.centerExpr b) (Root.centerExpr c)).eval Root.exactRoot = 0 at h
  rw [eval_tri] at h
  exact (mul_eq_zero.mp h).resolve_left (scale_ne k)

private noncomputable def flipY (p : Point) : Point := (p.1,-p.2)

private theorem pair_flip (a b : Point) (t : ℝ) :
    Upper.pairResidual (flipY a) (flipY b) t = Upper.pairResidual a b t := by
  dsimp [Upper.pairResidual, flipY, sqNorm, dot, cross]
  ring

private theorem tri_flip (a b c : Point) (t : ℝ) :
    Upper.triResidual (flipY a) (flipY b) (flipY c) t = Upper.triResidual a b c t := by
  dsimp [Upper.triResidual, flipY, sqDist, orient, cross, vsub]
  ring

private theorem pair_comm (a b : Point) (t : ℝ) :
    Upper.pairResidual a b t = Upper.pairResidual b a t := by
  dsimp [Upper.pairResidual, sqNorm, dot, cross]
  ring

private def reflected : Fin 24 → Fin 24 := (
  _root_.Matrix.vecCons (0) <|
  _root_.Matrix.vecCons (3) <|
  _root_.Matrix.vecCons (2) <|
  _root_.Matrix.vecCons (1) <|
  _root_.Matrix.vecCons (5) <|
  _root_.Matrix.vecCons (4) <|
  _root_.Matrix.vecCons (8) <|
  _root_.Matrix.vecCons (7) <|
  _root_.Matrix.vecCons (6) <|
  _root_.Matrix.vecCons (10) <|
  _root_.Matrix.vecCons (9) <|
  _root_.Matrix.vecCons (12) <|
  _root_.Matrix.vecCons (11) <|
  _root_.Matrix.vecCons (14) <|
  _root_.Matrix.vecCons (13) <|
  _root_.Matrix.vecCons (18) <|
  _root_.Matrix.vecCons (17) <|
  _root_.Matrix.vecCons (16) <|
  _root_.Matrix.vecCons (15) <|
  _root_.Matrix.vecCons (19) <|
  _root_.Matrix.vecCons (23) <|
  _root_.Matrix.vecCons (22) <|
  _root_.Matrix.vecCons (21) <|
  _root_.Matrix.vecCons (20) <|
  _root_.Matrix.vecEmpty)

private theorem centers_reflected (i : Fin 24) : centers (reflected i) = flipY (centers i) := by
  fin_cases i
  · exact Prod.ext rfl (show ((0 : ℚ) : ℝ) = -((0 : ℚ) : ℝ) by norm_num)
  · exact Prod.ext rfl (neg_neg (Root.exactRoot 4)).symm
  · exact Prod.ext rfl (show ((0 : ℚ) : ℝ) = -((0 : ℚ) : ℝ) by norm_num)
  · rfl
  · exact Prod.ext rfl (neg_neg (Root.exactRoot 6)).symm
  · rfl
  · rfl
  · exact Prod.ext rfl (show ((0 : ℚ) : ℝ) = -((0 : ℚ) : ℝ) by norm_num)
  · exact Prod.ext rfl (neg_neg (Root.exactRoot 8)).symm
  · rfl
  · exact Prod.ext rfl (neg_neg (Root.exactRoot 10)).symm
  · rfl
  · exact Prod.ext rfl (neg_neg (Root.exactRoot 12)).symm
  · exact Prod.ext rfl (neg_neg (Root.exactRoot 14)).symm
  · rfl
  · rfl
  · rfl
  · exact Prod.ext rfl (neg_neg (Root.exactRoot 18)).symm
  · exact Prod.ext rfl (neg_neg (Root.exactRoot 16)).symm
  · exact Prod.ext rfl (show ((0 : ℚ) : ℝ) = -((0 : ℚ) : ℝ) by norm_num)
  · exact Prod.ext rfl (neg_neg (Root.exactRoot 20)).symm
  · rfl
  · exact Prod.ext rfl (neg_neg (Root.exactRoot 22)).symm
  · rfl

private theorem pair_reflected (a b : Fin 24) (t : ℝ) :
    Upper.pairResidual (centers (reflected a)) (centers (reflected b)) t =
      Upper.pairResidual (centers a) (centers b) t := by
  rw [centers_reflected a, centers_reflected b, pair_flip]

private theorem tri_reflected (a b c : Fin 24) (t : ℝ) :
    Upper.triResidual (centers (reflected a)) (centers (reflected b)) (centers (reflected c)) t =
      Upper.triResidual (centers a) (centers b) (centers c) t := by
  rw [centers_reflected a, centers_reflected b, centers_reflected c, tri_flip]

theorem contact_9_16 : Upper.pairResidual (centers 9) (centers 16) (Root.exactRoot 23) = 0 :=
  root_pair 0 9 16 rfl

theorem contact_10_17 : Upper.pairResidual (centers 10) (centers 17) (Root.exactRoot 23) = 0 :=
  (pair_reflected 9 16 _).trans contact_9_16

theorem contact_9_19 : Upper.pairResidual (centers 9) (centers 19) (Root.exactRoot 23) = 0 :=
  root_pair 1 9 19 rfl

theorem contact_10_19 : Upper.pairResidual (centers 10) (centers 19) (Root.exactRoot 23) = 0 :=
  (pair_reflected 9 19 _).trans contact_9_19

theorem contact_11_12 : Upper.pairResidual (centers 11) (centers 12) (Root.exactRoot 23) = 0 :=
  root_pair 2 11 12 rfl

theorem contact_11_23 : Upper.pairResidual (centers 11) (centers 23) (Root.exactRoot 23) = 0 :=
  root_pair 3 11 23 rfl

theorem contact_12_20 : Upper.pairResidual (centers 12) (centers 20) (Root.exactRoot 23) = 0 :=
  (pair_reflected 11 23 _).trans contact_11_23

theorem contact_13_20 : Upper.pairResidual (centers 13) (centers 20) (Root.exactRoot 23) = 0 :=
  root_pair 4 13 20 rfl

theorem contact_14_23 : Upper.pairResidual (centers 14) (centers 23) (Root.exactRoot 23) = 0 :=
  (pair_reflected 13 20 _).trans contact_13_20

theorem contact_13_22 : Upper.pairResidual (centers 13) (centers 22) (Root.exactRoot 23) = 0 :=
  root_pair 5 13 22 rfl

theorem contact_14_21 : Upper.pairResidual (centers 14) (centers 21) (Root.exactRoot 23) = 0 :=
  (pair_reflected 13 22 _).trans contact_13_22

theorem contact_15_16 : Upper.pairResidual (centers 15) (centers 16) (Root.exactRoot 23) = 0 :=
  root_pair 6 15 16 rfl

theorem contact_17_18 : Upper.pairResidual (centers 17) (centers 18) (Root.exactRoot 23) = 0 :=
  (pair_comm (centers 17) (centers 18) _).trans ((pair_reflected 15 16 _).trans contact_15_16)

theorem contact_15_21 : Upper.pairResidual (centers 15) (centers 21) (Root.exactRoot 23) = 0 :=
  root_pair 7 15 21 rfl

theorem contact_18_22 : Upper.pairResidual (centers 18) (centers 22) (Root.exactRoot 23) = 0 :=
  (pair_reflected 15 21 _).trans contact_15_21

theorem contact_0_1_8 : Upper.triResidual (centers 0) (centers 1) (centers 8) (Root.exactRoot 23) = 0 :=
  root_tri 8 0 1 8 rfl

theorem contact_0_3_6 : Upper.triResidual (centers 0) (centers 3) (centers 6) (Root.exactRoot 23) = 0 :=
  (tri_reflected 0 1 8 _).trans contact_0_1_8

theorem contact_0_4_7 : Upper.triResidual (centers 0) (centers 4) (centers 7) (Root.exactRoot 23) = 0 :=
  root_tri 9 0 4 7 rfl

theorem contact_0_5_7 : Upper.triResidual (centers 0) (centers 5) (centers 7) (Root.exactRoot 23) = 0 :=
  (tri_reflected 0 4 7 _).trans contact_0_4_7

theorem contact_0_4_8 : Upper.triResidual (centers 0) (centers 4) (centers 8) (Root.exactRoot 23) = 0 :=
  root_tri 10 0 4 8 rfl

theorem contact_0_5_6 : Upper.triResidual (centers 0) (centers 5) (centers 6) (Root.exactRoot 23) = 0 :=
  (tri_reflected 0 4 8 _).trans contact_0_4_8

theorem contact_1_8_13 : Upper.triResidual (centers 1) (centers 8) (centers 13) (Root.exactRoot 23) = 0 :=
  root_tri 11 1 8 13 rfl

theorem contact_3_6_14 : Upper.triResidual (centers 3) (centers 6) (centers 14) (Root.exactRoot 23) = 0 :=
  (tri_reflected 1 8 13 _).trans contact_1_8_13

theorem contact_1_12_20 : Upper.triResidual (centers 1) (centers 12) (centers 20) (Root.exactRoot 23) = 0 :=
  root_tri 12 1 12 20 rfl

theorem contact_3_11_23 : Upper.triResidual (centers 3) (centers 11) (centers 23) (Root.exactRoot 23) = 0 :=
  (tri_reflected 1 12 20 _).trans contact_1_12_20

theorem contact_4_7_10 : Upper.triResidual (centers 4) (centers 7) (centers 10) (Root.exactRoot 23) = 0 :=
  root_tri 13 4 7 10 rfl

theorem contact_5_7_9 : Upper.triResidual (centers 5) (centers 7) (centers 9) (Root.exactRoot 23) = 0 :=
  (tri_reflected 4 7 10 _).trans contact_4_7_10

theorem contact_4_8_18 : Upper.triResidual (centers 4) (centers 8) (centers 18) (Root.exactRoot 23) = 0 :=
  root_tri 14 4 8 18 rfl

theorem contact_5_6_15 : Upper.triResidual (centers 5) (centers 6) (centers 15) (Root.exactRoot 23) = 0 :=
  (tri_reflected 4 8 18 _).trans contact_4_8_18

theorem contact_4_10_17 : Upper.triResidual (centers 4) (centers 10) (centers 17) (Root.exactRoot 23) = 0 :=
  root_tri 15 4 10 17 rfl

theorem contact_5_9_16 : Upper.triResidual (centers 5) (centers 9) (centers 16) (Root.exactRoot 23) = 0 :=
  (tri_reflected 4 10 17 _).trans contact_4_10_17

theorem contact_6_14_21 : Upper.triResidual (centers 6) (centers 14) (centers 21) (Root.exactRoot 23) = 0 :=
  root_tri 16 6 14 21 rfl

theorem contact_8_13_22 : Upper.triResidual (centers 8) (centers 13) (centers 22) (Root.exactRoot 23) = 0 :=
  (tri_reflected 6 14 21 _).trans contact_6_14_21

theorem contact_7_9_19 : Upper.triResidual (centers 7) (centers 9) (centers 19) (Root.exactRoot 23) = 0 :=
  root_tri 17 7 9 19 rfl

theorem contact_7_10_19 : Upper.triResidual (centers 7) (centers 10) (centers 19) (Root.exactRoot 23) = 0 :=
  (tri_reflected 7 9 19 _).trans contact_7_9_19

end DiskCovering.N24.Root
