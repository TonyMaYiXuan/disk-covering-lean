module

public import DiskCovering.N21.Lower.Candidate.StressRoles
public import DiskCovering.N21.Root.ExpressionDerivatives

@[expose] public section

/-! Each original KKT row is normalized separately.  The role sums retain
the original reflection multiplicities and the two singleton faces. -/

namespace DiskCovering.N21.Lower.Candidate.Stress
open scoped BigOperators
open Root

@[simp] private theorem center_partial_x (i : Fin 21) (z : Vector) :
    (Expr.partialDerivative 20 (centerExpr i).1).eval z = 0 := by
  fin_cases i <;>
    norm_num [centerExpr, Expr.partialDerivative, Expr.eval, Fin.ext_iff,
      Exact.Certificate.vecCons_eq_fastVecCons, Exact.Certificate.fastVecCons]

@[simp] private theorem center_partial_y (i : Fin 21) (z : Vector) :
    (Expr.partialDerivative 20 (centerExpr i).2).eval z = 0 := by
  fin_cases i <;>
    norm_num [centerExpr, Expr.partialDerivative, Expr.eval, Fin.ext_iff,
      Exact.Certificate.vecCons_eq_fastVecCons, Exact.Certificate.fastVecCons]

private theorem axis_radius_partial (z : Vector) :
    (Expr.partialDerivative 20 axisConstraint).eval z = -2 * z 20 := by
  simp [axisConstraint, radiusExpr, Expr.sq]
  ring

private theorem triangle_radius_partial (i j k : Fin 21) (z : Vector) :
    (Expr.partialDerivative 20 (triangleConstraint i j k)).eval z =
      -8 * z 20 * ((Root.cross (pointSub (centerExpr j) (centerExpr i))
        (pointSub (centerExpr k) (centerExpr i))).eval z) ^ 2 := by
  simp [triangleConstraint, pointSub, Root.dot, Root.cross, radiusExpr, Expr.sq]
  ring

private theorem boundary_radius_partial (i j : Fin 21) (z : Vector) :
    (Expr.partialDerivative 20 (boundaryConstraint i j)).eval z =
      let a := centerExpr i;
      let b := centerExpr j;
      let aa := Expr.const (1 / 2) * (1 + Root.dot a a - Expr.sq radiusExpr);
      let bb := Expr.const (1 / 2) * (1 + Root.dot b b - Expr.sq radiusExpr);
      let m := (aa * b.2 - bb * a.2, a.1 * bb - b.1 * aa);
      (-2 * z 20 * (Root.cross m b + Root.cross a m).eval z) := by
  simp [boundaryConstraint, Root.dot, Root.cross, radiusExpr, Expr.sq]
  ring

abbrev TotalRole := Fin 14 ⊕ Fin 13

def constraintRoles : Fin 15 → List TotalRole := ![
  [.inr 0], [.inr 1, .inr 12], [.inr 2, .inr 11],
  [.inr 3, .inr 10], [.inr 4, .inr 9], [.inr 5, .inr 8], [.inr 6, .inr 7],
  [.inl 0, .inl 1], [.inl 2, .inl 3], [.inl 4, .inl 5],
  [.inl 6, .inl 7], [.inl 8, .inl 9], [.inl 10], [.inl 11], [.inl 12, .inl 13]]

def totalRoleExpr : TotalRole → Expr 36
  | .inl f => triangleTotalExpr f
  | .inr j => boundaryTotalExpr j

def constraintTotalExpr (h : Fin 15) : Expr 36 :=
  ((constraintRoles h).map totalRoleExpr).foldr (· + ·) 0

/-- All physical face and boundary totals occur exactly once in the original
fifteen KKT rows. This gate checks labels, not polynomial values. -/
theorem constraintRoles_partition :
    ((List.ofFn (fun f : Fin 14 => Sum.inl (β := Fin 13) f)) ++
      List.ofFn (fun j : Fin 13 => Sum.inr (α := Fin 14) j)).Perm
        (List.ofFn constraintRoles).flatten := by decide +kernel

private theorem eval_expr_sum (ps : List (Expr 36)) (z : Vector) :
    (ps.foldr (· + ·) 0).eval z = (ps.map (fun p => p.eval z)).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp [ih]

theorem role_totals_eq (z : Vector) :
    (∑ f : Fin 14, (triangleTotalExpr f).eval z) +
      (∑ j : Fin 13, (boundaryTotalExpr j).eval z) =
        ∑ h : Fin 15, (constraintTotalExpr h).eval z := by
  have h := (constraintRoles_partition.map (fun t => (totalRoleExpr t).eval z)).sum_eq
  simpa only [List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn,
    List.map_flatten, List.sum_flatten, Function.comp_def,
    constraintTotalExpr, eval_expr_sum, List.map_map, totalRoleExpr] using h

set_option maxHeartbeats 2000000 in
theorem constraint_total_normalizes (h : Fin 15) (z : Vector) :
    (constraintTotalExpr h).eval z +
      z ⟨21 + h.val, by omega⟩ * (Expr.partialDerivative 20 (constraints h)).eval z = 0 := by
  fin_cases h <;>
    norm_num [constraintTotalExpr, constraintRoles, totalRoleExpr,
      triangleTotalExpr, boundaryTotalExpr,
      DiskCovering.N21.Lower.Candidate.Data.activeFace, DiskCovering.N21.Lower.Candidate.Data.boundaryPair, Root.Upper.faceConstraint, Root.Upper.pairConstraint,
      multiplier, constraints, axis_radius_partial, boundary_radius_partial,
      triangle_radius_partial,
      pointSub, Root.dot, Root.cross, radiusExpr, centerExpr,
      Expr.sq, Expr.eval, Fin.ext_iff,
      Exact.Certificate.vecCons_eq_fastVecCons, Exact.Certificate.fastVecCons] <;> ring

theorem constraint_totals_cancel (z : Vector) :
    (∑ h : Fin 15, (constraintTotalExpr h).eval z) +
      (∑ h : Fin 15, z ⟨21 + h.val, by omega⟩ *
        (Expr.partialDerivative 20 (constraints h)).eval z) = 0 := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro h _
  exact constraint_total_normalizes h z

end DiskCovering.N21.Lower.Candidate.Stress
