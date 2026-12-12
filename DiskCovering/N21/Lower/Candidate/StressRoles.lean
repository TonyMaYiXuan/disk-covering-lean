module

public import DiskCovering.N21.Lower.Candidate.StressWeights
meta import DiskCovering.N21.Lower.Candidate.StressWeights

@[expose] public section

/-! Exact transport of the physical rods to full face and boundary roles. -/

namespace DiskCovering.N21.Lower.Candidate.Stress

open scoped BigOperators
open Root

abbrev RodRole := (Fin 14 × Fin 3) ⊕ (Fin 13 × Fin 2)

/-- The role is read from the original physical rod, with its original owner. -/
def rodRole (k : Fin 68) : RodRole :=
  let c := DiskCovering.N21.Lower.Candidate.Data.supportedCenter (DiskCovering.N21.Lower.Candidate.Data.rodCenterIndex k)
  let e := DiskCovering.N21.Lower.Candidate.Data.rodEndpoint k
  if h : e.val < 13 then
    let j : Fin 13 := ⟨e.val, h⟩
    .inr (j, if c = DiskCovering.N21.Lower.Candidate.Data.boundaryPair j 0 then 0 else 1)
  else
    let f : Fin 14 := ⟨e.val - 13, by omega⟩
    .inl (f, if c = DiskCovering.N21.Lower.Candidate.Data.activeFace f 0 then 0 else
      if c = DiskCovering.N21.Lower.Candidate.Data.activeFace f 1 then 1 else 2)

theorem rodRole_bijective : Function.Bijective rodRole := by native_decide

def roleWeightExpr : RodRole → Expr 36
  | .inl (f, j) => triangleWeightExpr f j
  | .inr (j, s) => boundaryWeightExpr j s

theorem weightExpr_role (k : Fin 68) : weightExpr k = roleWeightExpr (rodRole k) := by
  by_cases h : (DiskCovering.N21.Lower.Candidate.Data.rodEndpoint k).val < 13
  · simp only [weightExpr, rodRole, dite_eq_left h, roleWeightExpr]
  · simp only [weightExpr, rodRole, dite_eq_right h, roleWeightExpr]

theorem weight_sum_by_roles (z : Vector) :
    (∑ k : Fin 68, (weightExpr k).eval z) =
      (∑ f : Fin 14, ∑ j : Fin 3, (triangleWeightExpr f j).eval z) +
      (∑ j : Fin 13, ∑ s : Fin 2, (boundaryWeightExpr j s).eval z) := by
  let e : Fin 68 ≃ RodRole := Equiv.ofBijective rodRole rodRole_bijective
  calc
    _ = ∑ t : RodRole, (roleWeightExpr t).eval z :=
      Fintype.sum_equiv e _ _ (fun k => congrArg (fun p : Expr 36 => p.eval z)
        (weightExpr_role k))
    _ = _ := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]; rfl

/-- Summing a face's three barycentric coefficients cancels its numerator. -/
def triangleTotalExpr (f : Fin 14) : Expr 36 :=
  let a := centerExpr (DiskCovering.N21.Lower.Candidate.Data.activeFace f 0)
  let b := centerExpr (DiskCovering.N21.Lower.Candidate.Data.activeFace f 1)
  let c := centerExpr (DiskCovering.N21.Lower.Candidate.Data.activeFace f 2)
  let d := Root.cross (pointSub b a) (pointSub c a)
  let orbit : ℚ := if f = 10 ∨ f = 11 then 1 else 2
  2 * (Expr.const (4 / orbit) * radiusExpr * multiplier (Root.Upper.faceConstraint f)) * Expr.sq d

theorem triangle_weights_sum (f : Fin 14) (z : Vector) :
    (∑ j : Fin 3, (triangleWeightExpr f j).eval z) = (triangleTotalExpr f).eval z := by
  rw [Fin.sum_univ_three]
  simp only [triangleWeightExpr, triangleTotalExpr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Expr.sq,
    Expr.eval_sub, Expr.eval_mul, Expr.eval_ofNat]
  ring

def boundaryTotalExpr (j : Fin 13) : Expr 36 :=
  if j = 0 then 2 * radiusExpr * multiplier 0 else
  let a := centerExpr (DiskCovering.N21.Lower.Candidate.Data.boundaryPair j 0)
  let b := centerExpr (DiskCovering.N21.Lower.Candidate.Data.boundaryPair j 1)
  let aa := Expr.const (1 / 2) * (1 + Root.dot a a - Expr.sq radiusExpr)
  let bb := Expr.const (1 / 2) * (1 + Root.dot b b - Expr.sq radiusExpr)
  let m := (aa * b.2 - bb * a.2, a.1 * bb - b.1 * aa)
  (radiusExpr * multiplier (Root.Upper.pairConstraint j)) * (Root.cross m b + Root.cross a m)

theorem boundary_weights_sum (j : Fin 13) (z : Vector) :
    (∑ s : Fin 2, (boundaryWeightExpr j s).eval z) = (boundaryTotalExpr j).eval z := by
  by_cases h : j = 0
  all_goals
    rw [Fin.sum_univ_two]
    simp only [boundaryWeightExpr, boundaryTotalExpr, h, ite_true, ite_false,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Expr.eval_add, Expr.eval_mul, Expr.eval_ofNat]
    ring


private theorem eval_foldr_add {α : Type} (ids : List α)
    (term : α → Expr 36) (initial : Expr 36) (z : Vector) :
    (ids.foldr (fun k acc => term k + acc) initial).eval z =
      (ids.map (fun k => (term k).eval z)).sum + initial.eval z := by
  induction ids with
  | nil => simp
  | cons k ids ih =>
      simp only [List.foldr_cons, Expr.eval_add, ih, List.map_cons, List.sum_cons]
      ring

private theorem eval_var (i : Fin 36) (z : Vector) : (Expr.var i).eval z = z i := rfl

theorem stationarity_eval (z : Vector) :
    (stationarity 20).eval z =
      (∑ k : Fin 15, z ⟨21 + k.val, by omega⟩ *
        (Expr.partialDerivative 20 (constraints k)).eval z) + 1 := by
  have hv : (20 : Fin 21).val = 20 := rfl
  have hi : (⟨(20 : Fin 21).val, by omega⟩ : Fin 36) = 20 := rfl
  unfold stationarity
  rw [eval_foldr_add]
  simp only [List.finRange, List.map_ofFn, List.sum_ofFn, Function.comp_apply,
    Expr.eval_mul, eval_var, hv, ite_true, Expr.eval_ofNat,
    Nat.cast_one]; rfl


end DiskCovering.N21.Lower.Candidate.Stress
