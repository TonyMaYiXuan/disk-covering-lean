module

public import DiskCovering.N13.Root.Stationarity
public import DiskCovering.Energy.Graph.AnchorIsolation
meta import DiskCovering.N13.Root.AnchorMatrix
meta import DiskCovering.N13.Root.Checker
meta import DiskCovering.N13.Root.Input
meta import DiskCovering.N13.Root.Polynomial
meta import DiskCovering.N13.Root.Stationarity
meta import DiskCovering.Energy.Graph.AnchorIsolation

@[expose] public section

namespace DiskCovering.N13.Root.AnchorMatrix

open Energy.Graph.GramDomination
open scoped BigOperators

abbrev Rod := Fin 47
abbrev Anchor := Fin 9

def rodIndex (i : Rod) : Constraint := i.castAdd 9
def circleIndex (i : Anchor) : Constraint := Fin.natAdd 47 i

noncomputable def extension (d : Coordinate → ℝ) (i : Index) : ℝ :=
  Fin.addCases (motive := fun _ => ℝ) d (fun _ : Fin 57 => 0) i

noncomputable def curvature (e : Constraint) (d : Coordinate → ℝ) : ℝ :=
  rowRem (row (eqIndex e)) (extension d)

private theorem term_hessian (t : Term 119) (v : Index → ℝ) :
    quad (fun i j : Index => (halfHessian i j t : ℝ)) v = t.rem v := by
  cases t with
  | constant a => simp [quad, halfHessian, Term.rem]
  | linear a i => simp [quad, halfHessian, Term.rem]
  | quadratic a l r =>
    have pulse (l r : Index) (b : ℝ) :
        (∑ i, ∑ j, (if i = l ∧ j = r then b else 0) * v i * v j) = b*v l*v r := by
      have hi (i : Index) : (∑ j, (if i = l ∧ j = r then b else 0) * v i * v j) =
          if i = l then b*v i*v r else 0 := by
        by_cases h : i = l <;> simp [h, ite_mul]
      simp_rw [hi]
      simp
    have castPulse (i j l r : Index) :
        ((if i = l ∧ j = r then (a : ℚ)/2 else 0 : ℚ) : ℝ) =
          (if i = l ∧ j = r then (((a : ℚ)/2 : ℚ) : ℝ) else 0) := by
      by_cases h : i = l ∧ j = r <;> simp [h]
    simp only [quad, halfHessian, Rat.cast_add, castPulse, add_mul, Finset.sum_add_distrib]
    rw [pulse, pulse]
    have ha : ((a : ℚ) : ℝ) = (a : ℝ) := by norm_cast
    simp only [Term.rem, Rat.cast_div, ha, Rat.cast_ofNat]
    ring

private theorem poly_hessian (p : List (Term 119)) (v : Index → ℝ) :
    quad (fun i j : Index => (((p.map (halfHessian i j)).sum : ℚ) : ℝ)) v = rowRem p v := by
  induction p with
  | nil => simp [quad, rowRem]
  | cons t ts ih =>
    simp only [quad, List.map_cons, List.sum_cons, Rat.cast_add, add_mul,
      Finset.sum_add_distrib] at ⊢
    change quad (fun i j => (halfHessian i j t : ℝ)) v +
        quad (fun i j => (((ts.map (halfHessian i j)).sum : ℚ) : ℝ)) v = t.rem v + rowRem ts v
    rw [term_hessian, ih]

theorem curvature_quad (e : Constraint) (d : Coordinate → ℝ) :
    quad (fun i j => (halfHessianEntry e i j : ℝ)) d = curvature e d := by
  rw [curvature, ← poly_hessian]
  change _ = ∑ i : Fin (62+57), ∑ j : Fin (62+57), _ * extension d i * extension d j
  simp only [Fin.sum_univ_add, extension, Fin.addCases_left, Fin.addCases_right,
    zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  rfl

theorem evaluation_displaced (e : Constraint) (d : Coordinate → ℝ) :
    rowEval (row (eqIndex e)) (exactRoot+extension d) = action e d + curvature e d := by
  rw [row_expand, exactRoot_zero, zero_add]
  congr 1
  change (∑ j : Fin (62+57), _ * extension d j) = _
  simp only [Fin.sum_univ_add, extension, Fin.addCases_left, Fin.addCases_right,
    mul_zero, Finset.sum_const_zero, add_zero]
  rfl

private theorem sum_quad {κ : Type*} [Fintype κ] (f : κ → Coordinate → Coordinate → ℝ)
    (d : Coordinate → ℝ) :
    quad (fun i j => ∑ e, f e i j) d = ∑ e, quad (f e) d := by
  unfold quad
  simp_rw [Finset.sum_mul]
  calc
    _ = ∑ i, ∑ e, ∑ j, f e i j * d i * d j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem scalar_quad (c : ℝ) (f : Coordinate → Coordinate → ℝ) (d : Coordinate → ℝ) :
    quad (fun i j => c * f i j) d = c * quad f d := by
  simp only [quad, Finset.mul_sum, mul_assoc]

private theorem projection_binding :
    ∀ i j : Coordinate, penalty i j =
      (19/10000 : ℚ) * ∑ k : Anchor, halfHessianEntry (circleIndex k) i j := by native_decide

theorem energy (d : Coordinate → ℝ) :
    quad entry d = (∑ e, exactRoot (multiplierIndex e)*curvature e d) +
      148*(∑ e, diagonal e * (action e d)^2) -
      (19/10000)*(∑ k : Anchor, curvature (circleIndex k) d) := by
  let f (e : Constraint) (i j : Coordinate) :=
    exactRoot (multiplierIndex e) * (halfHessianEntry e i j : ℝ)
  let g (i j : Coordinate) := ∑ e : Constraint, diagonal e *
    rowPartial (row (eqIndex e)) exactRoot (geomIndex i) *
    rowPartial (row (eqIndex e)) exactRoot (geomIndex j)
  let p (i j : Coordinate) := ∑ k : Anchor, (halfHessianEntry (circleIndex k) i j : ℝ)
  have he (i j : Coordinate) : entry i j =
      ((∑ e, f e i j) + 148*g i j) - (19/10000)*p i j := by
    simp only [entry, f, g, p, Finset.sum_add_distrib, ← Finset.sum_mul, projection_binding,
      Rat.cast_mul, Rat.cast_sum, Rat.cast_div, Rat.cast_ofNat]
    ring
  have hf : quad (fun i j => ∑ e, f e i j) d =
      ∑ e, exactRoot (multiplierIndex e) * curvature e d := by
    rw [sum_quad]
    simp only [f, scalar_quad, curvature_quad]
  have hg := quad_gram_identity g (fun e i =>
    rowPartial (row (eqIndex e)) exactRoot (geomIndex i)) diagonal (fun _ _ => rfl) d
  have hp : quad p d = ∑ k : Anchor, curvature (circleIndex k) d := by
    simp only [p, sum_quad, curvature_quad]
  rw [show entry = _ from funext (fun i => funext (he i))]
  rw [quad_sub, scalar_quad, hp]
  have hsum (A B : Coordinate → Coordinate → ℝ) :
      quad (fun i j => A i j + B i j) d = quad A d + quad B d := by
    simp only [quad, add_mul, Finset.sum_add_distrib]
  rw [hsum, hf, scalar_quad, hg]
  rfl

end DiskCovering.N13.Root.AnchorMatrix
