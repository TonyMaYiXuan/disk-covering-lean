module

public import DiskCovering.N21.Upper.TriangleData
meta import DiskCovering.N21.Upper.TriangleData
public import DiskCovering.Geometry.Basic.TriangleCoverage
meta import DiskCovering.Geometry.Basic.TriangleCoverage

@[expose] public section

namespace DiskCovering.N21.Upper
open Root.Upper (activeFace circumradius_identity root_triangle_polynomial trianglePolynomial)
open Geometry.Basic (InTriangle PerturbationCurve circumcenter common_witness_covers cross dot vsub)
noncomputable section
open scoped BigOperators

attribute [local simp] Exact.Certificate.vecCons_eq_fastVecCons Exact.Certificate.fastVecCons

def fullDetExpr (f : Fin 27) : Root.Expr 36 :=
  Root.cross
    (Root.pointSub (Root.centerExpr (fullFace f 1)) (Root.centerExpr (fullFace f 0)))
    (Root.pointSub (Root.centerExpr (fullFace f 2)) (Root.centerExpr (fullFace f 0)))

def fullTriangleExpr (f : Fin 27) : Root.Expr 36 :=
  Root.triangleConstraint (fullFace f 0) (fullFace f 1) (fullFace f 2)

def triangleCheck : Bool := decide (
  (∀ f : Fin 27, 0 < (fullDetExpr f).enclose.lo) ∧
  (∀ f : Fin 27, fullContact f = none → (fullTriangleExpr f).enclose.hi < 0))

theorem actual_triangleCheck : triangleCheck = true := by native_decide

theorem triangle_conditions :
    (∀ f : Fin 27, 0 < (fullDetExpr f).enclose.lo) ∧
    (∀ f : Fin 27, fullContact f = none → (fullTriangleExpr f).enclose.hi < 0) :=
  of_decide_eq_true actual_triangleCheck

theorem full_orientation_positive (f : Fin 27) :
    0 < Geometry.Basic.cross (vsub (centers (fullFace f 1)) (centers (fullFace f 0)))
      (vsub (centers (fullFace f 2)) (centers (fullFace f 0))) := by
  have h := Root.Expr.eval_positive (triangle_conditions.1 f)
  simpa [fullDetExpr, Root.cross, Root.pointSub, Root.Expr.eval,
    centers, Root.centers, Root.centersAt, vsub, Geometry.Basic.cross] using h

theorem triangleExpr_value (i j k : Fin 21) :
    Root.Expr.eval (Root.triangleConstraint i j k) Root.exactRoot =
      trianglePolynomial (centers i) (centers j) (centers k) radius := by
  dsimp [Root.triangleConstraint, Root.dot, Root.cross, Root.pointSub, Root.Expr.eval,
    Root.Expr.sq, Root.radiusExpr, trianglePolynomial, centers, Root.centers, Root.centersAt,
    sqDist, vsub, Geometry.Basic.cross, radius, Root.radius]
  ring

theorem full_contact_polynomial (f : Fin 27) (a : Fin 14)
    (h : fullContact f = some a) :
    trianglePolynomial (centers (fullFace f 0)) (centers (fullFace f 1))
      (centers (fullFace f 2)) radius = 0 := by
  have ha := root_triangle_polynomial a
  fin_cases f <;> simp [fullContact] at h
  all_goals
    subst a
    convert ha using 1
    norm_num [fullFace, activeFace, trianglePolynomial, sqDist, vsub, Geometry.Basic.cross]
  all_goals ring

theorem full_polynomial_nonpos (f : Fin 27) :
    trianglePolynomial (centers (fullFace f 0)) (centers (fullFace f 1))
      (centers (fullFace f 2)) radius ≤ 0 := by
  cases h : fullContact f with
  | none =>
      have hp := Root.Expr.eval_negative (triangle_conditions.2 f h)
      simpa only [fullTriangleExpr, triangleExpr_value] using hp.le
  | some a => exact (full_contact_polynomial f a h).le

theorem full_circumradius_le (f : Fin 27) (j : Fin 3) :
    sqDist (circumcenter (centers (fullFace f 0)) (centers (fullFace f 1))
      (centers (fullFace f 2))) (centers (fullFace f j)) ≤ radius^2 := by
  let a := centers (fullFace f 0)
  let b := centers (fullFace f 1)
  let c := centers (fullFace f 2)
  have hd : 0 < Geometry.Basic.cross (vsub b a) (vsub c a) := full_orientation_positive f
  have hi := circumradius_identity a b c hd.ne'
  have hp := full_polynomial_nonpos f
  have he := Geometry.Basic.PerturbationCurve.circum_equidistant a b c hd.ne'
  have hfactor : 0 < 4 * (Geometry.Basic.cross (vsub b a) (vsub c a))^2 :=
    mul_pos (by norm_num) (sq_pos_of_pos hd)
  have h0 : sqDist (circumcenter a b c) a ≤ radius^2 := by
    apply (mul_le_mul_iff_right₀ hfactor).mp
    dsimp [trianglePolynomial] at hp
    nlinarith only [hi, hp]
  fin_cases j
  · exact h0
  · change sqDist (circumcenter a b c) b ≤ radius^2
    exact he.1 ▸ h0
  · change sqDist (circumcenter a b c) c ≤ radius^2
    exact he.2 ▸ h0

theorem full_triangle_covered (f : Fin 27) {p : Point}
    (hp : InTriangle (centers (fullFace f 0)) (centers (fullFace f 1))
      (centers (fullFace f 2)) p) : ∃ i : Fin 21, sqDist p (centers i) ≤ radius^2 := by
  obtain ⟨w, hw, hs, hx, hy⟩ := hp
  let c : Fin 3 → Point := fun j => centers (fullFace f j)
  have hc : ![centers (fullFace f 0), centers (fullFace f 1), centers (fullFace f 2)] = c := by
    funext j
    fin_cases j <;> rfl
  rw [hc] at hx hy
  obtain ⟨j, _, hj⟩ := common_witness_covers Finset.univ w c
    (circumcenter (c 0) (c 1) (c 2)) p radius
    (fun j _ => hw j) (by simpa using hs) (by simpa using hx)
    (by simpa using hy) (fun j _ => full_circumradius_le f j)
  exact ⟨fullFace f j, hj⟩

end
end DiskCovering.N21.Upper
