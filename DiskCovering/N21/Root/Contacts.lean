module

public import DiskCovering.N21.Configuration
meta import DiskCovering.N21.Configuration
public import DiskCovering.N21.Root.Intervals
meta import DiskCovering.N21.Root.Intervals
public import DiskCovering.Geometry.Basic.GeneralPosition
meta import DiskCovering.Geometry.Basic.GeneralPosition

@[expose] public section

/-! Exact, same-root contact geometry.  Every equality below is a polynomial
consequence of a particular original KKT row.  Intervals are used only for
strict nonvanishing, never to infer an equality from an interval containing zero. -/

namespace DiskCovering.N21.Root.Upper
open Geometry.Basic (PerturbationCurve circumcenter sqDist_eq sqNorm vsub)
noncomputable section

attribute [local simp] Exact.Certificate.vecCons_eq_fastVecCons Exact.Certificate.fastVecCons

def trianglePolynomial (a b c : Point) (r : ℝ) : ℝ :=
  sqDist a b * sqDist a c * sqDist b c -
    4 * r^2 * (Geometry.Basic.cross (vsub b a) (vsub c a))^2

def boundaryNumerator (a b : Point) (r : ℝ) : Point :=
  let aa := (1 + sqNorm a - r^2) / 2
  let bb := (1 + sqNorm b - r^2) / 2
  (aa * b.2 - bb * a.2, a.1 * bb - b.1 * aa)

def boundaryPolynomial (a b : Point) (r : ℝ) : ℝ :=
  sqNorm (boundaryNumerator a b r) - (Geometry.Basic.cross a b)^2

def boundaryPointOf (a b : Point) (r : ℝ) : Point :=
  let d := Geometry.Basic.cross a b
  let m := boundaryNumerator a b r
  (m.1 / d, m.2 / d)

def trianglePoint (i j k : Fin 21) : Point := circumcenter (centers i) (centers j) (centers k)
def boundaryPoint (i j : Fin 21) : Point := boundaryPointOf (centers i) (centers j) radius

theorem circumradius_identity (a b c : Point)
    (hd : Geometry.Basic.cross (vsub b a) (vsub c a) ≠ 0) :
    4 * (Geometry.Basic.cross (vsub b a) (vsub c a))^2 *
      sqDist (circumcenter a b c) a = sqDist a b * sqDist a c * sqDist b c := by
  have hd2 : 2 * Geometry.Basic.cross (vsub b a) (vsub c a) ≠ 0 :=
    mul_ne_zero (by norm_num) hd
  dsimp [circumcenter, sqDist]
  field_simp [hd2]
  dsimp [sqNorm, vsub, Geometry.Basic.cross]
  ring

theorem triangle_contact_of_polynomial (a b c : Point) (r : ℝ)
    (hd : Geometry.Basic.cross (vsub b a) (vsub c a) ≠ 0)
    (he : trianglePolynomial a b c r = 0) :
    sqDist (circumcenter a b c) a = r^2 ∧
    sqDist (circumcenter a b c) b = r^2 ∧
    sqDist (circumcenter a b c) c = r^2 := by
  have hi := circumradius_identity a b c hd
  have hc := Geometry.Basic.PerturbationCurve.circum_equidistant a b c hd
  have hmul : 4 * (Geometry.Basic.cross (vsub b a) (vsub c a))^2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 hd)
  have ha : sqDist (circumcenter a b c) a = r^2 := by
    apply (mul_left_cancel₀ hmul)
    dsimp [trianglePolynomial] at he
    nlinarith only [hi, he]
  exact ⟨ha, hc.1.symm.trans ha, hc.2.symm.trans ha⟩

theorem boundary_contact_of_polynomial (a b : Point) (r : ℝ)
    (hd : Geometry.Basic.cross a b ≠ 0) (he : boundaryPolynomial a b r = 0) :
    sqNorm (boundaryPointOf a b r) = 1 ∧
    sqDist (boundaryPointOf a b r) a = r^2 ∧
    sqDist (boundaryPointOf a b r) b = r^2 := by
  have hunit : sqNorm (boundaryPointOf a b r) = 1 := by
    have hm : sqNorm (boundaryNumerator a b r) = (Geometry.Basic.cross a b)^2 :=
      sub_eq_zero.mp he
    dsimp [boundaryPointOf, sqNorm] at *
    rw [div_pow, div_pow, ← add_div, hm]
    exact div_self (pow_ne_zero 2 hd)
  have hda : Geometry.Basic.dot (boundaryPointOf a b r) a = (1 + sqNorm a - r^2) / 2 := by
    dsimp [boundaryPointOf, boundaryNumerator, Geometry.Basic.dot]
    field_simp [hd]
    dsimp [Geometry.Basic.cross]
    ring
  have hdb : Geometry.Basic.dot (boundaryPointOf a b r) b = (1 + sqNorm b - r^2) / 2 := by
    dsimp [boundaryPointOf, boundaryNumerator, Geometry.Basic.dot]
    field_simp [hd]
    dsimp [Geometry.Basic.cross]
    ring
  refine ⟨hunit, ?_, ?_⟩
  · rw [sqDist_eq, hunit, hda]; ring
  · rw [sqDist_eq, hunit, hdb]; ring

/-- Active triangles in the exact order used by the offline certificate generator. -/
def activeFace : Fin 14 → Fin 3 → Fin 21 :=
  ![![0, 1, 15], ![9, 10, 13], ![2, 3, 16], ![7, 8, 12],
    ![2, 15, 16], ![8, 12, 13], ![4, 11, 16], ![12, 18, 19],
    ![5, 6, 11], ![6, 18, 20], ![6, 11, 18], ![11, 17, 18],
    ![12, 13, 17], ![15, 16, 17]]

def faceConstraint : Fin 14 → Fin 15 := ![7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 13, 14, 14]

/-- Boundary contact labels in cyclic order, starting at `(1,0)`. -/
def contactPair : Fin 13 → Fin 2 → Fin 21 :=
  ![![0, 10], ![0, 1], ![1, 2], ![2, 3], ![3, 4], ![4, 5], ![5, 6],
    ![6, 20], ![19, 20], ![7, 19], ![7, 8], ![8, 9], ![9, 10]]

def pairConstraint : Fin 13 → Fin 15 := ![0, 1, 2, 3, 4, 5, 6, 6, 5, 4, 3, 2, 1]

def anchor (j : Fin 13) : Point :=
  if j = 0 then (1, 0) else boundaryPoint (contactPair j 0) (contactPair j 1)

def witness (f : Fin 14) : Point :=
  trianglePoint (activeFace f 0) (activeFace f 1) (activeFace f 2)

def faceDetExpr (f : Fin 14) : Root.Expr 36 :=
  Root.cross
    (Root.pointSub (Root.centerExpr (activeFace f 1)) (Root.centerExpr (activeFace f 0)))
    (Root.pointSub (Root.centerExpr (activeFace f 2)) (Root.centerExpr (activeFace f 0)))

def pairDetExpr (j : Fin 13) : Root.Expr 36 :=
  Root.cross (Root.centerExpr (contactPair j 0)) (Root.centerExpr (contactPair j 1))

def determinantCheck : Bool := decide (
  (∀ f : Fin 14, 0 < (faceDetExpr f).enclose.lo ∨ (faceDetExpr f).enclose.hi < 0) ∧
  (∀ j : Fin 13, j ≠ 0 →
    0 < (pairDetExpr j).enclose.lo ∨ (pairDetExpr j).enclose.hi < 0))

theorem actual_determinantCheck : determinantCheck = true := by native_decide

theorem determinant_conditions :
    (∀ f : Fin 14, 0 < (faceDetExpr f).enclose.lo ∨ (faceDetExpr f).enclose.hi < 0) ∧
    (∀ j : Fin 13, j ≠ 0 →
      0 < (pairDetExpr j).enclose.lo ∨ (pairDetExpr j).enclose.hi < 0) :=
  of_decide_eq_true actual_determinantCheck

theorem face_determinant_nonzero (f : Fin 14) :
    Geometry.Basic.cross (vsub (centers (activeFace f 1)) (centers (activeFace f 0)))
      (vsub (centers (activeFace f 2)) (centers (activeFace f 0))) ≠ 0 := by
  have h := Root.Expr.eval_nonzero (determinant_conditions.1 f)
  simpa [faceDetExpr, Root.cross, Root.pointSub, Root.Expr.eval,
    centers, Root.centersAt, vsub, Geometry.Basic.cross] using h

theorem pair_determinant_nonzero (j : Fin 13) (hj : j ≠ 0) :
    Geometry.Basic.cross (centers (contactPair j 0)) (centers (contactPair j 1)) ≠ 0 := by
  have h := Root.Expr.eval_nonzero (determinant_conditions.2 j hj)
  simpa [pairDetExpr, Root.cross, Root.Expr.eval,
    centers, Root.centersAt, Geometry.Basic.cross] using h

theorem root_triangle_polynomial (f : Fin 14) :
    trianglePolynomial (centers (activeFace f 0)) (centers (activeFace f 1))
      (centers (activeFace f 2)) radius = 0 := by
  have h := Root.exactRoot_constraint (faceConstraint f)
  fin_cases f <;>
    norm_num [faceConstraint, Root.constraints, Root.triangleConstraint, Root.dot,
      Root.cross, Root.pointSub, Root.Expr.sq, Root.Expr.eval, Root.radiusExpr,
      Root.centerExpr] at h <;>
    convert h using 1 <;>
    norm_num [trianglePolynomial, activeFace, centers, Root.centersAt,
      Root.centerExpr, Root.Expr.eval, radius, Root.radius, sqDist, vsub,
      Geometry.Basic.cross] <;> ring

theorem root_boundary_polynomial (j : Fin 13) (hj : j ≠ 0) :
    boundaryPolynomial (centers (contactPair j 0)) (centers (contactPair j 1)) radius = 0 := by
  have h := Root.exactRoot_constraint (pairConstraint j)
  fin_cases j <;> try {exact False.elim (hj rfl)}
  all_goals
    norm_num [pairConstraint, Root.constraints, Root.boundaryConstraint, Root.dot,
      Root.cross, Root.Expr.sq, Root.Expr.eval, Root.radiusExpr, Root.centerExpr] at h
    convert h using 1;
    norm_num [boundaryPolynomial, boundaryNumerator, contactPair, centers, Root.centersAt,
      Root.centerExpr, Root.Expr.eval, radius, Root.radius, sqNorm, Geometry.Basic.cross]; ring

theorem axis_contact : sqDist (1, 0) (centers 0) = radius^2 ∧
    sqDist (1, 0) (centers 10) = radius^2 := by
  have h := Root.exactRoot_constraint 0
  norm_num [Root.constraints, Root.axisConstraint, Root.centerExpr,
    Root.Expr.eval, Root.Expr.sq, Root.radiusExpr] at h
  constructor <;>
    norm_num [sqDist, centers, Root.centersAt, Root.centerExpr, Root.Expr.eval,
      radius, Root.radius] <;> nlinarith only [h]

theorem root_triangle_contact (f : Fin 14) (j : Fin 3) :
    sqDist (witness f) (centers (activeFace f j)) = radius^2 := by
  have h := triangle_contact_of_polynomial
    (centers (activeFace f 0)) (centers (activeFace f 1)) (centers (activeFace f 2))
    radius (face_determinant_nonzero f) (root_triangle_polynomial f)
  fin_cases j
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem root_boundary_contact (j : Fin 13) :
    sqNorm (anchor j) = 1 ∧
    sqDist (anchor j) (centers (contactPair j 0)) = radius^2 ∧
    sqDist (anchor j) (centers (contactPair j 1)) = radius^2 := by
  by_cases hj : j = 0
  · subst j
    simpa [anchor, contactPair, sqNorm] using
      (show (1 : ℝ)^2 + (0 : ℝ)^2 = 1 ∧
        sqDist (1, 0) (centers 0) = radius^2 ∧
        sqDist (1, 0) (centers 10) = radius^2 from ⟨by norm_num, axis_contact⟩)
  · simpa only [anchor, ite_eq_right hj, boundaryPoint] using
      boundary_contact_of_polynomial (centers (contactPair j 0))
        (centers (contactPair j 1)) radius
        (pair_determinant_nonzero j hj) (root_boundary_polynomial j hj)

end
end DiskCovering.N21.Root.Upper
