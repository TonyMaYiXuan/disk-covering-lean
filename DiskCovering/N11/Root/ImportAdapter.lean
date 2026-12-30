module

public import DiskCovering.Geometry.Circle.CircleIntersection
public import DiskCovering.N11.Root.ExactRoot
public import DiskCovering.Exact.Root.PolynomialModel
public import DiskCovering.N11.Root.ShapeData

@[expose] public section

namespace DiskCovering.N11.Root
open Geometry.Circle (circleDenominator mirror otherCirclePoint otherCirclePoint_incidence sqDist_mirror sqDist_mirror_axis sqDist_scale sqDist_sub_center sqNorm_mirror)
open Geometry.Basic (common_witness_covers sqNorm vsmul vsub)
noncomputable section

section RadiusBridge
open Exact.Root.IntervalHorner Exact.Interval.IntervalHorner

/-- Import adapter only: the covering target remains `radius`. -/
def inverseRadius : ℝ := 1/radius

theorem inverseRadius_positive : 0 < inverseRadius := one_div_pos.mpr radius_positive

theorem inverse_radius_equation : eval inverseRadiusCoeffs inverseRadius = 0 := by
  rw [inverse_coefficients]
  exact reciprocal_root radiusCoeffs radius_positive.ne' radius_equation

end RadiusBridge

structure Parameters where
  x : ℝ
  b : ℝ
  R : ℝ

namespace Parameters
open Geometry.Circle (circleDenominator mirror otherCirclePoint otherCirclePoint_incidence sqDist_mirror sqDist_mirror_axis sqDist_scale sqDist_sub_center sqNorm_mirror)
open Geometry.Basic (common_witness_covers sqNorm vsmul vsub)
def y (z : Parameters) : ℝ := Real.sqrt (1-z.x^2)
def e (z : Parameters) : ℝ := (z.R^2-z.b^2-1)/(2*z.b)
def f (z : Parameters) : ℝ := Real.sqrt (1-z.e^2)
def uMinus (z : Parameters) : Point := (z.x, -z.y)
def uPlus (z : Parameters) : Point := (z.x, z.y)
def q0 (z : Parameters) : Point := (z.b+z.e, z.f)
def c3 (z : Parameters) : Point := vsub z.q0 z.uMinus
def q1 (z : Parameters) : Point := otherCirclePoint z.R z.q0 z.uMinus
def h (z : Parameters) : ℝ := z.c3.1-z.q1.1
def d (z : Parameters) : ℝ := z.q1.2-z.c3.2
def uLast (z : Parameters) : Point := (z.h, z.d)
def c5 (z : Parameters) : Point := vsub z.q1 z.uPlus
def q2 (z : Parameters) : Point := otherCirclePoint z.R z.q1 z.uPlus
def c7 (z : Parameters) : Point := vsub z.q2 z.uLast
def q3 (z : Parameters) : Point := otherCirclePoint z.R z.q2 z.uLast
def a (z : Parameters) : ℝ := z.b-2*z.x
def c (z : Parameters) : ℝ := z.a-2*z.h
def left (z : Parameters) : ℝ := z.c-1
def g (z : Parameters) : ℝ := (z.left-z.R)/2
def v (z : Parameters) : ℝ := -z.g*(z.q3.1+z.R)/z.q3.2
def c0 (z : Parameters) : Point := (z.a, 0)
def c1 (z : Parameters) : Point := (z.b, 0)
def c2 (z : Parameters) : Point := (z.c, 0)
def c9 (z : Parameters) : Point := (z.g, z.v)
def p0 (z : Parameters) : Point := (z.a+z.x, z.y)
def p2 (z : Parameters) : Point := (z.a-z.h, z.d)
def p4 (z : Parameters) : Point := (z.a+z.e, z.f)
def p6 (z : Parameters) : Point := (z.c+z.e, z.f)
def p8 (z : Parameters) : Point := (z.left, 0)
def closure (z : Parameters) : ℝ :=
  2*(1-z.R*z.left)*z.q3.1+z.R*(z.left^2+z.R^2-2)

/-- Precisely the positive-square-root chart used by the offline certificate generator. -/
def Regular (z : Parameters) : Prop :=
  0 < z.R ∧ 0 ≤ 1-z.x^2 ∧ z.b ≠ 0 ∧ 0 ≤ 1-z.e^2 ∧
  circleDenominator z.R z.q0 z.uMinus ≠ 0 ∧
  circleDenominator z.R z.q1 z.uPlus ≠ 0 ∧
  circleDenominator z.R z.q2 z.uLast ≠ 0 ∧ z.q3.2 ≠ 0

def centers (z : Parameters) : Fin 11 → Point :=
  ![z.c0, z.c1, z.c2, z.c3, mirror z.c3, z.c5, mirror z.c5,
    z.c7, mirror z.c7, z.c9, mirror z.c9]

def anchors (z : Parameters) : Fin 9 → Point :=
  ![z.q0, z.q1, z.q2, z.q3, (-z.R,0), mirror z.q3,
    mirror z.q2, mirror z.q1, mirror z.q0]

def witnesses (z : Parameters) : Fin 9 → Point :=
  ![z.p0, mirror z.p0, z.p2, mirror z.p2, z.p4, mirror z.p4,
    z.p6, mirror z.p6, z.p8]

/-- Original 29-node order: anchors, centers, then interior witnesses. -/
def nodes (z : Parameters) : Fin 29 → Point :=
  (fun (i : Fin 29) => match i.val with | 0 => z.q0 | 1 => z.q1 | 2 => z.q2 | 3 => z.q3 | 4 => (-z.R,0) | 5 => mirror z.q3 | 6 => mirror z.q2 | 7 => mirror z.q1 | 8 => mirror z.q0 | 9 => z.c0 | 10 => z.c1 | 11 => z.c2 | 12 => z.c3 | 13 => mirror z.c3 | 14 => z.c5 | 15 => mirror z.c5 | 16 => z.c7 | 17 => mirror z.c7 | 18 => z.c9 | 19 => mirror z.c9 | 20 => z.p0 | 21 => mirror z.p0 | 22 => z.p2 | 23 => mirror z.p2 | 24 => z.p4 | 25 => mirror z.p4 | 26 => z.p6 | 27 => mirror z.p6 | _ => z.p8)

def normalizedCenters (z : Parameters) : Fin 11 → Point :=
  fun i => vsmul (1/z.R) (z.centers i)

def centerMirrorIndex : Fin 11 → Fin 11 := ![0,1,2,4,3,6,5,8,7,10,9]

theorem centers_reflection (z : Parameters) (i : Fin 11) :
    mirror (z.centers i) = z.centers (centerMirrorIndex i) := by
  fin_cases i <;> simp [centers, centerMirrorIndex, mirror, c0, c1, c2]

theorem normalized_centers_reflection (z : Parameters) (i : Fin 11) :
    mirror (z.normalizedCenters i) = z.normalizedCenters (centerMirrorIndex i) := by
  have hm (a : ℝ) (p : Point) : mirror (vsmul a p) = vsmul a (mirror p) := by
    ext <;> simp [mirror, vsmul]
  rw [normalizedCenters, hm, centers_reflection]
  rfl

theorem unit_vectors (z : Parameters) (hz : z.Regular) :
    sqNorm z.uMinus = 1 ∧ sqNorm z.uPlus = 1 ∧ z.e^2+z.f^2 = 1 := by
  have hy := Real.sq_sqrt hz.2.1
  have hf := Real.sq_sqrt hz.2.2.2.1
  change z.y^2 = 1-z.x^2 at hy
  change z.f^2 = 1-z.e^2 at hf
  dsimp [uMinus, uPlus, sqNorm]
  constructor
  · nlinarith only [hy]
  · constructor <;> nlinarith only [hy, hf]

theorem q0_outer (z : Parameters) (hz : z.Regular) : sqNorm z.q0 = z.R^2 := by
  have hf := (unit_vectors z hz).2.2
  have he : z.e*(2*z.b) = z.R^2-z.b^2-1 := by
    exact div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hz.2.2.1)
  dsimp [q0, sqNorm]
  nlinarith only [hf, he]

theorem outer_chain (z : Parameters) (hz : z.Regular) :
    sqNorm z.q1 = z.R^2 ∧ sqDist z.q1 z.c3 = 1 ∧
    sqNorm z.uLast = 1 ∧ sqNorm z.q2 = z.R^2 ∧ sqDist z.q2 z.c5 = 1 ∧
    sqNorm z.q3 = z.R^2 ∧ sqDist z.q3 z.c7 = 1 := by
  have hu := unit_vectors z hz
  have h1 := otherCirclePoint_incidence (q0_outer z hz) hu.1 hz.2.2.2.2.1
  change sqNorm z.q1 = z.R^2 ∧ sqDist z.q1 z.c3 = 1 at h1
  have hlast : sqNorm z.uLast = 1 := by
    dsimp [sqNorm, uLast, h, d, sqDist] at *
    nlinarith only [h1.2]
  have h2 := otherCirclePoint_incidence h1.1 hu.2.1 hz.2.2.2.2.2.1
  change sqNorm z.q2 = z.R^2 ∧ sqDist z.q2 z.c5 = 1 at h2
  have h3 := otherCirclePoint_incidence h2.1 hlast hz.2.2.2.2.2.2.1
  change sqNorm z.q3 = z.R^2 ∧ sqDist z.q3 z.c7 = 1 at h3
  exact ⟨h1.1,h1.2,hlast,h2.1,h2.2,h3.1,h3.2⟩

theorem anchors_on_outer_circle (z : Parameters) (hz : z.Regular) (i : Fin 9) :
    sqNorm (z.anchors i) = z.R^2 := by
  have h0 := q0_outer z hz
  have hc := outer_chain z hz
  fin_cases i <;> simp [anchors, sqNorm_mirror, h0, hc.1, hc.2.2.2.1,
    hc.2.2.2.2.2.1]
  simp [sqNorm]

/-- The final two centers close exactly when the actual closure equation vanishes. -/
theorem final_center_contacts (z : Parameters) (hz : z.Regular) (hG : z.closure = 0) :
    sqDist (-z.R,0) z.c9 = 1 ∧ sqDist z.p8 z.c9 = 1 ∧ sqDist z.q3 z.c9 = 1 := by
  have hq := (outer_chain z hz).2.2.2.2.2.1
  have hy : z.q3.2 ≠ 0 := hz.2.2.2.2.2.2.2
  have hid : 4*z.q3.2^2*(sqDist (-z.R,0) z.c9-1) =
      2*(z.q3.1+z.R)*z.closure +
      ((z.left+z.R)^2-4)*(sqNorm z.q3-z.R^2) := by
    dsimp [sqDist, c9, g, v, closure, sqNorm]
    field_simp [hy]
    ring
  simp only [hG, hq, sub_self, mul_zero, add_zero] at hid
  have hfirst : sqDist (-z.R,0) z.c9 = 1 := by
    have hn : 4*z.q3.2^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hy)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hid).resolve_left hn)
  have hp : sqDist z.p8 z.c9 = sqDist (-z.R,0) z.c9 := by
    dsimp [sqDist, p8, c9, g]
    ring
  have hv : z.v*z.q3.2 = -z.g*(z.q3.1+z.R) := div_mul_cancel₀ _ hy
  have hthird : sqDist z.q3 z.c9 = sqDist (-z.R,0) z.c9 := by
    dsimp [sqDist, sqNorm, c9] at *
    nlinarith only [hq, hv]
  exact ⟨hfirst,hp.trans hfirst,hthird.trans hfirst⟩

theorem c3_coordinates (z : Parameters) : z.c3 = (z.b+z.e-z.x, z.f+z.y) := by
  ext <;> dsimp [c3,q0,uMinus,vsub]
  ring

theorem c5_coordinates (z : Parameters) : z.c5 = (z.a+z.e-z.h, z.f+z.d) := by
  ext <;> dsimp [c5,c3,q0,uMinus,uPlus,vsub,a,h,d] <;> ring

theorem interior_contacts (z : Parameters) (hz : z.Regular) :
    (sqDist z.p0 z.c0 = 1 ∧ sqDist z.p0 z.c1 = 1 ∧ sqDist z.p0 z.c3 = 1) ∧
    (sqDist z.p2 z.c0 = 1 ∧ sqDist z.p2 z.c2 = 1 ∧ sqDist z.p2 z.c5 = 1) ∧
    (sqDist z.p4 z.c0 = 1 ∧ sqDist z.p4 z.c3 = 1 ∧ sqDist z.p4 z.c5 = 1) ∧
    (sqDist z.p6 z.c2 = 1 ∧ sqDist z.p6 z.c5 = 1 ∧ sqDist z.p6 z.c7 = 1) := by
  have hu := unit_vectors z hz
  have hc := outer_chain z hz
  have hxy : z.x^2+z.y^2 = 1 := by
    have h := hu.2.1
    simpa [uPlus,sqNorm] using h
  have hef := hu.2.2
  have hhd : z.h^2+z.d^2 = 1 := by
    simpa [sqNorm,uLast] using hc.2.2.1
  have hp6 : sqDist z.p6 z.c7 = sqDist z.q2 z.c5 := by
    have hp : z.p6 = vsub z.c5 z.uLast := by
      rw [c5_coordinates]
      ext <;> dsimp [p6,c,a,uLast,vsub] <;> ring
    rw [hp]
    dsimp [c7,sqDist,vsub]
    ring
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,hp6.trans hc.2.2.2.2.1⟩⟩
  all_goals try simp only [c3_coordinates, c5_coordinates]
  all_goals dsimp [p0,p2,p4,p6,c0,c1,c2,a,c,sqDist]
  all_goals nlinarith only [hxy,hef,hhd]

/-- All 45 rods in the exact imported topology, not a sample of contacts.
At `candidateParameters`, regularity is proved by
`RootCertificate11.candidateParameters_regular_of_check` (and on the jet chart
by `RootJet11.actual_regularity`), and closure is proved by
`RootDualClosureActual11.dualClosure_actual` together with
`RootJet11.scalar_closure_of_dual_closure`. -/
theorem all_source_contacts (z : Parameters) (hz : z.Regular) (hG : z.closure = 0)
    (i : Fin 45) :
    sqDist (z.nodes (sourceEdges i).1) (z.nodes (sourceEdges i).2) = 1 := by
  have hu := unit_vectors z hz
  have hc := outer_chain z hz
  have hf := final_center_contacts z hz hG
  have hp := interior_contacts z hz
  have hq0c1 : sqDist z.q0 z.c1 = 1 := by
    dsimp [q0,c1,sqDist]
    nlinarith only [hu.2.2]
  have hq0c3 : sqDist z.q0 z.c3 = 1 := by
    rw [c3,sqDist_sub_center,hu.1]
  have hq1c5 : sqDist z.q1 z.c5 = 1 := by
    rw [c5,sqDist_sub_center,hu.2.1]
  have hq2c7 : sqDist z.q2 z.c7 = 1 := by
    rw [c7,sqDist_sub_center,hc.2.2.1]
  have hm0 (p : Point) : sqDist (mirror p) z.c0 = sqDist p z.c0 :=
    sqDist_mirror_axis p z.a
  have hm1 (p : Point) : sqDist (mirror p) z.c1 = sqDist p z.c1 :=
    sqDist_mirror_axis p z.b
  have hm2 (p : Point) : sqDist (mirror p) z.c2 = sqDist p z.c2 :=
    sqDist_mirror_axis p z.c
  have hq4m : sqDist (-z.R,0) (mirror z.c9) = 1 := by
    have h := sqDist_mirror (-z.R,0) z.c9
    simp only [mirror, neg_zero] at h
    exact h.trans hf.1
  have hp8m : sqDist z.p8 (mirror z.c9) = 1 := by
    have h := sqDist_mirror z.p8 z.c9
    have hm : mirror z.p8 = z.p8 := by simp [p8,mirror]
    rw [hm] at h
    exact h.trans hf.2.1
  have hp8c2 : sqDist z.p8 z.c2 = 1 := by
    dsimp [p8,c2,left,sqDist]
    ring
  fin_cases i <;> simp [nodes,sourceEdges,sqDist_mirror,hm0,hm1,hm2,
    hq0c1,hq0c3,hq1c5,hq2c7,hc.2.1,hc.2.2.2.2.1,hc.2.2.2.2.2.2,
    hf.1,hf.2.1,hf.2.2,hq4m,hp8m,hp8c2,hp.1.1,hp.1.2.1,hp.1.2.2,
    hp.2.1.1,hp.2.1.2.1,hp.2.1.2.2,hp.2.2.1.1,hp.2.2.1.2.1,hp.2.2.1.2.2,
    hp.2.2.2.1,hp.2.2.2.2.1,hp.2.2.2.2.2]

theorem normalized_source_contacts (z : Parameters) (hz : z.Regular)
    (hG : z.closure = 0) (i : Fin 45) :
    sqDist (vsmul (1/z.R) (z.nodes (sourceEdges i).1))
      (vsmul (1/z.R) (z.nodes (sourceEdges i).2)) = (1/z.R)^2 := by
  rw [sqDist_scale,all_source_contacts z hz hG,mul_one]

theorem witness_face_contacts (z : Parameters) (hz : z.Regular)
    (hG : z.closure = 0) (k : Fin 9) (j : Fin 3) :
    sqDist (z.witnesses k) (z.centers (triangleFaces k j)) = 1 := by
  have h := all_source_contacts z hz hG
    (⟨18+3*k.val+j.val, by omega⟩ : Fin 45)
  fin_cases k <;> fin_cases j <;> exact h

/-- The actual nine center triangles, expressed with explicit barycentric weights. -/
def TriangleContains (z : Parameters) (k : Fin 9) (p : Point) : Prop :=
  ∃ w : Fin 3 → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
    (∑ j, w j * (z.centers (triangleFaces k j)).1) = p.1 ∧
    (∑ j, w j * (z.centers (triangleFaces k j)).2) = p.2

theorem triangle_covered (z : Parameters) (hz : z.Regular) (hG : z.closure = 0)
    (k : Fin 9) {p : Point} (hp : z.TriangleContains k p) :
    ∃ i : Fin 11, sqDist p (z.centers i) ≤ 1 := by
  obtain ⟨w,hw,hs,hx,hy⟩ := hp
  obtain ⟨j,_,hj⟩ := common_witness_covers Finset.univ w
    (fun j => z.centers (triangleFaces k j)) (z.witnesses k) p 1
    (fun j _ => hw j) hs hx hy
    (fun j _ => by rw [witness_face_contacts z hz hG k j]; norm_num)
  exact ⟨triangleFaces k j, by simpa using hj⟩

theorem normalized_triangle_covered (z : Parameters) (hz : z.Regular)
    (hG : z.closure = 0) (k : Fin 9) {p : Point} (hp : z.TriangleContains k p) :
    ∃ i : Fin 11, sqDist (vsmul (1/z.R) p) (z.normalizedCenters i) ≤ (1/z.R)^2 := by
  obtain ⟨i,hi⟩ := triangle_covered z hz hG k hp
  refine ⟨i, ?_⟩
  change sqDist (vsmul (1/z.R) p) (vsmul (1/z.R) (z.centers i)) ≤ (1/z.R)^2
  rw [sqDist_scale]
  simpa using mul_le_mul_of_nonneg_left hi (sq_nonneg (1/z.R))

/-- Normalization connects the actual centers to the project's disk-cover definition.
Coverage of the whole outer disk is explicit: contact rods alone do not imply it. -/
theorem normalized_covers (z : Parameters) (hR : 0 < z.R)
    (hcover : ∀ p : Point, sqNorm p ≤ z.R^2 → ∃ i, sqDist p (z.centers i) ≤ 1) :
    covers 11 z.normalizedCenters (1/z.R) := by
  refine ⟨(one_div_pos.mpr hR).le, ?_⟩
  intro p hp
  have hu : sqNorm p ≤ 1 := by simpa [inUnitDisk,sqDist,sqNorm] using hp
  have hs : sqNorm (vsmul z.R p) ≤ z.R^2 := by
    have hid : sqNorm (vsmul z.R p) = z.R^2*sqNorm p := by
      dsimp [sqNorm,vsmul]
      ring
    rw [hid]
    simpa using mul_le_mul_of_nonneg_left hu (sq_nonneg z.R)
  obtain ⟨i,hi⟩ := hcover (vsmul z.R p) hs
  have hid : vsmul (1/z.R) (vsmul z.R p) = p := by
    ext <;> dsimp [vsmul] <;> field_simp [hR.ne']
  refine ⟨i, ?_⟩
  have h := mul_le_mul_of_nonneg_left hi (sq_nonneg (1/z.R))
  rw [← sqDist_scale,hid,mul_one] at h
  exact h

end Parameters

/-- Actual shape expressions, not freely chosen center coordinates. -/
def candidateParameters : Parameters :=
  ⟨Exact.Interval.IntervalHorner.eval shapeXCoeffs inverseRadius /
      (1701*Exact.Interval.IntervalHorner.eval (Exact.Interval.IntervalHorner.derivativeCoeffs inverseRadiusCoeffs) inverseRadius),
   Exact.Interval.IntervalHorner.eval shapeBCoeffs inverseRadius /
      (105*Exact.Interval.IntervalHorner.eval (Exact.Interval.IntervalHorner.derivativeCoeffs inverseRadiusCoeffs) inverseRadius),
   inverseRadius⟩

def candidateCenters : Fin 11 → Point := candidateParameters.normalizedCenters

theorem candidate_outer_radius_positive : 0 < candidateParameters.R := inverseRadius_positive

theorem candidate_small_radius : 1/candidateParameters.R = radius := by
  change 1/(1/radius) = radius
  simp

theorem candidate_reflection (i : Fin 11) :
    mirror (candidateCenters i) = candidateCenters (Parameters.centerMirrorIndex i) :=
  Parameters.normalized_centers_reflection candidateParameters i

/-- The concrete upper-bound endpoint, once the remaining region-cover proof
has been supplied for this exact shape-defined configuration. -/
theorem candidate_covers_of_outer_cover
    (hcover : ∀ p : Point, sqNorm p ≤ candidateParameters.R^2 →
      ∃ i, sqDist p (candidateParameters.centers i) ≤ 1) :
    covers 11 candidateCenters radius := by
  have h := Parameters.normalized_covers candidateParameters
    candidate_outer_radius_positive hcover
  rw [candidate_small_radius] at h
  exact h

theorem candidate_feasible_of_outer_cover
    (hcover : ∀ p : Point, sqNorm p ≤ candidateParameters.R^2 →
      ∃ i, sqDist p (candidateParameters.centers i) ≤ 1) :
    feasible 11 radius := ⟨candidateCenters, candidate_covers_of_outer_cover hcover⟩


end
end DiskCovering.N11.Root
