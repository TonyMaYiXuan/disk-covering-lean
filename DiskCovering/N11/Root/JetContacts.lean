module

public import DiskCovering.N11.Root.Jet

@[expose] public section

/-!
All 45 exact contacts and all 9 outer-circle identities, in the dual ring.
The three reflection identities and one final-center defect replace a large
expanded contact trace.  This file has proof bodies for the entire structural
contact implication. RootJetBinding11 supplies the fixed actual chart's
scalar binding and regularity from the existing Root.Certificate bounds.
-/

namespace DiskCovering.N11.Root.RootJet11
open Geometry.Circle (mirror sqDist_mirror sqDist_mirror_axis sqDist_scale sqDist_sub_center sqNorm_mirror)
open Geometry.Basic (dot sqNorm)

open Lower.Exact.DualNormClosure
noncomputable section

namespace Chart
open Geometry.Circle (mirror sqDist_mirror sqDist_mirror_axis sqDist_scale sqDist_sub_center sqNorm_mirror)
open Geometry.Basic (dot sqNorm)

/-- These eight scalar conditions are directly supplied by the old positive
root enclosures.  Strict radicands are needed for the algebraic square-root
tangent, unlike the old purely scalar chart which only required ≥0. -/
structure Regular (z : Chart) : Prop where
  R_pos : 0 < z.R.fst
  y_radicand_pos : 0 < (1-z.x^2).fst
  b_ne : z.b.fst ≠ 0
  f_radicand_pos : 0 < (1-z.e^2).fst
  denominator0 : (z.R^2+1-2*dot z.q0 z.uMinus).fst ≠ 0
  denominator1 : (z.R^2+1-2*dot z.q1 z.uPlus).fst ≠ 0
  denominator2 : (z.R^2+1-2*dot z.q2 z.uLast).fst ≠ 0
  q3_height : z.q3.2.fst ≠ 0

theorem unit_vectors (z : Chart) (hz : z.Regular) :
    sqNorm z.uMinus = 1 ∧ sqNorm z.uPlus = 1 ∧ z.e^2+z.f^2 = 1 := by
  have hy : z.y^2 = 1-z.x^2 := sqrtJet_sq _ hz.y_radicand_pos
  have hf : z.f^2 = 1-z.e^2 := sqrtJet_sq _ hz.f_radicand_pos
  dsimp [uMinus, uPlus, sqNorm, Lower.Exact.QuadraticContact.sqNorm]
  constructor
  · linear_combination hy
  · constructor
    · linear_combination hy
    · linear_combination hf

theorem q0_outer (z : Chart) (hz : z.Regular) : sqNorm z.q0 = z.R^2 := by
  have hf := (unit_vectors z hz).2.2
  have hb : (2*z.b).fst ≠ 0 := by
    change (2 : ℝ)*z.b.fst ≠ 0
    exact mul_ne_zero (by norm_num) hz.b_ne
  have he : z.e*(2*z.b) = z.R^2-z.b^2-1 := by
    rw [e, mul_assoc, TrivSqZeroExt.inv_mul_cancel hb, mul_one]
  dsimp [q0, sqNorm, Lower.Exact.QuadraticContact.sqNorm]
  linear_combination hf + he

theorem outer_chain (z : Chart) (hz : z.Regular) :
    sqNorm z.q1 = z.R^2 ∧ sqDist z.q1 z.c3 = 1 ∧
    sqNorm z.uLast = 1 ∧ sqNorm z.q2 = z.R^2 ∧ sqDist z.q2 z.c5 = 1 ∧
    sqNorm z.q3 = z.R^2 ∧ sqDist z.q3 z.c7 = 1 := by
  have hu := unit_vectors z hz
  have h1 := Lower.Exact.QuadraticContact.jet_reflection_incidence z.R z.q0 z.uMinus
    (q0_outer z hz) hu.1 hz.denominator0
  change sqNorm z.q1 = z.R^2 ∧ sqDist z.q1 z.c3 = 1 at h1
  have hlast : sqNorm z.uLast = 1 := by
    calc
      sqNorm z.uLast = Lower.Exact.QuadraticContact.sqDist z.q1 z.c3 := by
        dsimp [sqNorm,Lower.Exact.QuadraticContact.sqNorm,uLast,h,d,sub,
          Lower.Exact.QuadraticContact.sub,Lower.Exact.QuadraticContact.sqDist]
        ring
      _ = 1 := h1.2
  have h2 := Lower.Exact.QuadraticContact.jet_reflection_incidence z.R z.q1 z.uPlus
    h1.1 hu.2.1 hz.denominator1
  change sqNorm z.q2 = z.R^2 ∧ sqDist z.q2 z.c5 = 1 at h2
  have h3 := Lower.Exact.QuadraticContact.jet_reflection_incidence z.R z.q2 z.uLast
    h2.1 hlast hz.denominator2
  change sqNorm z.q3 = z.R^2 ∧ sqDist z.q3 z.c7 = 1 at h3
  exact ⟨h1.1,h1.2,hlast,h2.1,h2.2,h3.1,h3.2⟩

theorem anchors_on_outer_circle (z : Chart) (hz : z.Regular) (i : Lower.Candidate.Anchor) :
    sqNorm (z.nodes (Lower.Candidate.anchorNode i)) = z.R^2 := by
  have h0 := q0_outer z hz
  have hc := outer_chain z hz
  fin_cases i <;> simp [nodes, Lower.Candidate.anchorNode, Lower.Exact.QuadraticContact.sqNorm_mirror,
    h0, hc.1, hc.2.2.2.1, hc.2.2.2.2.2.1]
  simp [sqNorm,Lower.Exact.QuadraticContact.sqNorm]

theorem final_center_contacts (z : Chart) (hz : z.Regular) (hG : z.closure = 0) :
    sqDist (-z.R,0) z.c9 = 1 ∧ sqDist z.p8 z.c9 = 1 ∧ sqDist z.q3 z.c9 = 1 := by
  have htwo : ((2 : Jet)⁻¹)*2 = 1 :=
    TrivSqZeroExt.inv_mul_cancel (by change (2 : ℝ) ≠ 0; norm_num)
  have hg : 2*z.g = z.left-z.R := by
    calc
      _ = (z.left-z.R)*((2 : Jet)⁻¹*2) := by dsimp [g]; ring
      _ = z.left-z.R := by rw [htwo, mul_one]
  have hv : z.v*z.q3.2 = -z.g*(z.q3.1+z.R) := by
    rw [v, mul_assoc, TrivSqZeroExt.inv_mul_cancel hz.q3_height, mul_one]
  exact Lower.Exact.QuadraticContact.jet_last_center_contacts z.q3.1 z.q3.2 z.R z.left z.g z.v
    hg hv (outer_chain z hz).2.2.2.2.2.1 hG hz.q3_height

theorem c3_coordinates (z : Chart) : z.c3 = (z.b+z.e-z.x, z.f+z.y) := by
  apply Prod.ext <;> dsimp [c3,q0,uMinus,sub,Lower.Exact.QuadraticContact.sub]; ring

theorem c5_coordinates (z : Chart) : z.c5 = (z.a+z.e-z.h, z.f+z.d) := by
  apply Prod.ext <;> dsimp [c5,c3,q0,uMinus,uPlus,sub,Lower.Exact.QuadraticContact.sub,a,h,d] <;> ring

theorem interior_contacts (z : Chart) (hz : z.Regular) :
    (sqDist z.p0 z.c0 = 1 ∧ sqDist z.p0 z.c1 = 1 ∧ sqDist z.p0 z.c3 = 1) ∧
    (sqDist z.p2 z.c0 = 1 ∧ sqDist z.p2 z.c2 = 1 ∧ sqDist z.p2 z.c5 = 1) ∧
    (sqDist z.p4 z.c0 = 1 ∧ sqDist z.p4 z.c3 = 1 ∧ sqDist z.p4 z.c5 = 1) ∧
    (sqDist z.p6 z.c2 = 1 ∧ sqDist z.p6 z.c5 = 1 ∧ sqDist z.p6 z.c7 = 1) := by
  have hu := unit_vectors z hz
  have hc := outer_chain z hz
  have hxy : z.x^2+z.y^2 = 1 := by
    simpa [uPlus,Lower.Exact.QuadraticContact.sqNorm] using hu.2.1
  have hef := hu.2.2
  have hhd : z.h^2+z.d^2 = 1 := by
    simpa [Lower.Exact.QuadraticContact.sqNorm,uLast] using hc.2.2.1
  have hp6 : sqDist z.p6 z.c7 = sqDist z.q2 z.c5 := by
    have hp : z.p6 = sub z.c5 z.uLast := by
      rw [c5_coordinates]
      apply Prod.ext <;> dsimp [p6,c,a,uLast,sub,Lower.Exact.QuadraticContact.sub] <;> ring
    rw [hp]
    dsimp [c7,sqDist,Lower.Exact.QuadraticContact.sqDist,sub,Lower.Exact.QuadraticContact.sub]
    ring
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,hp6.trans hc.2.2.2.2.1⟩⟩
  all_goals try simp only [c3_coordinates, c5_coordinates]
  all_goals dsimp [p0,p2,p4,p6,c0,c1,c2,a,c,sqDist,Lower.Exact.QuadraticContact.sqDist]
  all_goals first
    | linear_combination hxy
    | linear_combination hef
    | linear_combination hhd

/-- The fixed actual graph is read from sourceEdges; no duplicate edge table
is trusted by this structural proof. -/
theorem all_source_contacts (z : Chart) (hz : z.Regular) (hG : z.closure = 0)
    (i : Lower.Candidate.Edge) :
    sqDist (z.nodes (Lower.Candidate.edges i).1) (z.nodes (Lower.Candidate.edges i).2) = 1 := by
  have hu := unit_vectors z hz
  have hc := outer_chain z hz
  have hf := final_center_contacts z hz hG
  have hp := interior_contacts z hz
  have hq0c1 : sqDist z.q0 z.c1 = 1 := by
    dsimp [q0,c1,sqDist,Lower.Exact.QuadraticContact.sqDist]
    linear_combination hu.2.2
  have hq0c3 : sqDist z.q0 z.c3 = 1 := by
    change Lower.Exact.QuadraticContact.sqDist z.q0 (Lower.Exact.QuadraticContact.sub z.q0 z.uMinus) = 1
    rw [Lower.Exact.QuadraticContact.sqDist_sub_center]
    exact hu.1
  have hq1c5 : sqDist z.q1 z.c5 = 1 := by
    change Lower.Exact.QuadraticContact.sqDist z.q1 (Lower.Exact.QuadraticContact.sub z.q1 z.uPlus) = 1
    rw [Lower.Exact.QuadraticContact.sqDist_sub_center]
    exact hu.2.1
  have hq2c7 : sqDist z.q2 z.c7 = 1 := by
    change Lower.Exact.QuadraticContact.sqDist z.q2 (Lower.Exact.QuadraticContact.sub z.q2 z.uLast) = 1
    rw [Lower.Exact.QuadraticContact.sqDist_sub_center]
    exact hc.2.2.1
  have hm0 (p : JPoint) : sqDist (mirror p) z.c0 = sqDist p z.c0 :=
    Lower.Exact.QuadraticContact.sqDist_mirror_axis p z.a
  have hm1 (p : JPoint) : sqDist (mirror p) z.c1 = sqDist p z.c1 :=
    Lower.Exact.QuadraticContact.sqDist_mirror_axis p z.b
  have hm2 (p : JPoint) : sqDist (mirror p) z.c2 = sqDist p z.c2 :=
    Lower.Exact.QuadraticContact.sqDist_mirror_axis p z.c
  have hq4m : sqDist (-z.R,0) (mirror z.c9) = 1 := by
    have h := Lower.Exact.QuadraticContact.sqDist_mirror (-z.R,0) z.c9
    simp only [Lower.Exact.QuadraticContact.mirror, neg_zero] at h
    exact h.trans hf.1
  have hp8m : sqDist z.p8 (mirror z.c9) = 1 := by
    have h := Lower.Exact.QuadraticContact.sqDist_mirror z.p8 z.c9
    have hm : Lower.Exact.QuadraticContact.mirror z.p8 = z.p8 := by
      simp [p8,Lower.Exact.QuadraticContact.mirror]
    rw [hm] at h
    exact h.trans hf.2.1
  have hp8c2 : sqDist z.p8 z.c2 = 1 := by
    norm_num [p8,c2,left,Lower.Exact.QuadraticContact.sqDist]
  fin_cases i <;> simp [nodes,Lower.Candidate.edges,sourceEdges,Lower.Exact.QuadraticContact.sqDist_mirror,hm0,hm1,hm2,
    hq0c1,hq0c3,hq1c5,hq2c7,hc.2.1,hc.2.2.2.2.1,hc.2.2.2.2.2.2,
    hf.1,hf.2.1,hf.2.2,hq4m,hp8m,hp8c2,hp.1.1,hp.1.2.1,hp.1.2.2,
    hp.2.1.1,hp.2.1.2.1,hp.2.1.2.2,hp.2.2.1.1,hp.2.2.1.2.1,hp.2.2.1.2.2,
    hp.2.2.2.1,hp.2.2.2.2.1,hp.2.2.2.2.2]

theorem normalized_source_contacts (z : Chart) (hz : z.Regular)
    (hG : z.closure = 0) (i : Lower.Candidate.Edge) :
    sqDist (z.normalizedNodes (Lower.Candidate.edges i).1)
      (z.normalizedNodes (Lower.Candidate.edges i).2) = (z.R⁻¹)^2 := by
  change Lower.Exact.QuadraticContact.sqDist
    (Lower.Exact.QuadraticContact.scale z.R⁻¹ (z.nodes (Lower.Candidate.edges i).1))
    (Lower.Exact.QuadraticContact.scale z.R⁻¹ (z.nodes (Lower.Candidate.edges i).2)) = (z.R⁻¹)^2
  rw [Lower.Exact.QuadraticContact.sqDist_scale]
  have hcontact := all_source_contacts z hz hG i
  change Lower.Exact.QuadraticContact.sqDist (z.nodes (Lower.Candidate.edges i).1)
    (z.nodes (Lower.Candidate.edges i).2) = 1 at hcontact
  rw [hcontact,mul_one]

theorem normalized_anchors (z : Chart) (hz : z.Regular) (i : Lower.Candidate.Anchor) :
    sqNorm (z.normalizedNodes (Lower.Candidate.anchorNode i)) = 1 := by
  change Lower.Exact.QuadraticContact.sqNorm
    (Lower.Exact.QuadraticContact.scale z.R⁻¹ (z.nodes (Lower.Candidate.anchorNode i))) = 1
  rw [Lower.Exact.QuadraticContact.sqNorm_scale]
  have hanchor := anchors_on_outer_circle z hz i
  change Lower.Exact.QuadraticContact.sqNorm (z.nodes (Lower.Candidate.anchorNode i)) = z.R^2 at hanchor
  rw [hanchor,← mul_pow,
    TrivSqZeroExt.inv_mul_cancel hz.R_pos.ne',one_pow]

end Chart

/-- This fixed interface is discharged by RootJetBinding11.actual_regularity:
fst is a ring map and the old enclosures prove all eight strict tests. -/
def ActualRegularityGoal : Prop := ∀ direction : Fin 2, (actual direction).Regular

theorem actual_inverse_radius (direction : Fin 2) :
    ((actual direction).R)⁻¹ = TrivSqZeroExt.inl radius := by
  change (TrivSqZeroExt.inl inverseRadius : Jet)⁻¹ = TrivSqZeroExt.inl radius
  rw [TrivSqZeroExt.inv_inl]
  congr 1
  simp [inverseRadius]

theorem contacts_of_dual_closure
    (hreg : ActualRegularityGoal) (hG : DualClosureGoal) : ContactJetGoal := by
  constructor
  · intro direction e
    rw [Chart.normalized_source_contacts (actual direction) (hreg direction) (hG direction) e,
      actual_inverse_radius]
    exact TrivSqZeroExt.inl_pow _ _
  · intro direction i
    exact Chart.normalized_anchors (actual direction) (hreg direction) i

end
end DiskCovering.N11.Root.RootJet11
