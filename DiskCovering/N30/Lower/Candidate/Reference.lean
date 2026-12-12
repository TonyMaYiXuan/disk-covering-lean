module

import DiskCovering.N30.Configuration
import DiskCovering.N30.Root.Radius
public import DiskCovering.N30.Lower.Candidate.Equilibrium
public import DiskCovering.Energy.Graph.Stationarity
meta import DiskCovering.N30.Lower.Candidate.Equilibrium
meta import DiskCovering.Energy.Graph.Stationarity

@[expose] public section

namespace DiskCovering.N30.Lower.Candidate.Stress
open Root (radius)
open Geometry.Basic (cross sqNorm vsmul vsub)
open Energy.Graph (divergence scalarDivergence weightedForce)

open Upper
open scoped BigOperators

def siteNode (i : Site) : Node := Fin.castAdd 40 i
def contactNode (f : Contact) : Node := Fin.natAdd 30 f
noncomputable def reference : Node → Point := Fin.addCases (motive := fun _ => Point) (fun i => centers i) (fun f => pointAt z0 (nodeExpr f))

theorem rod_labels (e : Rod) : rod e = (siteNode (vertex (contactIndex e) (slot e)),contactNode (contactIndex e)) := by
  apply Prod.ext
  · exact Fin.ext (aligned e).1
  · exact Fin.ext (aligned e).2

theorem site_ref (i : Site) : reference (siteNode i) = centers i := Fin.addCases_left _
theorem contact_ref (f : Contact) : reference (contactNode f) = pointAt z0 (nodeExpr f) := Fin.addCases_right _

theorem endpoint_checks : (∀ i j : Site, siteNode i=siteNode j ↔ i=j) ∧
    (∀ i j : Contact, contactNode i=contactNode j ↔ i=j) ∧
    (∀ (i : Site) (f : Contact), siteNode i ≠ contactNode f) := by native_decide

theorem contact_ne_site (f : Contact) (i : Site) : contactNode f ≠ siteNode i :=
  (endpoint_checks.2.2 i f).symm

noncomputable def localForce := weightedForce rod rootWeight reference
noncomputable def nodalForce := divergence (fun e => (rod e).1) (fun e => (rod e).2) localForce

theorem arm_coordinates (e : Rod) (d : Axis) :
    component (localForce e) d = rootWeight e*arm e d := by
  by_cases hd : d=0 <;>
    simp only [localForce,weightedForce,rod_labels,site_ref,contact_ref,← site_binding,arm,vsmul,vsub,
      pointAt,component,hd,ite_true,ite_false]

theorem nodal_axis (v : Node) (d : Axis) : component (nodalForce v) d =
    scalarDivergence (fun e => (rod e).1) (fun e => (rod e).2) (fun e => rootWeight e*arm e d) v := by
  simp only [← arm_coordinates]
  by_cases hd : d=0 <;> simp [component,nodalForce,divergence,hd]

theorem site_force_zero (i : Site) : nodalForce (siteNode i) = (0,0) := by
  have h (d : Axis) : component (nodalForce (siteNode i)) d=0 := by
    rw [nodal_axis,scalarDivergence]
    simpa only [rod_labels,endpoint_checks.1,contact_ne_site,ite_false,
      Finset.sum_const_zero,sub_zero] using cartesian_force_sum i d
  exact Prod.ext (h 0) (h 1)

def contactNum (f : Contact) (d : Axis) : Formula :=
  fsum fun e => if contactIndex e=f then degreeNumerator e d else .rat 0

def cornerSlack (e : Rod) : Formula :=
  let f := contactIndex e
  let a := shape f
  let c := siteExpr (vertex f (slot e))
  (normExpr (subExpr (scalePair a.den c) a.q)).diff (radiusExpr.square.times a.den.square)

def unitSlack (f : Contact) : Formula := (normExpr (shape f).q).diff (shape f).den.square

private theorem faceContactChecked : ∀ (i : Fin 24) (d : Axis),
    DiskCovering.N30.Lower.Candidate.ForcePolynomial.relation (contactNum (Fin.castAdd 16 i) d) (.rat 0) 0 = true := by
  native_decide

private theorem anchorContactChecked : ∀ i : Fin 16, let f := Fin.natAdd 24 i;
    DiskCovering.N30.Lower.Candidate.ForcePolynomial.relation (crossExpr (shape f).q (contactNum f 0,contactNum f 1)) (.rat 0) 0 = true := by
  dsimp only
  native_decide

private theorem cornerSlackChecked : ∀ e : Rod,
    DiskCovering.N30.Lower.Candidate.ForcePolynomial.relation (cornerSlack e) (forceQuotients.getD (660+e.val) (.rat 0))
      (Fin.castAdd 16 (selectLevel e)) = true := by
  native_decide

private theorem unitSlackChecked : ∀ i : Fin 16, let f := Fin.natAdd 24 i;
    DiskCovering.N30.Lower.Candidate.ForcePolynomial.relation (unitSlack f) (forceQuotients.getD (764+i.val) (.rat 0))
      (Fin.castAdd 16 (orbit.getD f.val 0)) = true := by
  dsimp only
  native_decide

theorem contact_checks : (∀ (i : Fin 24) (d : Axis),
      DiskCovering.N30.Lower.Candidate.ForcePolynomial.relation (contactNum (Fin.castAdd 16 i) d) (.rat 0) 0 = true) ∧
    (∀ i : Fin 16, let f := Fin.natAdd 24 i; DiskCovering.N30.Lower.Candidate.ForcePolynomial.relation
      (crossExpr (shape f).q (contactNum f 0,contactNum f 1)) (.rat 0) 0 = true) ∧
    (∀ e : Rod, DiskCovering.N30.Lower.Candidate.ForcePolynomial.relation (cornerSlack e) (forceQuotients.getD (660+e.val) (.rat 0))
      (Fin.castAdd 16 (selectLevel e)) = true) ∧
    (∀ i : Fin 16, let f := Fin.natAdd 24 i; DiskCovering.N30.Lower.Candidate.ForcePolynomial.relation (unitSlack f)
      (forceQuotients.getD (764+i.val) (.rat 0)) (Fin.castAdd 16 (orbit.getD f.val 0)) = true) :=
  ⟨faceContactChecked, anchorContactChecked, cornerSlackChecked, unitSlackChecked⟩

theorem shape_regular (f : Contact) : (shape f).den.val z0 ≠ 0 := by
  obtain ⟨hs,hn⟩ := Bool.and_eq_true_iff.mp (homogeneous_checks.2.2.1 f)
  have h := DiskCovering.N30.Lower.Exact.RationalProgram.nonzeroCheck_sound hn (Formula.sound Root.exactRoot_spec _ hs)
  exact right_ne_zero_of_mul h

theorem q_binding (f : Contact) (d : Axis) : (component (shape f).q d).val z0 =
    (shape f).den.val z0 *(component (nodeExpr f) d).val z0 :=
  (DiskCovering.N30.Lower.Candidate.FractionCheck.equalAtRoot_sound Root.exactRoot_spec (homogeneous_checks.1 f d)).symm

theorem rod_contact (e : Rod) : sqDist (reference (rod e).1) (reference (rod e).2)=radius^2 := by
  let f := contactIndex e
  let a := shape f
  let c := siteExpr (vertex f (slot e))
  have qx : a.q.1.val z0 = a.den.val z0*(nodeExpr f).1.val z0 := q_binding f 0
  have qy : a.q.2.val z0 = a.den.val z0*(nodeExpr f).2.val z0 := q_binding f 1
  have hh := DiskCovering.N30.Lower.Candidate.ForcePolynomial.relation_sound Root.exactRoot_spec (contact_checks.2.2.1 e)
  change (a.den.val z0*c.1.val z0 + -a.q.1.val z0)*(a.den.val z0*c.1.val z0 + -a.q.1.val z0) +
    (a.den.val z0*c.2.val z0 + -a.q.2.val z0)*(a.den.val z0*c.2.val z0 + -a.q.2.val z0) +
    -(radius*radius*(a.den.val z0*a.den.val z0)) = 0 at hh
  rw [qx,qy] at hh
  rw [rod_labels,site_ref,contact_ref,← site_binding]
  apply mul_right_cancel₀ (pow_ne_zero 2 (shape_regular f))
  change ((c.1.val z0-(nodeExpr f).1.val z0)^2+(c.2.val z0-(nodeExpr f).2.val z0)^2)*a.den.val z0^2 = _
  linear_combination hh

theorem anchor_unit (i : Fin 16) : sqNorm (reference (contactNode (Fin.natAdd 24 i)))=1 := by
  let f := Fin.natAdd 24 i
  let a := shape f
  have qx : a.q.1.val z0 = a.den.val z0*(nodeExpr f).1.val z0 := q_binding f 0
  have qy : a.q.2.val z0 = a.den.val z0*(nodeExpr f).2.val z0 := q_binding f 1
  have hh := DiskCovering.N30.Lower.Candidate.ForcePolynomial.relation_sound Root.exactRoot_spec (contact_checks.2.2.2 i)
  change a.q.1.val z0*a.q.1.val z0+a.q.2.val z0*a.q.2.val z0 + -(a.den.val z0*a.den.val z0)=0 at hh
  rw [qx,qy] at hh
  rw [contact_ref]
  apply mul_right_cancel₀ (pow_ne_zero 2 (shape_regular f))
  change ((nodeExpr f).1.val z0^2+(nodeExpr f).2.val z0^2)*a.den.val z0^2 = _
  linear_combination hh

noncomputable def localGroup (f : Contact) (d : Axis) : ℝ :=
  ∑ e : Rod, if contactIndex e=f then fraction e*arm e d else 0

theorem contact_numerator (f : Contact) (d : Axis) :
    (contactNum f d).val z0 = orbitDen (orbit.getD f.val 0)*localGroup f d := by
  rw [contactNum,fsum_val,localGroup,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : contactIndex e=f <;> simp [h,degree_binding,selectLevel,mul_assoc,Formula.val]

theorem witness_force (f : Contact) (d : Axis) : component (nodalForce (contactNode f)) d =
    -(contactWeight f).val z0 *localGroup f d := by
  rw [nodal_axis,scalarDivergence]
  simp only [rod_labels,endpoint_checks.2.2,ite_false,Finset.sum_const_zero,zero_sub,endpoint_checks.2.1]
  rw [neg_mul,neg_inj,localGroup,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : contactIndex e=f
  · simp only [rootWeight, rawWeight, Formula.val, fraction, h, z0, ite_true, mul_assoc]
  · simp [h]

theorem face_force_zero (i : Fin 24) : nodalForce (contactNode (Fin.castAdd 16 i)) = (0,0) := by
  let f := Fin.castAdd 16 i
  have h (d : Axis) : component (nodalForce (contactNode f)) d=0 := by
    have hh := DiskCovering.N30.Lower.Candidate.ForcePolynomial.relation_sound Root.exactRoot_spec (contact_checks.1 i d)
    rw [contact_numerator] at hh
    have hg := (mul_eq_zero.mp hh).resolve_left (orbitDen_ne _)
    rw [witness_force,hg,mul_zero]
  exact Prod.ext (h 0) (h 1)

theorem anchor_radial (i : Fin 16) :
    cross (reference (contactNode (Fin.natAdd 24 i))) (nodalForce (contactNode (Fin.natAdd 24 i))) = 0 := by
  let f := Fin.natAdd 24 i
  let a := shape f
  have hh := DiskCovering.N30.Lower.Candidate.ForcePolynomial.relation_sound Root.exactRoot_spec (contact_checks.2.1 i)
  have qx : a.q.1.val z0 = a.den.val z0*(nodeExpr f).1.val z0 := q_binding f 0
  have qy : a.q.2.val z0 = a.den.val z0*(nodeExpr f).2.val z0 := q_binding f 1
  change a.q.1.val z0*(contactNum f 1).val z0 + -(a.q.2.val z0*(contactNum f 0).val z0)=0 at hh
  rw [qx,qy,contact_numerator,contact_numerator] at hh
  have h' : (nodeExpr f).1.val z0*localGroup f 1 - (nodeExpr f).2.val z0*localGroup f 0 = 0 := by
    apply mul_right_cancel₀ (mul_ne_zero (shape_regular f) (orbitDen_ne (orbit.getD f.val 0)))
    linear_combination hh
  rw [contact_ref]
  change (nodeExpr f).1.val z0*component (nodalForce (contactNode f)) 1 -
    (nodeExpr f).2.val z0*component (nodalForce (contactNode f)) 0 = 0
  rw [witness_force,witness_force]
  linear_combination -(contactWeight f).val z0*h'

theorem free_force_zero (v : Node) (hv : v ∉ anchors) : nodalForce v = (0,0) := by
  have h : (∃ i : Site, v=siteNode i) ∨ (∃ i : Fin 24, v=contactNode (Fin.castAdd 16 i)) := by
    have ht : ∀ u : Node, u ∉ anchors →
        (∃ i : Site, u=siteNode i) ∨ (∃ i : Fin 24, u=contactNode (Fin.castAdd 16 i)) := by native_decide
    exact ht v hv
  rcases h with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact site_force_zero i
  · exact face_force_zero i

end DiskCovering.N30.Lower.Candidate.Stress
