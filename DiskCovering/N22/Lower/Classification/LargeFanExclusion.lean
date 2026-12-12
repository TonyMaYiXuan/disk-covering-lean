module

public import DiskCovering.N22.Lower.Classification.OwnerFanCapacity
public import DiskCovering.N22.Lower.Classification.ActualEdgeAngles
public import DiskCovering.N22.Lower.Classification.OneDeepRadialResources
public import DiskCovering.N22.Lower.Residual.ActualEndpoints
public import DiskCovering.N22.Lower.Certificates.LargeFanEndpointRectangles

@[expose] public section

/-! D1 K=8 large-fan exclusion with the actual common vertex retained.
The fan is specified by true site/owner face incidences.  Its two supported
arcs and its two omitted arcs are spent in one original boundary partition;
the same radial footprint is paid twice by halves at the common vertex. -/

namespace DiskCovering.N22.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N22.Lower.Residual Residual.RadialFootprint Residual.Compact.RectangleGate
open Certificates.LargeFanEndpointRectangles DiskCovering.Geometry.Basic.VectorAngle DiskCovering.Geometry.Wheel.RelativeBoundaryAngle
open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle
open Residual.Classification.StrictVoronoiCover.ActualAngularCycle (Endpoint endpointAngle endpointVertex endpointVertex_one endpointVertex_zero endpoints ordinaryEndpointGeometry ordinaryEndpointGeometry_angle)

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

theorem actual_fan_endpoint_support (p : Residual.EndpointRectangleCertificate.Parameters)
    (main tail : Residual.EndpointRectangleCertificate.Tree)
    (hc : Residual.EndpointRectangleCertificate.check p main tail=true)
    (e : (Residual.Classification.StrictVoronoiCover.ActualAngularCycle.Endpoint C)) (hd : (p.minimum:ℝ)≤C.normalizedRadius ((Residual.Classification.StrictVoronoiCover.ActualAngularCycle.endpointVertex C) e)) :
    (Residual.Classification.StrictVoronoiCover.ActualAngularCycle.endpointAngle C) e+(p.price:ℝ)*(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support e.1).owner+
      (p.radialPrice:ℝ)*paired (C.normalizedRadius ((Residual.Classification.StrictVoronoiCover.ActualAngularCycle.endpointVertex C) e))≤(p.intercept:ℝ) := by
  obtain ⟨j,hj⟩ := C.support_owner_used e.1
  have he : e∈(Residual.Classification.StrictVoronoiCover.ActualAngularCycle.endpoints C) j := Finset.mem_product.mpr
    ⟨(C.mem_supportFiber e.1 j).mpr hj.symm,Finset.mem_univ _⟩
  have h := Residual.EndpointRectangleCertificate.check_sound p main tail hc
    (D.physical_capacity_domain (C.usedOwner j)) hd ((Residual.Classification.StrictVoronoiCover.ActualAngularCycle.ordinaryEndpointGeometry C) j e he)
  have hangle := (Residual.Classification.StrictVoronoiCover.ActualAngularCycle.ordinaryEndpointGeometry_angle C) j e he
  calc
    _ = ((Residual.Classification.StrictVoronoiCover.ActualAngularCycle.ordinaryEndpointGeometry C) j e he).angle+
        (p.price:ℝ)*(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner j)+
        (p.radialPrice:ℝ)*paired (C.normalizedRadius ((Residual.Classification.StrictVoronoiCover.ActualAngularCycle.endpointVertex C) e)) := by
      rw [hangle,hj]
    _ ≤ _ := h

theorem d1_normalizedRadius_gt_one (hB : D.B=13) (hk : C.cycle.length=8)
    (i : Fin C.cycle.length) : 1<C.normalizedRadius i := by
  have h := C.cycle_vertex_gt_U_of_thirteen_eight hB hk i
  change 1<length (C.edgeStart i)/U
  exact (lt_div_iff₀ (by norm_num [U] : 0<U)).mpr (by simpa using h)

theorem fan_ordinary_endpoint (hB : D.B=13) (hk : C.cycle.length=8) (e : (Residual.Classification.StrictVoronoiCover.ActualAngularCycle.Endpoint C)) :
    (Residual.Classification.StrictVoronoiCover.ActualAngularCycle.endpointAngle C) e+(15/2:ℝ)*(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support e.1).owner+
      (7/50:ℝ)*paired (C.normalizedRadius ((Residual.Classification.StrictVoronoiCover.ActualAngularCycle.endpointVertex C) e))≤73/100 := by
  have h := C.actual_fan_endpoint_support ordinaryParameters ordinaryTree ordinaryTail ordinary_check e
    (by norm_num [ordinaryParameters]; exact (C.d1_normalizedRadius_gt_one hB hk _).le)
  norm_num [ordinaryParameters] at h
  exact h

theorem fan_other_endpoint (hB : D.B=13) (hk : C.cycle.length=8) (e : (Residual.Classification.StrictVoronoiCover.ActualAngularCycle.Endpoint C)) :
    (Residual.Classification.StrictVoronoiCover.ActualAngularCycle.endpointAngle C) e+(3/2:ℝ)*(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support e.1).owner+
      (7/50:ℝ)*paired (C.normalizedRadius ((Residual.Classification.StrictVoronoiCover.ActualAngularCycle.endpointVertex C) e))≤289/1000 := by
  have h := C.actual_fan_endpoint_support otherEndpointParameters otherEndpointTree otherEndpointTail
    otherEndpoint_check e
    (by norm_num [otherEndpointParameters]; exact (C.d1_normalizedRadius_gt_one hB hk _).le)
  norm_num [otherEndpointParameters] at h
  exact h

theorem fan_shared_endpoint (i : Fin C.cycle.length) (hi : 2*U<length (C.edgeStart i))
    (e : (Residual.Classification.StrictVoronoiCover.ActualAngularCycle.Endpoint C)) (he : (Residual.Classification.StrictVoronoiCover.ActualAngularCycle.endpointVertex C) e=i) :
    (Residual.Classification.StrictVoronoiCover.ActualAngularCycle.endpointAngle C) e+(7/10:ℝ)*(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support e.1).owner+
      (7/50:ℝ)*paired (C.normalizedRadius ((Residual.Classification.StrictVoronoiCover.ActualAngularCycle.endpointVertex C) e))≤26/125 := by
  have hd : (sharedVertexParameters.minimum:ℝ)≤C.normalizedRadius ((Residual.Classification.StrictVoronoiCover.ActualAngularCycle.endpointVertex C) e) := by
    rw [he]
    change 2≤length (C.edgeStart i)/U
    exact (le_div_iff₀ (by norm_num [U] : 0<U)).mpr hi.le
  have h := C.actual_fan_endpoint_support sharedVertexParameters sharedVertexTree sharedVertexTail
    sharedVertex_check e hd
  norm_num [sharedVertexParameters] at h
  exact h

theorem edgeAngularCapacity_le_endpoint_average (i : Fin C.cycle.length) :
    C.edgeAngularCapacity i≤((Residual.Classification.StrictVoronoiCover.ActualAngularCycle.endpointAngle C) (i,0)+(Residual.Classification.StrictVoronoiCover.ActualAngularCycle.endpointAngle C) (i,1))/2 := by
  let p := C.edgeStart i
  let q := C.edgeEnd i
  let w := C.outsideWitness i
  let a := DiskCovering.Geometry.CentralPatch.DiskRayCone.phase w
  have hu : 0<U := by norm_num [U]
  have hw : U<length w := C.outside_witness_avoids_origin i
  have hp := DiskCovering.Geometry.Wheel.RelativeLiftAngle.projection_pos_of_disk hu.le hw (C.outside_witness_rods i).1
  have hq := DiskCovering.Geometry.Wheel.RelativeLiftAngle.projection_pos_of_disk hu.le hw (C.outside_witness_rods i).2.1
  have heq := DiskCovering.N22.Lower.Geometry.ChordAngleCone.angle_eq_lift_difference hp hq
  have hpa := DiskCovering.Geometry.Wheel.RelativeLiftAngle.angle_eq_abs_lift (hu.trans hw) hp
  have hqa := DiskCovering.Geometry.Wheel.RelativeLiftAngle.angle_eq_abs_lift (hu.trans hw) hq
  have htri : |angleLift p a-angleLift q a|≤|angleLift p a-a|+|angleLift q a-a| := by
    have h := abs_sub_le (angleLift p a) a (angleLift q a)
    simpa only [abs_sub_comm a (angleLift q a)] using h
  have hnum : angle p q≤angle w p+angle w q := by
    rw [heq,hpa,hqa]
    exact htri
  have hdiv := div_le_div_of_nonneg_right hnum (by positivity : 0≤2*Real.pi)
  change angle p q/(2*Real.pi)≤(angle w p/Real.pi+angle w q/Real.pi)/2
  calc
    _ ≤ (angle w p+angle w q)/(2*Real.pi) := hdiv
    _ = _ := by field_simp [Real.pi_ne_zero]

def fanEdgePrice (i e : Fin C.cycle.length) : ℝ :=
  if e=C.previous i ∨ e=i then 11/10 else 15/2

def fanEdgeIntercept (i e : Fin C.cycle.length) : ℝ :=
  if e=C.previous i ∨ e=i then 497/2000 else 73/100

theorem fan_edge_support (hB : D.B=13) (hk : C.cycle.length=8)
    (i : Fin C.cycle.length) (hi : 2*U<length (C.edgeStart i)) (e : Fin C.cycle.length) :
    C.edgeAngularCapacity e+C.fanEdgePrice i e*(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support e).owner+
      (7/100:ℝ)*(paired (C.normalizedRadius e)+
        paired (C.normalizedRadius (finRotate C.cycle.length e)))≤C.fanEdgeIntercept i e := by
  classical
  have hang := C.edgeAngularCapacity_le_endpoint_average e
  by_cases hei : e=i
  · subst e
    have hl := C.fan_shared_endpoint i hi (i,0) (by simp [endpointVertex])
    have hr := C.fan_other_endpoint hB hk (i,1)
    simp only [(Residual.Classification.StrictVoronoiCover.ActualAngularCycle.endpointVertex_zero C),(Residual.Classification.StrictVoronoiCover.ActualAngularCycle.endpointVertex_one C)] at hl hr
    simp only [fanEdgePrice,fanEdgeIntercept,or_true,ite_true]
    linarith
  · by_cases hep : e=C.previous i
    · subst e
      have hl := C.fan_other_endpoint hB hk (C.previous i,0)
      have hr := C.fan_shared_endpoint i hi (C.previous i,1) (by simp [endpointVertex,C.next_previous])
      simp only [(Residual.Classification.StrictVoronoiCover.ActualAngularCycle.endpointVertex_zero C),(Residual.Classification.StrictVoronoiCover.ActualAngularCycle.endpointVertex_one C)] at hl hr
      simp only [fanEdgePrice,fanEdgeIntercept,true_or,ite_true]
      linarith
    · have hl := C.fan_ordinary_endpoint hB hk (e,0)
      have hr := C.fan_ordinary_endpoint hB hk (e,1)
      simp only [(Residual.Classification.StrictVoronoiCover.ActualAngularCycle.endpointVertex_zero C),(Residual.Classification.StrictVoronoiCover.ActualAngularCycle.endpointVertex_one C)] at hl hr
      simp only [fanEdgePrice,fanEdgeIntercept,hep,hei,false_or,ite_false]
      linarith

theorem sum_incident_piece (i : Fin C.cycle.length) (f : Fin C.cycle.length → ℝ) :
    (∑ e : Fin C.cycle.length,if e=C.previous i ∨ e=i then f e else 0)=f (C.previous i)+f i := by
  classical
  have hpoint (e : Fin C.cycle.length) :
      (if e=C.previous i ∨ e=i then f e else 0)=
        (if e=C.previous i then f e else 0)+(if e=i then f e else 0) := by
    by_cases hp : e=C.previous i
    · subst e
      simp [C.previous_ne_self i]
    · by_cases hi : e=i
      · rw [ite_eq_right hp, ite_eq_left hi, ite_eq_left (Or.inr hi), zero_add]
      · rw [ite_eq_right hp, ite_eq_right hi, ite_eq_right (not_or.mpr ⟨hp,hi⟩), add_zero]
  simp only [hpoint,Finset.sum_add_distrib]
  simp

theorem fan_price_sum (i : Fin C.cycle.length) :
    (∑ e : Fin C.cycle.length,C.fanEdgePrice i e*(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support e).owner)=
      (15/2:ℝ)*(∑ e : Fin C.cycle.length,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support e).owner)-
      (32/5:ℝ)*((DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.previousOwner i)+(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.nextOwner i)) := by
  have hpoint (e : Fin C.cycle.length) :
      C.fanEdgePrice i e*(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support e).owner=
        (15/2:ℝ)*(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support e).owner-
          (32/5:ℝ)*(if e=C.previous i ∨ e=i then (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support e).owner else 0) := by
    dsimp [fanEdgePrice]
    split_ifs <;> ring
  simp only [hpoint,Finset.sum_sub_distrib,← Finset.mul_sum,C.sum_incident_piece]
  rfl

theorem fan_intercept_sum (hk : C.cycle.length=8) (i : Fin C.cycle.length) :
    (∑ e : Fin C.cycle.length,C.fanEdgeIntercept i e)=(4877/1000:ℝ) := by
  have hpoint (e : Fin C.cycle.length) : C.fanEdgeIntercept i e=
      (73/100:ℝ)-(963/2000:ℝ)*(if e=C.previous i ∨ e=i then (1:ℝ) else 0) := by
    dsimp [fanEdgeIntercept]
    split_ifs <;> norm_num
  simp only [hpoint,Finset.sum_sub_distrib,← Finset.mul_sum,C.sum_incident_piece]
  norm_num [hk]

theorem d1_large_fan_weighted_budget (hB : D.B=13) (hk : C.cycle.length=8)
    (i : Fin C.cycle.length) (hi : 2*U<length (C.edgeStart i)) :
    1+(15/2:ℝ)*(∑ e : Fin C.cycle.length,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support e).owner)-
      (32/5:ℝ)*((DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.previousOwner i)+(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.nextOwner i))+
      (7/50:ℝ)*(109/100)≤4877/1000 := by
  have hsum := Finset.sum_le_sum (fun e (_ : e∈(Finset.univ : Finset (Fin C.cycle.length))) =>
    C.fan_edge_support hB hk i hi e)
  have hturn : (∑ e : Fin C.cycle.length,paired (C.normalizedRadius (finRotate C.cycle.length e)))=
      ∑ e : Fin C.cycle.length,paired (C.normalizedRadius e) :=
    Equiv.sum_comp (finRotate C.cycle.length) (fun i => paired (C.normalizedRadius i))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_add_distrib,hturn,C.fan_price_sum,C.fan_intercept_sum hk] at hsum
  have hang := C.one_le_sum_edgeAngularCapacity
  have hcount := C.thirteen_eight_complete_count hB hk
  have hrad := C.actual_one_deep_paired_resource (by omega)
    (C.thirteen_eight_origin_off hB hk)
  linarith

theorem sum_support_owner_arcs (hcount : C.cycle.length=C.K) :
    (∑ o∈C.supportOwners,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) o)=∑ e : Fin C.cycle.length,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support e).owner := by
  rw [supportOwners,Finset.sum_image (C.owners_injective_of_equal_count hcount).injOn]

/-- A true four-owner fan has exactly two supported members, the two
incident owners at its same actual inner vertex. This is the geometric
gap-two interface, without imposing an annulus label convention. -/
theorem d1_four_owner_fan_impossible (hB : D.B=13) (hk : C.cycle.length=8) (hK : C.K=8)
    (i : Fin C.cycle.length) (S : Finset (Fin D.B)) (hcard : S.card=4)
    (hfan : D.OwnerFanAt (C.cycle.vertex i) S)
    (hprev : C.previousOwner i∈S) (hnext : C.nextOwner i∈S)
    (hsupport : ∀ o∈S,o∈C.supportOwners → o=C.previousOwner i ∨ o=C.nextOwner i) : False := by
  classical
  have hcount : C.cycle.length=C.K := by omega
  have hne := C.equal_count_incident_different hcount i
  let P : Finset (Fin D.B) := {C.previousOwner i,C.nextOwner i}
  let V : Finset (Fin D.B) := S\P
  have hP : P⊆S := by
    intro o ho
    rcases Finset.mem_insert.mp ho with ho | ho
    · simpa [ho] using hprev
    · simpa [Finset.mem_singleton.mp ho] using hnext
  have hPcard : P.card=2 := by simp [P,hne]
  have hVcard : V.card=2 := by
    change (S\P).card=2
    rw [Finset.card_sdiff_of_subset hP,hcard,hPcard]
  have hdisjoint : Disjoint C.supportOwners V := by
    apply Finset.disjoint_left.mpr
    intro o hoU hoV
    obtain ⟨hoS,hoP⟩ := Finset.mem_sdiff.mp hoV
    rcases hsupport o hoS hoU with hp | hn
    · exact hoP (by simp [P,hp])
    · exact hoP (by simp [P,hn])
  let Bv : ℝ := ∑ o∈V,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) o
  let Sv : ℝ := (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.previousOwner i)+(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.nextOwner i)
  let Av : ℝ := ∑ e : Fin C.cycle.length,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support e).owner
  have hBbound : Bv≤2*arcCap := by
    calc
      _ ≤ ∑ _o∈V,arcCap := Finset.sum_le_sum (fun o _ => by
        simpa [arcCap,boundaryArcCap] using (D.arc_lt_cap o).le)
      _ = _ := by simp [hVcard]
  have hSbound : Sv+Bv≤(fanArcCap:ℝ) := by
    have hupper := D.owner_fan_arc_sum_le (C.vertex_length_pos i) hfan
    have hsumP : (∑ o∈P,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) o)=Sv := by simp [P,Sv,hne]
    have hsplit : Bv=(∑ o∈S,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) o)-Sv := by
      change (∑ o ∈ S\P,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) o) = _
      rw [Finset.sum_sdiff_eq_sub hP,hsumP]
    linarith
  have hABbound : 1-3*arcCap≤Av+Bv := by
    have hsize : (C.supportOwners∪V).card=10 := by
      rw [Finset.card_union_of_disjoint hdisjoint,hVcard]
      change C.K+2=10
      omega
    have hlow := D.fan_selected_arc_lower (C.supportOwners∪V)
    have hrest : D.B-(C.supportOwners∪V).card=3 := by omega
    rw [hrest] at hlow
    rw [Finset.sum_union hdisjoint,C.sum_support_owner_arcs hcount] at hlow
    simpa [Av,Bv] using hlow
  have hfar := C.d1_four_owner_fan_vertex_far hB i S hcard hfan
  have hbudget := C.d1_large_fan_weighted_budget hB hk i hfar
  change 1+(15/2:ℝ)*Av-(32/5:ℝ)*Sv+(7/50:ℝ)*(109/100)≤4877/1000 at hbudget
  norm_num [arcCap,fanArcCap] at hBbound hSbound hABbound
  linarith

end StrictVoronoiCover.ActualAngularCycle


end
end DiskCovering.N22.Lower.Classification
