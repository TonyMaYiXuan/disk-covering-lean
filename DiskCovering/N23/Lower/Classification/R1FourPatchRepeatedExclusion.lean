module

public import DiskCovering.N23.Lower.Classification.FourPatchRepeatedCycle
public import DiskCovering.N23.Lower.Classification.RepeatedRimTurn
public import DiskCovering.N23.Lower.Classification.R1IncompleteNormalCollision
public import DiskCovering.N23.Lower.Geometry.FourPatchRepeatedPriceInput

@[expose] public section

/-! The original four-patch parent with a genuine zero fan is empty.
Six of the original eight patch/mate-rim bounds are retained.  The two
deleted bounds meet at the actual repeated owner; their two rim turns
are merged inside that owner's same radius-2U disk and priced by H0.
All seven remaining owner arcs are the original arcs.  The selected
deficit identity removes exactly one duplicated arc, including every
original cap owner in the complement.  No cap pattern is assumed.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (U U_pos gapCap)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq vsub)

open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.N23.Lower.Geometry DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

private theorem original_owner_two_radius
    {i : Fin D.centralBoundary.size} {v : Fin D.m}
    (hv : v∈(D.centralBoundary.outsideFace i).val) :
    sqDist (D.center (D.boundary.owner (D.supportOwner i))) (D.center v)≤(2*U)^2 := by
  have ho : D.boundary.owner (D.supportOwner i)∈(D.centralBoundary.outsideFace i).val := by
    rw [D.support_face_vertices]
    simp
  have hl:=D.face_edge_length (D.centralBoundary.outsideFace i) ho hv
  have hs:=length_sq (vsub (D.center (D.boundary.owner (D.supportOwner i))) (D.center v))
  have hn:=length_nonneg
    (vsub (D.center (D.boundary.owner (D.supportOwner i))) (D.center v))
  change (length (vsub (D.center (D.boundary.owner (D.supportOwner i)))
    (D.center v)))^2=sqDist _ _ at hs
  nlinarith [D.rho_lt,U_pos]

/-- The genuine H0 envelope for the two successive ORIGINAL rim
turns.  It is used directly, without the coarser E plus 1/15 bound.
-/
theorem repeated_rim_turn_H_bound (i : Fin D.centralBoundary.size)
    (he : D.supportOwner i=D.supportOwner (finRotate D.centralBoundary.size i)) :
    rimTurn D i+rimTurn D (finRotate D.centralBoundary.size i)≤
      DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.value 0 ((DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i)) := by
  let p:=D.center (D.centralBoundary.vertex i)
  let s:=D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i))
  let q:=D.center (D.centralBoundary.vertex
    (finRotate D.centralBoundary.size (finRotate D.centralBoundary.size i)))
  let o:=D.center (D.boundary.owner (D.supportOwner i))
  let a:=(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i)
  have hp : sqDist o p≤(2*U)^2 := by
    apply original_owner_two_radius
    rw [D.support_face_vertices]
    simp
  have hs : sqDist o s≤(2*U)^2 := by
    apply original_owner_two_radius
    rw [D.support_face_vertices]
    simp
  have hq : sqDist o q≤(2*U)^2 := by
    have hh:=original_owner_two_radius D (i:=finRotate D.centralBoundary.size i)
      (v:=D.centralBoundary.vertex
        (finRotate D.centralBoundary.size (finRotate D.centralBoundary.size i)))
      (by rw [D.support_face_vertices];simp)
    rw [←he] at hh
    exact hh
  have hT : 3<radialT U a:=D.owner_radius_gt_three (D.supportOwner i)
  have ho : U*radialT U a≤length o:=D.owner_radius_lower (D.supportOwner i)
  have hg:=DiskCovering.N23.Lower.Geometry.NNGeometry.two_turn_bound U_pos hT hp hs hq ho
  have hphase:=DiskCovering.N23.Lower.Geometry.NNGeometry.phase_mem (show 0<2*U by linarith [U_pos]) p q
  have hmax:=DiskCovering.N23.Lower.Geometry.NNEnvelope.H_maximum (T:=radialT U a) (η:=0)
    (by linarith : 2<radialT U a) (by norm_num) (by simp)
    (DiskCovering.N23.Lower.Geometry.NNGeometry.mergedPhase U p q) hphase
  simp only [mul_zero,zero_mul,sub_zero] at hmax
  exact hg.trans hmax

namespace FourPatchRepeatedCycle
variable {D S} {hz : ShellNeighbors D S} {i : Fin D.centralBoundary.size}
  (C : FourPatchRepeatedCycle D S hz i)

/-- The six original arcs other than the common owner, in their
physical port order.  They are not newly chosen numerical variables.
-/
def remainingArc : Fin 6→ℝ:=![C.outgoingArc 0,C.incomingArc 1,C.outgoingArc 1,
  C.incomingArc 2,C.outgoingArc 2,C.incomingArc 3]

theorem remainingArc_mem (j : Fin 6) : C.remainingArc j∈physicalDomain U := by
  fin_cases j
  · exact C.outgoingArc_mem 0
  · exact C.incomingArc_mem 1
  · exact C.outgoingArc_mem 1
  · exact C.incomingArc_mem 2
  · exact C.outgoingArc_mem 2
  · exact C.incomingArc_mem 3

theorem repeated_H_bound (hq : D.outsideCentral.card=0) :
    C.rimIn 0+C.rimOut 3≤DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.value 0 (C.incomingArc 0) := by
  have he:=(D.fan_zero_iff_support_repeat hq i).mp C.zero_fan
  have hn : finRotate D.centralBoundary.size (previous D.centralBoundary i)=i := by
    simp only [previous,Equiv.apply_symm_apply]
  have h:=repeated_rim_turn_H_bound D (previous D.centralBoundary i)
    (by simpa only [hn] using he)
  rw [hn,he] at h
  change rimTurn D (portEdge D S hz (C.face 0) (C.incoming 0))+
    rimTurn D (portEdge D S hz (C.face 3) (C.outgoing 3))≤
      DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.value 0
        ((DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (portEdge D S hz (C.face 0) (C.incoming 0))))
  rw [C.zero_incoming_edge,C.zero_outgoing_edge]
  linarith only [h]

/-- Exactly six original patch/mate inequalities are added.  The
other two left sides are paid by 2 H0 and the two specified rim E
bounds.  In particular, no two upper bounds are subtracted from a
previous inequality.
-/
theorem repeated_capacity_demand (hq : D.outsideCentral.card=0)
    (hshort : ∀ f : PatchFace D S,ShortPatch D S hz f) :
    3≤DiskCovering.N23.Lower.Geometry.FourPatchRepeatedPrice.capacitySum (C.incomingArc 0) C.remainingArc := by
  have hout0:=C.outgoing_bound 0
  have hin3:=C.incoming_bound 3
  have hin1:=C.incoming_bound 1
  have hout2:=C.outgoing_bound 2
  have hout1:=C.outgoing_bound 1
  have hin2:=C.incoming_bound 2
  have he:=C.raw_zero_eq_last hq
  change C.incomingArc 0=C.outgoingArc 3 at he
  change C.turn 0+C.rimIn 1≤DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity (C.incomingArc 1)
    (max (C.incomingArc 0) (C.outgoingArc 3)) at hout0
  change C.turn 3+C.rimOut 2≤DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity (C.outgoingArc 2)
    (max (C.outgoingArc 3) (C.incomingArc 0)) at hin3
  rw [←he,max_self] at hout0 hin3
  change C.turn 1+C.rimOut 0≤DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity (C.outgoingArc 0)
    (max (C.outgoingArc 1) (C.incomingArc 2)) at hin1
  change C.turn 2+C.rimIn 3≤DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity (C.incomingArc 3)
    (max (C.incomingArc 2) (C.outgoingArc 1)) at hout2
  rw [max_comm (C.incomingArc 2) (C.outgoingArc 1)] at hout2
  change C.turn 1+C.rimIn 2≤DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity (C.incomingArc 2)
    (max (C.incomingArc 1) (C.outgoingArc 0)) at hout1
  rw [max_comm (C.incomingArc 1) (C.outgoingArc 0)] at hout1
  change C.turn 2+C.rimOut 1≤DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity (C.outgoingArc 1)
    (max (C.outgoingArc 2) (C.incomingArc 3)) at hin2
  have hH:=C.repeated_H_bound hq
  have hE0:=rimTurn_le_normal_envelope D S
    (portEdge D S hz (C.face 0) (C.outgoing 0))
  have hE3:=rimTurn_le_normal_envelope D S
    (portEdge D S hz (C.face 3) (C.incoming 3))
  change C.rimOut 0≤pricedEnvelope .E U 0 (C.outgoingArc 0) at hE0
  change C.rimIn 3≤pricedEnvelope .E U 0 (C.incomingArc 3) at hE3
  have ht:=C.turn_sum
  have h0:=C.short_turn hshort 0
  have h1:=C.short_turn hshort 1
  have h2:=C.short_turn hshort 2
  have h3:=C.short_turn hshort 3
  change 3≤DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity (C.incomingArc 1) (C.incomingArc 0)+
    DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity (C.outgoingArc 2) (C.incomingArc 0)+
    DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity (C.outgoingArc 0)
      (max (C.outgoingArc 1) (C.incomingArc 2))+
    DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity (C.incomingArc 3)
      (max (C.outgoingArc 1) (C.incomingArc 2))+
    DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity (C.incomingArc 2)
      (max (C.outgoingArc 0) (C.incomingArc 1))+
    DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity (C.outgoingArc 1)
      (max (C.outgoingArc 2) (C.incomingArc 3))+
    2*DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.value 0 (C.incomingArc 0)+
    pricedEnvelope .E U 0 (C.outgoingArc 0)+pricedEnvelope .E U 0 (C.incomingArc 3)
  linarith only [hout0,hin3,hin1,hout2,hout1,hin2,hH,hE0,hE3,ht,h0,h1,h2,h3]

/-- The original selected-deficit identity removes the repeated arc
once.  All unselected boundary owners, including any cap tip, stay in
that identity.  No cap count or cap position is added as a premise.
-/
theorem seven_arc_resource (hB : D.B=14) (hs : D.centralShell.card=8)
    (hq : D.outsideCentral.card=0) (hc : Fintype.card (Charge D S)=8) :
    1-7*(gapCap : ℝ)≤C.incomingArc 0+∑ j : Fin 6,C.remainingArc j := by
  let c : Charge D S:=.inr (⟨C.face 3,C.patch_all 3⟩,C.outgoing 3)
  let d : Charge D S:=.inr (⟨C.face 0,C.patch_all 0⟩,C.incoming 0)
  have hcd : c≠d := by
    intro he
    have hf : C.face 3=C.face 0:=
      congrArg (fun p : PatchFace D S×Fin 2=>p.1.val) (Sum.inr.inj he)
    have hbad:=C.face.injective hf
    norm_num at hbad
  have howner : chargeOwner D S hz c=chargeOwner D S hz d := by
    change D.supportOwner (portEdge D S hz (C.face 3) (C.outgoing 3))=
      D.supportOwner (portEdge D S hz (C.face 0) (C.incoming 0))
    rw [C.zero_outgoing_edge,C.zero_incoming_edge]
    exact (D.fan_zero_iff_support_repeat hq i).mp C.zero_fan
  have hr:=selectedRepeatDeficit_eq_of_collision D S hz
    (b14_selected_repeat_count_le_one D S hB hs hq hz) c d hcd howner
  have hsum : (∑ c : Charge D S,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz c))=
      ∑ j : Fin 8,C.rawArc j := by
    calc
      _=∑ p : PatchFace D S×Fin 2,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz (.inr p)):=
        DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.AllPatchPorts.charge_sum D S C.normal_card (fun c=>(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz c))
      _=∑ p : Port D S,portArc D S hz p := by
        change (∑ p : PatchFace D S×Fin 2,portArc D S hz (p.1.val,p.2))=_
        exact Equiv.sum_comp (DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.AllPatchPorts.portEquiv D S C.normal_card) (portArc D S hz)
      _=_:=C.raw_sum.symm
  have hraw : (∑ j : Fin 8,C.rawArc j)=
      2*C.incomingArc 0+∑ j : Fin 6,C.remainingArc j := by
    have he:=C.raw_zero_eq_last hq
    change C.incomingArc 0=C.outgoingArc 3 at he
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change C.incomingArc 0+(C.outgoingArc 0+(C.incomingArc 1+(C.outgoingArc 1+
      (C.incomingArc 2+(C.outgoingArc 2+(C.incomingArc 3+C.outgoingArc 3))))))=
      2*C.incomingArc 0+(C.outgoingArc 0+(C.incomingArc 1+(C.outgoingArc 1+
      (C.incomingArc 2+(C.outgoingArc 2+C.incomingArc 3)))))
    rw [←he]
    ring
  have h:=selected_deficit_bound D S hz
  rw [hB,hr] at h
  simp only [ownerDeficit,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,hc,nsmul_eq_mul,Nat.cast_ofNat] at h
  change 8*(gapCap : ℝ)-(∑ c : Charge D S,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz c))≤
    14*(gapCap : ℝ)-1+((gapCap : ℝ)-C.incomingArc 0) at h
  rw [hsum,hraw] at h
  linarith only [h]

include C in
theorem impossible (hB : D.B=14) (hs : D.centralShell.card=8)
    (hq : D.outsideCentral.card=0) (hc : Fintype.card (Charge D S)=8)
    (hshort : ∀ f : PatchFace D S,ShortPatch D S hz f) : False := by
  have hdemand:=C.repeated_capacity_demand hq hshort
  have hbound:=DiskCovering.N23.Lower.Geometry.FourPatchRepeatedPriceInput.strict C.remainingArc
    (C.incomingArc_mem 0) C.remainingArc_mem (C.seven_arc_resource hB hs hq hc)
  exact (not_lt_of_ge hdemand) hbound

end FourPatchRepeatedCycle

/-- A genuine zero in the four-patch R1 parent is impossible, for
every original fan length and either allowed cap count.  The original
four-face cycle, its four short patches and eight ports are produced here.
-/
theorem r1_four_patch_zero_fan_impossible
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (hp : Fintype.card (PatchFace D S)=4)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i=0) : False := by
  let hz:=single_deep_shell_neighbors D S hd
  obtain ⟨C⟩:=fourPatchRepeatedCycle_exists D S hz hB hs hd hq hp i hi
  exact C.impossible hB hs hq (r1_charge_count_eq_eight D S hB hs hd hq)
    (r1_all_patches_short D S hB hs hd hq)

/-- The ENTIRE four-patch parent is empty.  The no-repeat alternative
was previously excluded.  Its negation produces a real zero fan; that
zero is then consumed by the new six-capacity original-cover proof.
-/
theorem r1_four_patch_impossible
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (hp : Fintype.card (PatchFace D S)=4) : False := by
  have hr : D.centralAngularCycle.repeatedOwners.card≠0 := by
    intro hzero
    exact r1_four_patch_zero_repeat_impossible D S hB hs hd hq hzero hp
  have hpos : 0<D.zeroFans.card := by
    rw [←D.b14_repeated_support_count_eq_zero_fans hB hq]
    omega
  obtain ⟨i,hi⟩:=Finset.card_pos.mp hpos
  exact r1_four_patch_zero_fan_impossible D S hB hs hd hq hp i
    (Finset.mem_filter.mp hi).2

theorem r1_patch_count_le_three
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0) :
    Fintype.card (PatchFace D S)≤3 := by
  have hc:=r1_charge_count_eq_eight D S hB hs hd hq
  have hcount:=charge_card D S
  by_contra hnot
  have hp : Fintype.card (PatchFace D S)=4:=by omega
  exact r1_four_patch_impossible D S hB hs hd hq hp

include S in
theorem r1_root_degree_ge_five
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0) : 5≤D.rootDegree := by
  have hp:=r1_patch_count_le_three D S hB hs hd hq
  have hc:=r1_charge_count_eq_eight D S hB hs hd hq
  have hm:=r1_full_charge_degree_patch_identity D S hd hc
  omega

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
