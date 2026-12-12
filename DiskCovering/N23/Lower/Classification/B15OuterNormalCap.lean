module

public import DiskCovering.N23.Lower.Classification.B15NonadjacentCapEar
public import DiskCovering.N23.Lower.Classification.B15CapEndMate
public import DiskCovering.N23.Lower.Classification.B15UnselectedCapNormalEnds
public import DiskCovering.N23.Lower.Classification.B15SingleNormalBudget
public import DiskCovering.N23.Lower.Geometry.OuterNormalCapPriceInput
public import DiskCovering.N23.Lower.Geometry.MiddleNormalCapPriceInput

@[expose] public section

/-! Actual NP cap consumers for the nonadjacent five-face origin star.
The original root-neighbor cap ports form one mate pair. With its patch
at position 0 of the real spoke cycle, its normal face is at position 4
or 1, according to the patch port. Each position has a separate scalar
bound on the same complete five-face demand.

Combining these NP cases with the existing NN exclusion and the
nonneighbor-ear exclusion eliminates every no-patch-pair single-cap
case with three normal faces, two patch faces and zero repeated selected
owners. No port is replaced, no phase is split, and no five-arc resource
is counted twice. Adjacent patch faces remain outside this theorem. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar Energy.SupportCapacity
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

namespace OriginEarStar
variable (S : OriginStar D)

/-- Either physical port of a normal face has that face's original
single charge owner. The patch case retains two separate charges. -/
theorem normal_chargeOwner_eq_portOwner (hz : ShellNeighbors D S)
    (f : NormalFace D S) (j : Fin 2) :
    chargeOwner D S hz (.inl f)=D.supportOwner (portEdge D S hz f.val j) := by
  rw [normal_portEdge D S hz f.val f.property j]; rfl

namespace NonadjacentCycle
variable {D S} {fP : PatchFace D S} (C : NonadjacentCycle D S fP)

/-- The two ports of the designated original patch are precisely the
incoming and outgoing ports of the actual cycle. -/
theorem cap_port_cases (j : Fin 2) :
    j=C.incoming 0 ∨ j=C.outgoing 0 := by
  have hset : ({C.incoming 0,C.outgoing 0} : Finset (Fin 2))=Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [C.ports_ne 0])
  have hj : j∈({C.incoming 0,C.outgoing 0} : Finset (Fin 2)) := by
    rw [hset]
    exact Finset.mem_univ _
  simpa only [Finset.mem_insert,Finset.mem_singleton] using hj

/-- Locate an original NP mate pair after fixing its patch as face 0.
The two alternatives are genuine faces 4 and 1, not new geometries or
an assumption that an arbitrary adjacent normal face is exterior. -/
theorem normal_mate_position (fN : NormalFace D S) (jN jP : Fin 2)
    (hm : mate D S (fN.val,jN)=(fP.val,jP)) :
    (jP=C.incoming 0 ∧ fN.val=C.face 4) ∨
      (jP=C.outgoing 0 ∧ fN.val=C.face 1) := by
  have hback : mate D S (fP.val,jP)=(fN.val,jN) := by
    rw [←hm]
    exact mate_involutive D S (fN.val,jN)
  rcases C.cap_port_cases jP with hj|hj
  · refine Or.inl ⟨hj,?_⟩
    have hf:=C.incoming_face 0
    rw [show (finRotate 5).symm 0=(4 : Fin 5) from by decide,
      C.cap_face,←hj,hback] at hf
    exact hf
  · refine Or.inr ⟨hj,?_⟩
    have hf:=C.outgoing_face 0
    rw [show finRotate 5 0=(1 : Fin 5) from by decide,
      C.cap_face,←hj,hback] at hf
    exact hf

end NonadjacentCycle
end OriginEarStar

namespace B15Ear
variable {D} (P : D.B15Ear)

/-- Keep all seven original selected arcs and the disjoint original cap.
Zero repetition removes exactly the selected-fiber correction; the
three cap owners are omitted from the deficit budget only once. -/
theorem unselected_cap_seven_charge_resource (S : OriginStar D)
    (hz : ShellNeighbors D S)
    (hn : Fintype.card (NormalFace D S)=3)
    (hp : Fintype.card (PatchFace D S)=2)
    (hr : (selectedRepeatedOwners D S hz).card=0)
    (hdis : Disjoint (selectedUsedOwners D S hz) P.capOwners) :
    1-5*(gapCap : ℝ)≤
      (∑ c : Charge D S,(Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz c))+
        (∑ o∈P.capOwners,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o) := by
  have hcard : Fintype.card (Charge D S)=7 := by rw [charge_card,hn,hp]
  have hdef:=selected_deficit_disjoint_zero_repeat D S hz hr P.capOwners hdis
  simp only [P.boundary,P.capOwners_card] at hdef
  simp only [ownerDeficit,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,hcard,Nat.cast_ofNat] at hdef
  linarith only [hdef]

/-- Both placements of an actual NP cap mate pair are excluded. The
arc-sum binding permits the physical labels 14 and 3 to occur in either
N/P order, without reflecting coordinates or changing the original cap.
The outer and middle bounds consume the same seven-arc resource. -/
theorem unselected_cap_nonadjacent_np_impossible (S : OriginStar D)
    (hz : ShellNeighbors D S)
    (hn : Fintype.card (NormalFace D S)=3)
    (hp : Fintype.card (PatchFace D S)=2)
    (hr : (selectedRepeatedOwners D S hz).card=0)
    (hdis : Disjoint (selectedUsedOwners D S hz) P.capOwners)
    (hnop : noPatchPairs D S)
    (fN : NormalFace D S) (fP : PatchFace D S) (jN jP : Fin 2)
    (hm : mate D S (fN.val,jN)=(fP.val,jP))
    (hends : portArc D S hz (fN.val,jN)+portArc D S hz (fP.val,jP)=
      (Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 14)+(Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 3)) : False := by
  obtain ⟨C⟩:=nonadjacentCycle_exists D S hn hp hnop fP
  have hcard : Fintype.card (Charge D S)=7 := by rw [charge_card,hn,hp]
  have hsize : D.centralBoundary.size=7 :=
    D.centralBoundary_size.trans (D.fifteen_owner_central_counts P.boundary).1
  have hfull : Fintype.card (Charge D S)=D.centralBoundary.size := hcard.trans hsize.symm
  have hresource:=P.unselected_cap_seven_charge_resource S hz hn hp hr hdis
  rw [C.charge_arc_sum] at hresource
  have hfive:=P.unselected_full_charge_five_arc_bound S hz hfull hdis
  have hd:=C.capacity_demand hz
  rcases C.normal_mate_position fN jN jP hm with ⟨hj,hf⟩|⟨hj,hf⟩
  · have hN : C.arcs hz 2=portArc D S hz (fN.val,jN) := by
      rw [C.arcs_two,←hf]
      exact (normal_portArc_shared D S hz fN.val fN.property jN).symm
    have hP : C.capRightArc hz=portArc D S hz (fP.val,jP) := by
      rw [OriginEarStar.NonadjacentCycle.capRightArc,C.cap_face,←hj]
    have hcap : C.arcs hz 2+C.capRightArc hz+(∑ o∈P.capOwners,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤27/100 := by
      linarith only [hN,hP,hends,hfive]
    have hb:=DiskCovering.N23.Lower.Geometry.OuterNormalCapPriceInput.paired_outer_normal_bound
      (C.arcs_mem hz) (C.capLeftArc_mem hz) (C.capRightArc_mem hz)
      hresource hcap P.capOwners_arc.le
    linarith only [hd,hb]
  · have hN : C.arcs hz 0=portArc D S hz (fN.val,jN) := by
      rw [C.arcs_zero,←hf]
      exact (normal_portArc_shared D S hz fN.val fN.property jN).symm
    have hP : C.capLeftArc hz=portArc D S hz (fP.val,jP) := by
      rw [OriginEarStar.NonadjacentCycle.capLeftArc,C.cap_face,←hj]
    have hcap : C.arcs hz 0+C.capLeftArc hz+(∑ o∈P.capOwners,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤27/100 := by
      linarith only [hN,hP,hends,hfive]
    have hb:=DiskCovering.N23.Lower.Geometry.MiddleNormalCapPriceInput.paired_middle_normal_bound
      (C.arcs_mem hz) (C.capLeftArc_mem hz) (C.capRightArc_mem hz)
      hresource hcap P.capOwners_arc.le
    linarith only [hd,hb]

/-- Complete actual exclusion of the nonadjacent-patch subdomain.
The cap's common shallow site is either an actual patch ear (already
excluded) or a root neighbor. In the latter case the two original cap
end ports are mates. NN is excluded by the two-normal five-arc theorem,
PP violates noPatchPairs, and the two NP orientations use the theorem
above. The statement introduces no new geometric or scalar goal. -/
theorem unselected_cap_no_patch_pairs_impossible (S : OriginStar D)
    (hz : ShellNeighbors D S)
    (hn : Fintype.card (NormalFace D S)=3)
    (hp : Fintype.card (PatchFace D S)=2)
    (hr : (selectedRepeatedOwners D S hz).card=0)
    (hdis : Disjoint (selectedUsedOwners D S hz) P.capOwners)
    (hnop : noPatchPairs D S) : False := by
  have hnear : VoronoiAdjacent D.center S.site (P.third 0) := by
    by_contra hnot
    exact P.unselected_cap_nonneighbor_no_patch_pairs_impossible
      S hz hn hp hr hdis hnop hnot
  have hcard : Fintype.card (Charge D S)=7 := by rw [charge_card,hn,hp]
  have hsize : D.centralBoundary.size=7 :=
    D.centralBoundary_size.trans (D.fifteen_owner_central_counts P.boundary).1
  have hfull : Fintype.card (Charge D S)=D.centralBoundary.size := hcard.trans hsize.symm
  obtain ⟨p,q,_,_,_,hm,hl,hright,hal,har,_,_⟩:=
    P.unselected_full_charge_root_neighbor_mates S hz hfull hdis hnear
  by_cases hpn : normal D S p.1
  · by_cases hqn : normal D S q.1
    · have hlN : chargeOwner D S hz (.inl (⟨p.1,hpn⟩ : NormalFace D S))=P.index 14 :=
        (normal_chargeOwner_eq_portOwner D S hz ⟨p.1,hpn⟩ p.2).trans hl
      have hrN : chargeOwner D S hz (.inl (⟨q.1,hqn⟩ : NormalFace D S))=P.index 3 :=
        (normal_chargeOwner_eq_portOwner D S hz ⟨q.1,hqn⟩ q.2).trans hright
      exact P.unselected_cap_two_normal_ends_impossible
        S hz hn hp hr hdis ⟨p.1,hpn⟩ ⟨q.1,hqn⟩ hlN hrN
    · apply P.unselected_cap_nonadjacent_np_impossible
        S hz hn hp hr hdis hnop ⟨p.1,hpn⟩ ⟨q.1,hqn⟩ p.2 q.2 hm
      change portArc D S hz p+portArc D S hz q=
        (Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 14)+(Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 3)
      rw [hal,har]
  · have hqn : normal D S q.1 := by
      simpa only [hm] using hnop p hpn
    have hback : mate D S q=p := by
      rw [←hm]
      exact mate_involutive D S p
    apply P.unselected_cap_nonadjacent_np_impossible
      S hz hn hp hr hdis hnop ⟨q.1,hqn⟩ ⟨p.1,hpn⟩ q.2 p.2 hback
    change portArc D S hz q+portArc D S hz p=
      (Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 14)+(Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 3)
    rw [hal,har]
    ring

/-- The complete zero-repeat, fully unselected single-cap degree-five
residue must have adjacent actual patch faces. This does not assert
that the adjacent-patch residue has been excluded. -/
theorem unselected_cap_patches_adjacent (S : OriginStar D)
    (hz : ShellNeighbors D S)
    (hn : Fintype.card (NormalFace D S)=3)
    (hp : Fintype.card (PatchFace D S)=2)
    (hr : (selectedRepeatedOwners D S hz).card=0)
    (hdis : Disjoint (selectedUsedOwners D S hz) P.capOwners) :
    patchAdjacent D S := by
  by_contra h
  exact P.unselected_cap_no_patch_pairs_impossible
    S hz hn hp hr hdis (noPatchPairs_of_not_adjacent D S h)

/-- Direct low-degree reduction in the original single-cap geometry.
The normal/patch counts are derived from the actual short cap and the
earlier degree budget, rather than assumed by the caller. -/
theorem unselected_cap_low_degree_adjacent_residual (S : OriginStar D)
    (hz : ShellNeighbors D S) (hd : D.rootDegree≤6)
    (hr : (selectedRepeatedOwners D S hz).card=0)
    (hdis : Disjoint (selectedUsedOwners D S hz) P.capOwners) :
    D.rootDegree=5 ∧ Fintype.card (NormalFace D S)=3 ∧
      Fintype.card (PatchFace D S)=2 ∧ patchAdjacent D S := by
  have ha : P.index 0∈D.shortEarStarts := by
    apply (D.mem_shortEarStarts _).2
    exact ⟨P.cap,P.cap_outer,P.capOwners_indices.symm.trans P.capOwners_window⟩
  have hwindow : Disjoint (selectedUsedOwners D S hz)
      (DiskCovering.N23.Lower.Classification.B15ShortEars.window (P.index 0)) := by
    rwa [←P.capOwners_window]
  obtain ⟨hm,hn,hp⟩:=b15_unselected_short_cap_low_degree_five_residual
    D S P.boundary hz hd hr ha hwindow
  exact ⟨hm,hn,hp,P.unselected_cap_patches_adjacent S hz hn hp hr hdis⟩

end B15Ear
end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover

