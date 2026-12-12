module

public import DiskCovering.N23.Lower.Classification.CapAdjacentCycleCapacity
public import DiskCovering.N23.Lower.Classification.B15OuterNormalCap
public import DiskCovering.N23.Lower.Classification.B15CapShallowLens

@[expose] public section

/-! Exact cap positions in the actual adjacent-patch five-face cycle.
The surviving placements are a non-root-neighbor ear of one patch,
an NP spoke, or the PP spoke. The common shallow label and the two
original extreme owner labels are retained in every placement.
No placement is declared impossible merely from the face word. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar Energy.SupportCapacity
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

namespace B15Ear
variable {D} (P : D.B15Ear)

/-- The two original extreme owners, with either physical orientation. -/
def capEndPair (a b : Fin D.B) : Prop :=
  (a=P.index 14 ∧ b=P.index 3) ∨ (a=P.index 3 ∧ b=P.index 14)

theorem capEndPair_symm {a b : Fin D.B} (h : P.capEndPair a b) : P.capEndPair b a := by
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact Or.inr ⟨hb,ha⟩
  · exact Or.inl ⟨hb,ha⟩

theorem capEndPair_arc_sum {a b : Fin D.B} (h : P.capEndPair a b) :
    (Energy.Analytic.RadialStrictVoronoiCover.arc D) a+(Energy.Analytic.RadialStrictVoronoiCover.arc D) b=(Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 14)+(Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 3) := by
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
  · rw [ha,hb]
  · rw [ha,hb]
    ring

/-- Each disjunct records the same original shallow point and owner
labels. In the ear case the shallow point is a third vertex; it is not
silently substituted for a patch endpoint. -/
def adjacentCapPosition (S : OriginStar D) (hz : ShellNeighbors D S)
    (fC : PatchFace D S) (C : CapAdjacentCycle D S fC) : Prop :=
  (¬VoronoiAdjacent D.center S.site (P.third 0) ∧
    earVertex D S fC=P.third 0 ∧
    P.capEndPair (C.portOwner hz 0 (C.outgoing 0)) (C.portOwner hz 0 (C.incoming 0))) ∨
  (VoronoiAdjacent D.center S.site (P.third 0) ∧
    other (C.face 0) (C.incoming 0)=P.third 0 ∧
    P.capEndPair (C.portOwner hz 4 0) (C.portOwner hz 0 (C.incoming 0))) ∨
  (VoronoiAdjacent D.center S.site (P.third 0) ∧
    other (C.face 0) (C.outgoing 0)=P.third 0 ∧
    P.capEndPair (C.portOwner hz 0 (C.outgoing 0)) (C.portOwner hz 1 (C.incoming 1)))

/-- Complete physical cap classification in the adjacent five-face
ring. The NN option is removed by the existing original five-arc
two-normal inequality. All other cases retain their true ports. -/
theorem unselected_cap_adjacent_position (S : OriginStar D)
    (hz : ShellNeighbors D S)
    (hn : Fintype.card (NormalFace D S)=3)
    (hp : Fintype.card (PatchFace D S)=2)
    (hr : (selectedRepeatedOwners D S hz).card=0)
    (hdis : Disjoint (selectedUsedOwners D S hz) P.capOwners)
    (hadj : patchAdjacent D S) :
    ∃ fC : PatchFace D S,∃ C : CapAdjacentCycle D S fC,
      P.adjacentCapPosition S hz fC C := by
  have hcard : Fintype.card (Charge D S)=7 := by rw [charge_card,hn,hp]
  have hsize : D.centralBoundary.size=7 :=
    D.centralBoundary_size.trans (D.fifteen_owner_central_counts P.boundary).1
  have hfull : Fintype.card (Charge D S)=D.centralBoundary.size := hcard.trans hsize.symm
  by_cases hnear : VoronoiAdjacent D.center S.site (P.third 0)
  · obtain ⟨p,q,hpS,hqS,_,hm,hl,hright,_,_,_,_⟩:=
      P.unselected_full_charge_root_neighbor_mates S hz hfull hdis hnear
    by_cases hpn : normal D S p.1
    · by_cases hqn : normal D S q.1
      · have hlN : chargeOwner D S hz (.inl (⟨p.1,hpn⟩ : NormalFace D S))=P.index 14 :=
          (normal_chargeOwner_eq_portOwner D S hz ⟨p.1,hpn⟩ p.2).trans hl
        have hrN : chargeOwner D S hz (.inl (⟨q.1,hqn⟩ : NormalFace D S))=P.index 3 :=
          (normal_chargeOwner_eq_portOwner D S hz ⟨q.1,hqn⟩ q.2).trans hright
        exact (P.unselected_cap_two_normal_ends_impossible
          S hz hn hp hr hdis ⟨p.1,hpn⟩ ⟨q.1,hqn⟩ hlN hrN).elim
      · let fC : PatchFace D S:=⟨q.1,hqn⟩
        let fN : NormalFace D S:=⟨p.1,hpn⟩
        obtain ⟨C⟩:=capAdjacentCycle_exists D S hn hp hadj fC
        obtain ⟨hj,hf⟩:=C.normal_mate_position fN p.2 q.2 hm
        have hS : other (C.face 0) (C.incoming 0)=P.third 0 := by
          rw [C.cap_face,←hj]
          exact hqS
        have hl' : C.portOwner hz 4 0=P.index 14 := by
          dsimp only [OriginEarStar.CapAdjacentCycle.portOwner]
          rw [←hf,normal_portEdge D S hz fN.val fN.property 0,
            ←normal_portEdge D S hz fN.val fN.property p.2]
          exact hl
        have hr' : C.portOwner hz 0 (C.incoming 0)=P.index 3 := by
          dsimp only [OriginEarStar.CapAdjacentCycle.portOwner]
          rw [C.cap_face,←hj]
          exact hright
        exact ⟨fC,C,Or.inr (Or.inl ⟨hnear,hS,Or.inl ⟨hl',hr'⟩⟩)⟩
    · by_cases hqn : normal D S q.1
      · let fC : PatchFace D S:=⟨p.1,hpn⟩
        let fN : NormalFace D S:=⟨q.1,hqn⟩
        have hback : mate D S q=p := by
          rw [←hm]
          exact mate_involutive D S p
        obtain ⟨C⟩:=capAdjacentCycle_exists D S hn hp hadj fC
        obtain ⟨hj,hf⟩:=C.normal_mate_position fN q.2 p.2 hback
        have hS : other (C.face 0) (C.incoming 0)=P.third 0 := by
          rw [C.cap_face,←hj]
          exact hpS
        have hr' : C.portOwner hz 4 0=P.index 3 := by
          dsimp only [OriginEarStar.CapAdjacentCycle.portOwner]
          rw [←hf,normal_portEdge D S hz fN.val fN.property 0,
            ←normal_portEdge D S hz fN.val fN.property q.2]
          exact hright
        have hl' : C.portOwner hz 0 (C.incoming 0)=P.index 14 := by
          dsimp only [OriginEarStar.CapAdjacentCycle.portOwner]
          rw [C.cap_face,←hj]
          exact hl
        exact ⟨fC,C,Or.inr (Or.inl ⟨hnear,hS,Or.inr ⟨hr',hl'⟩⟩)⟩
      · let fC : PatchFace D S:=⟨p.1,hpn⟩
        let fP : PatchFace D S:=⟨q.1,hqn⟩
        obtain ⟨C⟩:=capAdjacentCycle_exists D S hn hp hadj fC
        obtain ⟨hj,hf,hk⟩:=C.patch_mate_position fP p.2 q.2 hm
        have hS : other (C.face 0) (C.outgoing 0)=P.third 0 := by
          rw [C.cap_face,←hj]
          exact hpS
        have hl' : C.portOwner hz 0 (C.outgoing 0)=P.index 14 := by
          dsimp only [OriginEarStar.CapAdjacentCycle.portOwner]
          rw [C.cap_face,←hj]
          exact hl
        have hr' : C.portOwner hz 1 (C.incoming 1)=P.index 3 := by
          dsimp only [OriginEarStar.CapAdjacentCycle.portOwner]
          rw [←hf,←hk]
          exact hright
        exact ⟨fC,C,Or.inr (Or.inr ⟨hnear,hS,Or.inl ⟨hl',hr'⟩⟩)⟩
  · obtain ⟨fC,j,k,hS,hjk,hl,hright,_⟩:=
      P.unselected_full_charge_nonneighbor_same_patch S hz hfull hdis hnear
    obtain ⟨C⟩:=capAdjacentCycle_exists D S hn hp hadj fC
    have hjOwner : C.portOwner hz 0 j=P.index 14 := by
      dsimp only [OriginEarStar.CapAdjacentCycle.portOwner]
      rw [C.cap_face]
      exact hl
    have hkOwner : C.portOwner hz 0 k=P.index 3 := by
      dsimp only [OriginEarStar.CapAdjacentCycle.portOwner]
      rw [C.cap_face]
      exact hright
    have hends : P.capEndPair (C.portOwner hz 0 (C.outgoing 0))
        (C.portOwner hz 0 (C.incoming 0)) := by
      rcases C.distinct_ports_cases 0 j k hjk with ⟨hj,hk⟩|⟨hj,hk⟩
      · exact Or.inr ⟨by simpa only [hk] using hkOwner,by simpa only [hj] using hjOwner⟩
      · exact Or.inl ⟨by simpa only [hj] using hjOwner,by simpa only [hk] using hkOwner⟩
    exact ⟨fC,C,Or.inl ⟨hnear,hS,hends⟩⟩

/-- All seven arcs remain in the same original deficit resource. -/
theorem adjacent_cap_resource (S : OriginStar D)
    (hz : ShellNeighbors D S)
    (hn : Fintype.card (NormalFace D S)=3)
    (hp : Fintype.card (PatchFace D S)=2)
    (hr : (selectedRepeatedOwners D S hz).card=0)
    (hdis : Disjoint (selectedUsedOwners D S hz) P.capOwners)
    (fC : PatchFace D S) (C : CapAdjacentCycle D S fC) :
    1-5*(gapCap : ℝ)≤(∑ i : Fin 7,C.arcs hz i)+(∑ o∈P.capOwners,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o) := by
  have h:=P.unselected_cap_seven_charge_resource S hz hn hp hr hdis
  rwa [C.charge_arc_sum] at h

/-- The actual placement determines which two original charge arcs
bound the five-arc window. The identities precede any scalar relaxation. -/
theorem adjacent_cap_span_cases (S : OriginStar D)
    (hz : ShellNeighbors D S) (fC : PatchFace D S) (C : CapAdjacentCycle D S fC)
    (hpos : P.adjacentCapPosition S hz fC C) :
    (C.arcs hz 3+C.arcs hz 5+(∑ o∈P.capOwners,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)=P.capFiveArc) ∨
    (C.arcs hz 2+C.arcs hz 5+(∑ o∈P.capOwners,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)=P.capFiveArc) ∨
    (C.arcs hz 3+C.arcs hz 4+(∑ o∈P.capOwners,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)=P.capFiveArc) := by
  rcases hpos with ⟨_,_,he⟩|⟨_,_,he⟩|⟨_,_,he⟩
  · have h:=P.capEndPair_arc_sum he
    change C.arcs hz 3+C.arcs hz 5=(Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 14)+(Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 3) at h
    exact Or.inl (by dsimp only [capFiveArc];linarith only [h])
  · have h:=P.capEndPair_arc_sum he
    change C.arcs hz 2+C.arcs hz 5=(Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 14)+(Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 3) at h
    exact Or.inr (Or.inl (by dsimp only [capFiveArc];linarith only [h]))
  · have h:=P.capEndPair_arc_sum he
    change C.arcs hz 3+C.arcs hz 4=(Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 14)+(Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 3) at h
    exact Or.inr (Or.inr (by dsimp only [capFiveArc];linarith only [h]))

/-- The cap-base site on the PP spoke is simultaneously an original
endpoint of both patch faces. The same identity is what permits one
two-anchor lens bound to strengthen both whole-patch capacities. -/
theorem adjacent_pp_common_shallow (S : OriginStar D)
    (fC : PatchFace D S) (C : CapAdjacentCycle D S fC)
    (hS : other (C.face 0) (C.outgoing 0)=P.third 0) :
    other (C.face 0) (C.outgoing 0)=P.third 0 ∧
      other (C.face 1) (C.incoming 1)=P.third 0 := by
  have h:=mate_endpoint D S (C.face 0,C.outgoing 0)
  rw [C.mate_outgoing,show finRotate 5 0=(1 : Fin 5) from by decide] at h
  exact ⟨hS,h.trans hS⟩

/-- Direct interface from the low-degree original problem to the
complete adjacent cycle and one of the three actual cap positions. -/
theorem unselected_cap_low_degree_adjacent_positions (S : OriginStar D)
    (hz : ShellNeighbors D S) (hd : D.rootDegree≤6)
    (hr : (selectedRepeatedOwners D S hz).card=0)
    (hdis : Disjoint (selectedUsedOwners D S hz) P.capOwners) :
    D.rootDegree=5 ∧ Fintype.card (NormalFace D S)=3 ∧
      Fintype.card (PatchFace D S)=2 ∧
      ∃ fC : PatchFace D S,∃ C : CapAdjacentCycle D S fC,
        P.adjacentCapPosition S hz fC C := by
  obtain ⟨hm,hn,hp,hadj⟩:=P.unselected_cap_low_degree_adjacent_residual S hz hd hr hdis
  exact ⟨hm,hn,hp,P.unselected_cap_adjacent_position S hz hn hp hr hdis hadj⟩

end B15Ear
end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover

