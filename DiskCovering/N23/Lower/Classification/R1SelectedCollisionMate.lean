module

public import DiskCovering.N23.Lower.Classification.IsolatedNonneighborPatch
public import DiskCovering.N23.Lower.Classification.R1CapCollision

@[expose] public section

/-! A repeated selected physical owner in the single-deep B14 parent
has a true root-spoke mate. The possible isolated nonneighbor is removed
by the original short-patch terminal-owner obstruction. The resulting
ports retain the original rim edges and physical owner; no NN/NP/PP
pattern is assumed and no global support injection is asserted. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open scoped Classical BigOperators
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

private theorem chargeEdge_selected (hz : ShellNeighbors D S) (c : Charge D S) :
    chargeEdge D S hz c∈selectedRimEdges D S hz :=
  Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩

/-- Both sides of a zero fan can be selected only when their common
physical shallow vertex is adjacent to the original deep root. -/
theorem selected_zero_is_root_neighbor (hz : ShellNeighbors D S)
    (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size)
    (hprev : previous D.centralBoundary i∈selectedRimEdges D S hz)
    (hthis : i∈selectedRimEdges D S hz) (hzero : D.fanLength i=0) :
    VoronoiAdjacent D.center S.site (D.centralBoundary.vertex i) := by
  by_contra hnot
  have hp:= (mem_selectedRimEdges_iff D S hz (previous D.centralBoundary i)).mp hprev
  simp only [next_previous] at hp
  have hn:= (mem_selectedRimEdges_iff D S hz i).mp hthis
  obtain ⟨f,hshort,hidx⟩:=isolated_nonneighbor_short_patch D S hz hd i hnot
    (hp.resolve_right hnot) (hn.resolve_left hnot)
  have hinside:=partner_two_rim_inside D S hd f
    ((shortPatch_iff_partner_two_rim D S hz hd f).mp hshort)
  obtain ⟨j,k,hjk,hj,hk⟩:=local_ear_ports D S hz hd f hinside
  have howners : chargeOwner D S hz (.inr (f,j))=chargeOwner D S hz (.inr (f,k)) := by
    change D.supportOwner (portEdge D S hz f.val j)=D.supportOwner (portEdge D S hz f.val k)
    rw [hj,hk,hidx]
    exact (D.fan_zero_iff_support_repeat hq i).mp hzero
  exact hjk (patch_terminal_owner_injective D S hz f howners)

/-- The two original faces at the repeated root spoke, with their
actual directed left and right rim ports. -/
theorem selected_zero_root_mate (hz : ShellNeighbors D S)
    (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size)
    (hprev : previous D.centralBoundary i∈selectedRimEdges D S hz)
    (hthis : i∈selectedRimEdges D S hz) (hzero : D.fanLength i=0) :
    ∃ p q : Port D S,
      other p.1 p.2=D.centralBoundary.vertex i ∧
      other q.1 q.2=D.centralBoundary.vertex i ∧
      p.1≠q.1 ∧ mate D S p=q ∧
      portEdge D S hz p.1 p.2=previous D.centralBoundary i ∧
      portEdge D S hz q.1 q.2=i :=
  root_neighbor_rim_ports D S hz i
    (selected_zero_is_root_neighbor D S hz hd hq i hprev hthis hzero)

/-- Every actual selected B14 collision has an original root-spoke
mate whose two rim edges are exactly the colliding charge edges. The
orientation alternative comes only from the original collision theorem.
-/
theorem selected_collision_has_mate_b14 (hz : ShellNeighbors D S)
    (hB : D.B=14) (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    {c d : Charge D S} (hne : c≠d)
    (he : chargeOwner D S hz c=chargeOwner D S hz d) :
    ∃ p q : Port D S,p.1≠q.1 ∧ mate D S p=q ∧ other p.1 p.2=other q.1 q.2 ∧
      ((portEdge D S hz p.1 p.2=chargeEdge D S hz c ∧
        portEdge D S hz q.1 q.2=chargeEdge D S hz d) ∨
       (portEdge D S hz p.1 p.2=chargeEdge D S hz d ∧
        portEdge D S hz q.1 q.2=chargeEdge D S hz c)) := by
  have make (c d : Charge D S)
      (hz0 : D.fanLength (finRotate D.centralBoundary.size (chargeEdge D S hz c))=0)
      (hnext : chargeEdge D S hz d=
        finRotate D.centralBoundary.size (chargeEdge D S hz c)) :
      ∃ p q : Port D S,p.1≠q.1 ∧ mate D S p=q ∧ other p.1 p.2=other q.1 q.2 ∧
        portEdge D S hz p.1 p.2=chargeEdge D S hz c ∧
        portEdge D S hz q.1 q.2=chargeEdge D S hz d := by
    let i:=finRotate D.centralBoundary.size (chargeEdge D S hz c)
    have hp : previous D.centralBoundary i=chargeEdge D S hz c :=
      (finRotate D.centralBoundary.size).symm_apply_apply _
    have hi : i=chargeEdge D S hz d:=hnext.symm
    obtain ⟨p,q,hpother,hqother,hfaces,hmate,hpedge,hqedge⟩:=
      selected_zero_root_mate D S hz hd hq i
        (hp.symm ▸ chargeEdge_selected D S hz c)
        (hi.symm ▸ chargeEdge_selected D S hz d) hz0
    exact ⟨p,q,hfaces,hmate,hpother.trans hqother.symm,hpedge.trans hp,hqedge.trans hi⟩
  rcases selected_collision_zero_b14 D S hz hB hq hne he with h | h
  · obtain ⟨p,q,hf,hm,ho,hp,hq'⟩:=make c d h.1 h.2
    exact ⟨p,q,hf,hm,ho,Or.inl ⟨hp,hq'⟩⟩
  · obtain ⟨p,q,hf,hm,ho,hp,hq'⟩:=make d c h.1 h.2
    exact ⟨p,q,hf,hm,ho,Or.inr ⟨hp,hq'⟩⟩

private theorem nonnormal_port_same_edge (hz : ShellNeighbors D S)
    (f : PatchFace D S) (j : Fin 2) (p : Port D S)
    (he : portEdge D S hz p.1 p.2=portEdge D S hz f.val j) :
    p=(f.val,j) := by
  have hn : ¬normal D S p.1 := by
    intro hp
    have hnormal := normalIndex_normal D S p.1 hp
    rw [←normal_portEdge D S hz p.1 hp p.2,he] at hnormal
    exact nonnormal_port_unused D S hz f.val f.property j hnormal
  obtain ⟨hf,hj⟩:=nonnormal_port_injective D S hz hn f.property he
  exact Prod.ext hf hj

private theorem normal_port_same_edge_face (hz : ShellNeighbors D S)
    (f : NormalFace D S) (p : Port D S)
    (he : portEdge D S hz p.1 p.2=normalIndex D S f.val f.property) :
    p.1=f.val := by
  have hnormal : normalEdge D S (portEdge D S hz p.1 p.2) :=
    he.symm ▸ normalIndex_normal D S f.val f.property
  have hface:=port_of_normal_edge D S hz p.1 p.2 hnormal
  rw [he,normalIndex_face] at hface
  exact Subtype.ext hface.symm

/-- A colliding N/P pair also comes from the actual common spoke.
The normal charge has two possible ports, so the precise original port
is produced existentially rather than fixed by an artificial ordering.
-/
theorem normal_patch_collision_mate_b14 (hz : ShellNeighbors D S)
    (hB : D.B=14) (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (f : NormalFace D S) (g : PatchFace D S) (k : Fin 2)
    (he : chargeOwner D S hz (.inl f)=chargeOwner D S hz (.inr (g,k))) :
    ∃ j : Fin 2,mate D S (f.val,j)=(g.val,k) := by
  have hne : (Sum.inl f : Charge D S)≠Sum.inr (g,k) := by
    intro h
    cases h
  obtain ⟨p,q,_,hmate,_,hports⟩:=selected_collision_has_mate_b14 D S hz hB hd hq hne he
  rcases hports with h | h
  · have hpf : p.1=f.val:=normal_port_same_edge_face D S hz f p h.1
    have hp : p=(f.val,p.2):=Prod.ext hpf rfl
    have hq' : q=(g.val,k):=nonnormal_port_same_edge D S hz g k q h.2
    exact ⟨p.2,(congrArg (mate D S) hp.symm).trans (hmate.trans hq')⟩
  · have hp : p=(g.val,k):=nonnormal_port_same_edge D S hz g k p h.1
    have hqf : q.1=f.val:=normal_port_same_edge_face D S hz f q h.2
    have hq' : q=(f.val,q.2):=Prod.ext hqf rfl
    have hm : mate D S (g.val,k)=(f.val,q.2):=
      (congrArg (mate D S) hp.symm).trans (hmate.trans hq')
    refine ⟨q.2,?_⟩
    have hh:=congrArg (mate D S) hm
    rw [mate_involutive] at hh
    exact hh.symm

/-- In particular, two colliding original patch ports of different
patch faces are automatically mates. This is the missing geometric
producer for the repeated-PP scalar consumer. -/
theorem patch_collision_mate_b14 (hz : ShellNeighbors D S)
    (hB : D.B=14) (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (f g : PatchFace D S) (j k : Fin 2) (hfg : f≠g)
    (he : chargeOwner D S hz (.inr (f,j))=chargeOwner D S hz (.inr (g,k))) :
    mate D S (f.val,j)=(g.val,k) := by
  have hne : (Sum.inr (f,j) : Charge D S)≠Sum.inr (g,k) := by
    intro h
    exact hfg (congrArg Prod.fst (Sum.inr.inj h))
  obtain ⟨p,q,_,hmate,_,hports⟩:=selected_collision_has_mate_b14 D S hz hB hd hq hne he
  rcases hports with h | h
  · have hp : p=(f.val,j):=nonnormal_port_same_edge D S hz f j p h.1
    have hq' : q=(g.val,k):=nonnormal_port_same_edge D S hz g k q h.2
    simpa only [hp,hq'] using hmate
  · have hp : p=(g.val,k):=nonnormal_port_same_edge D S hz g k p h.1
    have hq' : q=(f.val,j):=nonnormal_port_same_edge D S hz f j q h.2
    have hm : mate D S (g.val,k)=(f.val,j):=by simpa only [hp,hq'] using hmate
    have hh:=congrArg (mate D S) hm
    rw [mate_involutive] at hh
    exact hh.symm

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
