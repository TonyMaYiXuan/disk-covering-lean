module

public import DiskCovering.N23.Lower.Classification.B15UnselectedCapThreeFan

@[expose] public section

/-! The two ends of an omitted single-cap three-fan retain their
actual spoke incidence when its shallow vertex is a root neighbor.
The ports belong to distinct original star faces and are the genuine
mate pair. Their paired radius therefore uses max of the two original
arcs. This module does not price independent surrogate patch ends and
does not identify two different patch phases.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

namespace OriginEarStar
variable (S : OriginStar D)

/-- Two distinct actual star faces have only the two incidences at
their shared root spoke. Thus their specified ports must be mates. -/
theorem mate_eq_of_same_endpoint {p q : Port D S}
    (hface : p.1≠q.1) (hend : other p.1 p.2=other q.1 q.2) :
    mate D S p=q := by
  have he : endpoint D S p.1 p.2=endpoint D S q.1 q.2 := Subtype.ext hend
  have hinc : endpoint D S p.1 p.2∈spokeIncidence D S q.1 := by
    rw [he]
    exact endpoint_incident D S q.1 q.2
  have hf : (mate D S p).1=q.1 :=
    ((spokeSystem D S).other_unique p.1
      ⟨endpoint D S p.1 p.2,endpoint_incident D S p.1 p.2⟩
      q.1 hface.symm hinc).symm
  apply Prod.ext hf
  apply (other q.1).injective
  have hh := mate_endpoint D S p
  rw [hf] at hh
  exact hh.trans hend

theorem pairedArc_eq_max_of_same_endpoint (hz : ShellNeighbors D S)
    {p q : Port D S} (hface : p.1≠q.1)
    (hend : other p.1 p.2=other q.1 q.2) :
    pairedArc D S hz p=max (portArc D S hz p) (portArc D S hz q) ∧
      pairedArc D S hz q=max (portArc D S hz p) (portArc D S hz q) := by
  have hm := mate_eq_of_same_endpoint D S hface hend
  have hr : mate D S q=p := by
    rw [←hm]
    exact mate_involutive D S p
  constructor
  · simp only [pairedArc,hm]
  · rw [pairedArc,hr,max_comm]

private theorem portEdge_at_rim_endpoint (hz : ShellNeighbors D S)
    (p : Port D S) (i : Fin D.centralBoundary.size)
    (he : other p.1 p.2=D.centralBoundary.vertex i) :
    portEdge D S hz p.1 p.2=
      if forward D S p.1 p.2 then i else DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D.centralBoundary i := by
  have hi : endpointIndex D S hz p.1 p.2=i :=
    D.centralBoundary.vertex.injective ((endpointIndex_eq D S hz p.1 p.2).trans he)
  simp only [portEdge,hi,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous]

/-- At any original rim vertex joined to the root, the two adjacent
rim edges have actual opposite spoke ports. This construction does not
assume the two faces are normal or that they are both patch faces. -/
theorem root_neighbor_rim_ports (hz : ShellNeighbors D S)
    (i : Fin D.centralBoundary.size)
    (hnear : VoronoiAdjacent D.center S.site (D.centralBoundary.vertex i)) :
    ∃ p q : Port D S,
      other p.1 p.2=D.centralBoundary.vertex i ∧
      other q.1 q.2=D.centralBoundary.vertex i ∧
      p.1≠q.1 ∧ mate D S p=q ∧
      portEdge D S hz p.1 p.2=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D.centralBoundary i ∧
      portEdge D S hz q.1 q.2=i := by
  let e : Spoke D S := ⟨D.centralBoundary.vertex i,hnear⟩
  have hcard : (Finset.univ.filter (fun f : Face D S=>e∈spokeIncidence D S f)).card=2 :=
    (spokeSystem D S).edge_two e
  obtain ⟨f,hf⟩ := Finset.card_pos.mp (show
      0<(Finset.univ.filter (fun f : Face D S=>e∈spokeIncidence D S f)).card by
        rw [hcard]
        decide)
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hf).2
  let p : Port D S := (f,j)
  have he : other p.1 p.2=D.centralBoundary.vertex i := congrArg Subtype.val hj
  have hem : other (mate D S p).1 (mate D S p).2=D.centralBoundary.vertex i :=
    (mate_endpoint D S p).trans he
  have hpEdge := portEdge_at_rim_endpoint D S hz p i he
  have hmEdge := portEdge_at_rim_endpoint D S hz (mate D S p) i hem
  by_cases hforward : forward D S p.1 p.2
  · have hback : ¬forward D S (mate D S p).1 (mate D S p).2 := by
      intro hh
      exact ((mate_forward D S p).mp hh) hforward
    refine ⟨mate D S p,p,hem,he,mate_face_ne D S p,
      mate_involutive D S p,?_,?_⟩
    · simpa only [ite_eq_right hback] using hmEdge
    · simpa only [ite_eq_left hforward] using hpEdge
  · have hmforward : forward D S (mate D S p).1 (mate D S p).2 :=
      (mate_forward D S p).mpr hforward
    refine ⟨p,mate D S p,he,hem,(mate_face_ne D S p).symm,rfl,?_,?_⟩
    · simpa only [ite_eq_right hforward] using hpEdge
    · simpa only [ite_eq_left hmforward] using hmEdge

end OriginEarStar

namespace B15Ear
variable {D} (P : D.B15Ear)

/-- If the actual common shallow site of the centered three-fan is a
root neighbor, the two extreme selected owners 14 and 3 are attached to
different star faces through a single true mate pair. Their common
paired arc is max of the two original responsibility arcs. -/
theorem unselected_full_charge_root_neighbor_mates (S : OriginStar D)
    (hz : ShellNeighbors D S)
    (hfull : Fintype.card (Charge D S)=D.centralBoundary.size)
    (hdis : Disjoint (selectedUsedOwners D S hz) P.capOwners)
    (hnear : VoronoiAdjacent D.center S.site (P.third 0)) :
    ∃ p q : Port D S,
      other p.1 p.2=P.third 0 ∧ other q.1 q.2=P.third 0 ∧
      p.1≠q.1 ∧ mate D S p=q ∧
      D.supportOwner (portEdge D S hz p.1 p.2)=P.index 14 ∧
      D.supportOwner (portEdge D S hz q.1 q.2)=P.index 3 ∧
      portArc D S hz p=(Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 14) ∧
      portArc D S hz q=(Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 3) ∧
      pairedArc D S hz p=max ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 14)) ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 3)) ∧
      pairedArc D S hz q=max ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 14)) ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 3)) := by
  obtain ⟨i,hlen,hleft,hright,h13,h0,h1,henergy⟩ :=
    P.unselected_full_charge_same_shallow_cluster S hz hfull hdis
  have hn : VoronoiAdjacent D.center S.site (D.centralBoundary.vertex i) := by
    rwa [h0] at hnear
  obtain ⟨p,q,hp,hq,hne,hm,hpe,hqe⟩ := root_neighbor_rim_ports D S hz i hn
  have hl : D.supportOwner (portEdge D S hz p.1 p.2)=P.index 14 := by
    rw [hpe]
    exact hleft
  have hr : D.supportOwner (portEdge D S hz q.1 q.2)=P.index 3 := by
    rw [hqe]
    exact hright
  have hal : portArc D S hz p=(Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 14) := by
    unfold portArc
    rw [hl]
  have har : portArc D S hz q=(Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 3) := by
    unfold portArc
    rw [hr]
  have hpair := pairedArc_eq_max_of_same_endpoint D S hz hne (hp.trans hq.symm)
  rw [hal,har] at hpair
  exact ⟨p,q,hp.trans h0.symm,hq.trans h0.symm,hne,hm,hl,hr,hal,har,hpair.1,hpair.2⟩

end B15Ear
end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
