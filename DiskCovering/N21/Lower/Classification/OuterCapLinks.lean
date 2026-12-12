module

public import DiskCovering.N21.Lower.Classification.OuterCapQuadrilateral

@[expose] public section

/-! A finite collection of actual face edges which closes the real boundary
cell frontier contains every physical neighbor of that owner.  This is the
local step needed to peel a four-owner cap without assuming a boundary-link
path or hiding a possible inner attachment in its two removed owners. -/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Basic (sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell unitBoundaryCells)

open Geometry.Rod.UnitDiskVoronoi Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiInteriorLink Geometry.UnitDiskVoronoi.VoronoiCycleFilling Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients
open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover

variable {R : ℝ} (D : StrictVoronoiCover R)

theorem shared_unit_neighbor_at_next (i : Fin D.B) {v : Fin D.m}
    (hv : v≠D.boundary.owner (D.boundary.next i)) {p : Point}
    (hp : sqNorm p=1)
    (hpi : VoronoiCell D.center (D.boundary.owner (D.boundary.next i)) p)
    (hpv : VoronoiCell D.center v p) :
    v=D.boundary.owner i ∨
      v=D.boundary.owner (D.boundary.next (D.boundary.next i)) := by
  classical
  have hvB : v∈D.boundaryOwners := by
    change v∈unitBoundaryCells D.center
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,hp,hpv⟩
  obtain ⟨k,hk⟩ := (D.owner_iff v).mp hvB
  have hik : D.boundary.next i≠k := by
    intro he
    exact hv (hk.symm.trans (congrArg D.boundary.owner he.symm))
  rcases D.boundary.shared_unit_indices_adjacent D.normalizedCover D.rho_half
    (D.boundary.next i) k hik hp hpi (by simpa only [hk] using hpv) with hh | hh
  · right
    exact hk.symm.trans (congrArg D.boundary.owner hh.symm)
  · left
    exact hk.symm.trans (congrArg D.boundary.owner (D.boundary.next_injective hh))

theorem boundary_pair_unique (i : Fin D.B) (f g : D.Face)
    (hif : D.boundary.owner i∈f.val)
    (hjf : D.boundary.owner (D.boundary.next i)∈f.val)
    (hig : D.boundary.owner i∈g.val)
    (hjg : D.boundary.owner (D.boundary.next i)∈g.val) : f=g :=
  Geometry.Radial.UnitDiskVoronoi.BoundaryFaceIncidence.boundary_pair_face_unique D.normalizedCover
    (D.owner_adjacent_next i).1 (D.boundary.switch_unit i)
    (D.boundary.switch_cells i).1 (D.boundary.switch_cells i).2 f g hif hjf hig hjg

theorem pair_faces_exhausted {a b : Fin D.m} (hab : a≠b)
    (f g : D.Face) (hfg : f≠g)
    (haf : a∈f.val) (hbf : b∈f.val) (hag : a∈g.val) (hbg : b∈g.val)
    (q : D.Face) (haq : a∈q.val) (hbq : b∈q.val) : q=f ∨ q=g := by
  classical
  let hadj : VoronoiAdjacent D.center a b :=
    ⟨hab,D.witness f,D.witness_nearest f haf,D.witness_nearest f hbf⟩
  let e : Edge D.center := edgeOfAdjacent hadj
  have hf : touch f e := by simp [touch,e,edgeOfAdjacent,Finset.insert_subset_iff,Finset.singleton_subset_iff,haf,hbf]
  have hg : touch g e := by simp [touch,e,edgeOfAdjacent,Finset.insert_subset_iff,Finset.singleton_subset_iff,hag,hbg]
  have hq : touch q e := by simp [touch,e,edgeOfAdjacent,Finset.insert_subset_iff,Finset.singleton_subset_iff,haq,hbq]
  by_contra! hne
  have hsub : ({f,g,q} : Finset D.Face)⊆Finset.univ.filter (fun s=>touch s e) := by
    intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> simp [hf,hg,hq]
  have hc := Finset.card_le_card hsub
  have hthree : ({f,g,q} : Finset D.Face).card=3 := by simp [hfg,hne.1.symm,hne.2.symm]
  have htwo := touching_faces_card_le_two D.normalizedCover e
  change (Finset.univ.filter (fun s : D.Face => touch s e)).card ≤ 2 at htwo
  rw [hthree] at hc
  omega

/-- Every genuine neighbor lies in a proposed finite local chain once the
chain contains the two physical boundary neighbors and is closed under
all actual incident faces.  Its completeness is a theorem about the
connected real convex-cell frontier. -/
theorem boundary_neighbors_of_closed_faces (i : Fin D.B)
    (S : Finset (Fin D.m))
    (hleft : D.boundary.owner i∈S)
    (hright : D.boundary.owner (D.boundary.next (D.boundary.next i))∈S)
    (hself : D.boundary.owner (D.boundary.next i)∉S)
    (hclosed : ∀ f : D.Face,D.boundary.owner (D.boundary.next i)∈f.val →
      (∃ s∈S,s∈f.val) → f.val⊆insert (D.boundary.owner (D.boundary.next i)) S)
    {v : Fin D.m}
    (hv : VoronoiAdjacent D.center (D.boundary.owner (D.boundary.next i)) v) : v∈S := by
  classical
  let b := D.boundary.owner (D.boundary.next i)
  by_contra hvS
  let Piece : Fin D.m→Set Point := fun j=>
    {p | VoronoiCell D.center b p ∧ VoronoiCell D.center j p}
  let U : Set Point := {p | VoronoiCell D.center b p ∧ sqNorm p=1}
  let A : Set Point := U∪⋃ j : Fin D.m,if j∈S then Piece j else ∅
  let B : Set Point := ⋃ j : Fin D.m,if j≠b ∧ j∉S then Piece j else ∅
  have hPiece (j : Fin D.m) : IsClosed (Piece j) :=
    (voronoiCell_isClosed D.center b).inter (voronoiCell_isClosed D.center j)
  have hU : IsClosed U := (voronoiCell_isClosed D.center b).inter
    (isClosed_eq (by fun_prop [sqNorm]) continuous_const)
  have hA : IsClosed A := by
    apply hU.union
    apply isClosed_iUnion_of_finite
    intro j
    by_cases hj : j∈S <;> simp [hj,hPiece]
  have hB : IsClosed B := by
    apply isClosed_iUnion_of_finite
    intro j
    by_cases hj : j≠b ∧ j∉S <;> simp [hj,hPiece]
  have hfrontCell {p : Point}
      (hp : p∈frontier {q : Point | VoronoiCell D.center b q}) :
      VoronoiCell D.center b p := by
    have hh := hp.1
    rwa [(voronoiCell_isClosed D.center b).closure_eq] at hh
  have hcover : frontier {q : Point | VoronoiCell D.center b q}⊆A∪B := by
    intro p hp
    have hpb := hfrontCell hp
    rcases Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.frontier_unit_or_neighbor hp with hu | ⟨j,hj,hpj⟩
    · exact Or.inl (Or.inl ⟨hpb,hu⟩)
    · have hjb : j≠b := (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hj).1.symm
      by_cases hjS : j∈S
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j,by simp [hjS,Piece,hpb,hpj]⟩))
      · exact Or.inr (Set.mem_iUnion.mpr ⟨j,by simp [hjb,hjS,Piece,hpb,hpj]⟩)
  have hdisj : ∀ p,p∈A → p∈B → False := by
    intro p hpA hpB
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hpB
    by_cases hJ : j≠b ∧ j∉S
    · have hpj : VoronoiCell D.center b p ∧ VoronoiCell D.center j p := by
        simpa [hJ,Piece] using hj
      rcases hpA with hpU | hpA
      · rcases D.shared_unit_neighbor_at_next i hJ.1 hpU.2 hpU.1 hpj.2 with he | he
        · exact hJ.2 (by simpa only [he] using hleft)
        · exact hJ.2 (by simpa only [he] using hright)
      · obtain ⟨s,hs⟩ := Set.mem_iUnion.mp hpA
        by_cases hsS : s∈S
        · have hps : VoronoiCell D.center b p ∧ VoronoiCell D.center s p := by
            simpa [hsS,Piece] using hs
          have hbs : b≠s := by
            intro he
            apply hself
            change b ∈ S
            rwa [he]
          have hsj : s≠j := fun he=>hJ.2 (he ▸ hsS)
          obtain ⟨f,hf,_⟩ := D.triple_tie_exhaustive hbs hsj hJ.1.symm hpj.1 hps.2 hpj.2
          have hjmem : j∈insert b S := hclosed f (by change b ∈ f.val; rw [hf]; simp)
            ⟨s,hsS,by rw [hf]; simp⟩ (by rw [hf]; simp)
          rcases Finset.mem_insert.mp hjmem with he | he
          · exact hJ.1 he
          · exact hJ.2 he
        · simp [hsS] at hs
    · simp [hJ] at hj
  have hAne : (frontier {q : Point | VoronoiCell D.center b q}∩A).Nonempty := by
    let p := D.boundary.switch i
    have hpb : VoronoiCell D.center b p := (D.boundary.switch_cells i).2
    have hp : sqNorm p=1 := D.boundary.switch_unit i
    exact ⟨p,unit_cell_frontier hp hpb,Or.inl ⟨hpb,hp⟩⟩
  have hBne : (frontier {q : Point | VoronoiCell D.center b q}∩B).Nonempty := by
    obtain ⟨p,hpb,hpv⟩ := hv.2
    change VoronoiCell D.center b p at hpb
    have hvb : v ≠ b := hv.1.symm
    exact ⟨p,shared_point_frontier D.normalizedCover hv.1 hpb hpv,
      Set.mem_iUnion.mpr ⟨v,by simp [hvb,hvS,Piece,hpb,hpv]⟩⟩
  obtain ⟨p,_,hpA,hpB⟩ :=
    (isPreconnected_closed_iff.mp (cell_frontier_connected D.normalizedCover b).2)
      A B hA hB hcover hAne hBne
  exact hdisj p hpA hpB

namespace ActualAngularCycle

variable {D} (C : D.ActualAngularCycle)

theorem unused_owner_of_closed_outer_faces (i : Fin D.B) (S : Finset (Fin D.m))
    (hleft : D.boundary.owner i∈S)
    (hright : D.boundary.owner (D.boundary.next (D.boundary.next i))∈S)
    (hself : D.boundary.owner (D.boundary.next i)∉S)
    (hS : S⊆D.boundaryOwners)
    (hclosed : ∀ f : D.Face,D.boundary.owner (D.boundary.next i)∈f.val →
      (∃ s∈S,s∈f.val) → f.val⊆insert (D.boundary.owner (D.boundary.next i)) S) :
    D.boundary.next i∉C.supportOwners := by
  intro hi
  obtain ⟨j,hj⟩ := (C.mem_supportOwners _).mp hi
  have hmf : D.boundary.owner (D.boundary.next i)∈(C.support j).outside.val := by
    rw [(C.support j).outside_eq,hj]
    simp
  have hvf : C.cycle.vertex j∈(C.support j).outside.val := by
    rw [(C.support j).outside_eq]
    simp
  have hne : D.boundary.owner (D.boundary.next i)≠C.cycle.vertex j := by
    intro he
    apply C.vertex_is_interior j
    exact he ▸ ((D.owner_iff _).mpr ⟨D.boundary.next i,rfl⟩)
  have hadj : VoronoiAdjacent D.center (D.boundary.owner (D.boundary.next i))
      (C.cycle.vertex j) :=
    ⟨hne,D.witness (C.support j).outside,D.witness_nearest _ hmf,D.witness_nearest _ hvf⟩
  exact C.vertex_is_interior j (hS
    (D.boundary_neighbors_of_closed_faces i S hleft hright hself hclosed hadj))

end ActualAngularCycle

def NoInnerNeighbor (o : Fin D.B) : Prop :=
  ∀ v∈D.interiorSites,¬VoronoiAdjacent D.center (D.boundary.owner o) v

theorem outer_ear_no_inner (i : Fin D.B) (f : D.Face)
    (hf : f.val={D.boundary.owner i,D.boundary.owner (D.boundary.next i),
      D.boundary.owner (D.boundary.next (D.boundary.next i))}) :
    D.NoInnerNeighbor (D.boundary.next i) := by
  intro v hv hadj
  have hinner := (Finset.mem_sdiff.mp hv).2
  rcases D.outer_ear_neighbors i f hf hadj with he | he
  · exact hinner (by simpa only [he] using ((D.owner_iff _).mpr ⟨i,rfl⟩))
  · exact hinner (by simpa only [he] using
      ((D.owner_iff _).mpr ⟨D.boundary.next (D.boundary.next i),rfl⟩))

theorem no_inner_neighbor_of_closed_outer_faces (i : Fin D.B) (S : Finset (Fin D.m))
    (hleft : D.boundary.owner i∈S)
    (hright : D.boundary.owner (D.boundary.next (D.boundary.next i))∈S)
    (hself : D.boundary.owner (D.boundary.next i)∉S)
    (hS : S⊆D.boundaryOwners)
    (hclosed : ∀ f : D.Face,D.boundary.owner (D.boundary.next i)∈f.val →
      (∃ s∈S,s∈f.val) → f.val⊆insert (D.boundary.owner (D.boundary.next i)) S) :
    D.NoInnerNeighbor (D.boundary.next i) := by
  intro v hv hadj
  exact (Finset.mem_sdiff.mp hv).2 (hS
    (D.boundary_neighbors_of_closed_faces i S hleft hright hself hclosed hadj))

namespace ActualAngularCycle

variable {D} (C : D.ActualAngularCycle)

theorem owner_unused_of_no_inner {o : Fin D.B} (ho : D.NoInnerNeighbor o) :
    o∉C.supportOwners := by
  intro hused
  obtain ⟨j,hj⟩ := (C.mem_supportOwners o).mp hused
  have hmf : D.boundary.owner o∈(C.support j).outside.val := by
    rw [(C.support j).outside_eq,hj]
    simp
  have hvf : C.cycle.vertex j∈(C.support j).outside.val := by
    rw [(C.support j).outside_eq]
    simp
  have hne : D.boundary.owner o≠C.cycle.vertex j := by
    intro he
    apply C.vertex_is_interior j
    exact he ▸ ((D.owner_iff _).mpr ⟨o,rfl⟩)
  exact ho (C.cycle.vertex j)
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,C.vertex_is_interior j⟩)
    ⟨hne,D.witness (C.support j).outside,D.witness_nearest _ hmf,D.witness_nearest _ hvf⟩

end ActualAngularCycle
end StrictVoronoiCover
end
end DiskCovering.N21.Lower.Classification
