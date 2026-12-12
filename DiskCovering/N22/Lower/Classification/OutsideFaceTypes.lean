module

public import DiskCovering.N22.Lower.Classification.OutsideInteriorEdges
public import DiskCovering.N22.Lower.Classification.BoundaryChordOrder
public import DiskCovering.N22.Lower.Classification.BoundaryOrientation

@[expose] public section

/-!
Local actual annulus transport.  A positively oriented cross edge from a
C vertex to an owner either enters that C edge's original supporting IIO
face, or enters an actual IOO face.  For B=13 the two owner vertices of an
IOO face are consecutive in the original unit-circle owner order, and the
positive orientation chooses the forward successor.
-/

namespace DiskCovering.N22.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open scoped BigOperators Classical
noncomputable section

theorem ActualFace.next_positive_edges {m : ℕ} {centers : Fin m → Point}
    (f : ActualFace centers) (e : Fin m×Fin m) (he : e∈ActualFace.positiveEdges f) :
    ∃ k,e.1≠k ∧ e.2≠k ∧ f.val={e.1,e.2,k} ∧
      (e.2,k)∈ActualFace.positiveEdges f ∧ (k,e.1)∈ActualFace.positiveEdges f := by
  let a := f.labels 0
  let b := ActualFace.positiveSecond f
  let c := ActualFace.positiveThird f
  have hd := ActualFace.positive_labels f
  have hab : a≠b := hd.1
  have hbc : b≠c := hd.2.1
  have hac : a≠c := hd.2.2.1
  have ha : a∈f.val := hd.2.2.2.1
  have hb : b∈f.val := hd.2.2.2.2.1
  have hc : c∈f.val := hd.2.2.2.2.2
  have hcases : e=(a,b) ∨ e=(b,c) ∨ e=(c,a) := by
    simpa only [ActualFace.positiveEdges,Finset.mem_insert,Finset.mem_singleton,a,b,c]
      using he
  rcases hcases with rfl | rfl | rfl
  · exact ⟨c,hac,hbc,ActualFace.eq_three_members f hab hac hbc ha hb hc,
      by simp [ActualFace.positiveEdges,b,c],by simp [ActualFace.positiveEdges,a,c]⟩
  · exact ⟨a,hab.symm,hac.symm,
      ActualFace.eq_three_members f hbc hab.symm hac.symm hb hc ha,
      by simp [ActualFace.positiveEdges,a,c],by simp [ActualFace.positiveEdges,a,b]⟩
  · exact ⟨b,hbc.symm,hab,ActualFace.eq_three_members f hac.symm hbc.symm hab hc ha hb,
      by simp [ActualFace.positiveEdges,a,b],by simp [ActualFace.positiveEdges,b,c]⟩

namespace StrictVoronoiCover

variable (D : StrictVoronoiCover)

/-- Both orientations at a true edge incident to an interior site occur
in actual faces. -/
theorem exists_positive_face_at_interior_edge (x y : Fin D.m)
    (hx : x∉D.boundaryOwners) (hxy : VoronoiAdjacent D.center x y) :
    ∃ f:D.Face,(x,y)∈f.positiveEdges := by
  obtain ⟨f,hxf,hyf⟩ := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbor_has_face D.normalizedCover hx
    (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hxy)
  rcases (f.positive_edge_iff_pair (x,y) hxy.1).mpr ⟨hxf,hyf⟩ with h | h
  · exact ⟨f,h⟩
  · obtain ⟨g,hgf,hxg,hyg⟩ := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_edge_second_face
      D.normalizedCover hx f hxf hyf hxy.1
    rcases (g.positive_edge_iff_pair (x,y) hxy.1).mpr ⟨hxg,hyg⟩ with hg | hg
    · exact ⟨g,hg⟩
    · exact False.elim (hgf (positive_actual_edge_unique D.distinct
        D.prepared.general_position.no_three D.prepared.general_position.no_four
        D.prepared.general_position.no_boundary_three g f (y,x) hg h))

theorem owner_mem_boundaryOwners (o : Fin D.B) : D.boundary.owner o∈D.boundaryOwners :=
  (D.owner_iff _).mpr ⟨o,rfl⟩

namespace ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

theorem cycle_vertex_mem_interior (i : Fin C.cycle.length) :
    C.cycle.vertex i∈D.interiorSites :=
  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,C.vertex_is_interior i⟩

theorem interior_pair_in_filling
    (hoff : D.originSite∉C.cycleVertices)
    (hinterior : D.interiorSites=insert D.originSite C.cycleVertices)
    (x y : Fin D.m) (hx : x∈D.interiorSites) (hy : y∈D.interiorSites)
    (hxy : VoronoiAdjacent D.center x y) :
    (⟨s(x,y),(SimpleGraph.mem_edgeSet (G := actualLinkSkeleton D.center)).2 hxy⟩ : ActualEdge D.center)
      ∈C.fillingEdges := by
  let e : ActualEdge D.center := ⟨s(x,y),(SimpleGraph.mem_edgeSet (G := actualLinkSkeleton D.center)).2 hxy⟩
  apply C.interior_edge_in_filling hoff hinterior e
  · have h := (actualEdge_mem e (actualEdgeSrc e)).mp (Or.inl rfl)
    rcases Sym2.mem_iff.mp h with h | h
    · simpa only [h] using hx
    · simpa only [h] using hy
  · have h := (actualEdge_mem e (actualEdgeDst e)).mp (Or.inr rfl)
    rcases Sym2.mem_iff.mp h with h | h
    · simpa only [h] using hx
    · simpa only [h] using hy

theorem outside_face_with_interior_pair
    (hoff : D.originSite∉C.cycleVertices)
    (hinterior : D.interiorSites=insert D.originSite C.cycleVertices)
    (f : D.Face) (hf : f∉C.fillingFaces) (x y : Fin D.m)
    (hx : x∈D.interiorSites) (hy : y∈D.interiorSites) (hxy : x≠y)
    (hxf : x∈f.val) (hyf : y∈f.val) :
    ∃ i : Fin C.cycle.length,s(x,y)=(C.skeletonEdge i).val ∧ f=(C.support i).outside := by
  have hadj : VoronoiAdjacent D.center x y :=
    ⟨hxy,D.witness f,D.witness_nearest f hxf,D.witness_nearest f hyf⟩
  let e : ActualEdge D.center := ⟨s(x,y),(SimpleGraph.mem_edgeSet (G := actualLinkSkeleton D.center)).2 hadj⟩
  have heF : e∈C.fillingEdges := C.interior_pair_in_filling hoff hinterior x y hx hy hadj
  have hef : e.val∈f.linkTriangle.edges := (f.linkTriangle_edge x y).mpr ⟨hxy,hxf,hyf⟩
  have heO := C.complement_face_edges f hf e hef
  have heC : e∈C.cycleEdges := by
    rw [← C.fillingEdges_inter_complementEdges]
    exact Finset.mem_inter.mpr ⟨heF,heO⟩
  obtain ⟨i,hei⟩ := (C.mem_cycleEdges e).mp heC
  refine ⟨i,congrArg Subtype.val hei,?_⟩
  let a := C.cycle.vertex i
  let b := C.cycle.vertex (finRotate C.cycle.length i)
  let S := C.support i
  have hab : a≠b := S.edge_ne
  have hfi : a∈f.val ∧ b∈f.val := by
    rw [hei] at hef
    exact ((f.linkTriangle_edge a b).mp hef).2
  have hinside : S.inside∈D.pairFaces a b := by
    apply (D.mem_pairFaces _ _ _).mpr
    rw [S.inside_eq]
    simp [a,b]
  have houtside : S.outside∈D.pairFaces a b := by
    apply (D.mem_pairFaces _ _ _).mpr
    rw [S.outside_eq]
    simp [a,b]
  have hne : S.inside≠S.outside := by
    intro h
    exact S.outside_not_III (h ▸ S.insideIII)
  have hpairs : D.pairFaces a b={S.inside,S.outside} := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨hinside,Finset.singleton_subset_iff.mpr houtside⟩)
    simpa [hne] using D.pairFaces_card_le_two a b hab
  have hfm : f∈D.pairFaces a b := (D.mem_pairFaces _ _ _).mpr hfi
  rw [hpairs] at hfm
  rcases Finset.mem_insert.mp hfm with h | h
  · exact False.elim (hf (by simpa only [h] using C.support_inside_in_filling i))
  · exact Finset.mem_singleton.mp h

theorem support_inside_forward (i : Fin C.cycle.length) :
    (C.cycle.vertex i,C.cycle.vertex (finRotate C.cycle.length i))∈
      (C.support i).inside.positiveEdges := by
  let e := (C.cycle.vertex i,C.cycle.vertex (finRotate C.cycle.length i))
  let S := C.support i
  have hp : e.1∈S.inside.val ∧ e.2∈S.inside.val := by rw [S.inside_eq]; simp [e]
  rcases (S.inside.positive_edge_iff_pair e S.edge_ne).mpr hp with h | h
  · exact h
  · exact False.elim ((Finset.mem_filter.mp (C.cycle.edge_mem i)).2
      (Finset.mem_biUnion.mpr ⟨S.inside,S.insideIII,h⟩))

theorem positive_cross_face_cases
    (hoff : D.originSite∉C.cycleVertices)
    (hinterior : D.interiorSites=insert D.originSite C.cycleVertices)
    (i : Fin C.cycle.length) (o : Fin D.B) (f : D.Face)
    (hpos : (C.cycle.vertex i,D.boundary.owner o)∈f.positiveEdges) :
    (o=C.nextOwner i ∧ f=(C.support i).outside) ∨
      ∃ p : Fin D.B,o≠p ∧ f.val={C.cycle.vertex i,D.boundary.owner o,D.boundary.owner p} ∧
        (D.boundary.owner o,D.boundary.owner p)∈f.positiveEdges := by
  obtain ⟨k,hak,hok,hface,hop,hka⟩ := DiskCovering.N22.Lower.Classification.ActualFace.next_positive_edges f _ hpos
  have ha : C.cycle.vertex i∈f.val := by rw [hface]; simp
  have ho : D.boundary.owner o∈f.val := by rw [hface]; simp
  have hk : k∈f.val := by rw [hface]; simp
  by_cases hkOwner : k∈D.boundaryOwners
  · obtain ⟨p,hp⟩ := (D.owner_iff k).mp hkOwner
    right
    refine ⟨p,?_,?_,?_⟩
    · intro h
      exact hok (by simpa only [h] using hp)
    · simpa only [← hp] using hface
    · simpa only [← hp] using hop
  · have hfnot : f∉C.fillingFaces := by
      intro hf
      exact ((DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.mem_IIIfaces D) f).mp (C.fillingFaces_subset_III hf)
        (D.boundary.owner o) ho (D.owner_mem_boundaryOwners o)
    have hkI : k∈D.interiorSites := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hkOwner⟩
    obtain ⟨j,hpair,hf⟩ := C.outside_face_with_interior_pair hoff hinterior f hfnot
      (C.cycle.vertex i) k (C.cycle_vertex_mem_interior i) hkI hak ha hk
    rcases Sym2.eq_iff.mp hpair with h | h
    · have hij : i=j := C.cycle.vertex_injective h.1
      subst j
      have hoo : D.boundary.owner o=D.boundary.owner (C.nextOwner i) := by
        rw [hf,(C.support i).outside_eq] at ho
        simp only [Finset.mem_insert,Finset.mem_singleton] at ho
        rcases ho with ho | ho | ho
        · exact False.elim (C.vertex_is_interior i (ho ▸ D.owner_mem_boundaryOwners o))
        · exact False.elim (C.vertex_is_interior (finRotate C.cycle.length i)
            (ho ▸ D.owner_mem_boundaryOwners o))
        · exact ho
      exact Or.inl ⟨D.owner_injective hoo,hf⟩
    · have hback : (C.cycle.vertex j,C.cycle.vertex (finRotate C.cycle.length j))∈
          f.positiveEdges := by simpa only [h.1,h.2] using hka
      have heq := positive_actual_edge_unique D.distinct D.prepared.general_position.no_three
        D.prepared.general_position.no_four D.prepared.general_position.no_boundary_three
        f (C.support j).inside _ hback (C.support_inside_forward j)
      exact False.elim (hfnot (by simpa only [heq] using C.support_inside_in_filling j))

theorem thirteen_positive_cross_face_step (hB : D.B=13)
    (hoff : D.originSite∉C.cycleVertices)
    (hinterior : D.interiorSites=insert D.originSite C.cycleVertices)
    (i : Fin C.cycle.length) (o : Fin D.B) (hstop : o≠C.nextOwner i)
    (f : D.Face) (hpos : (C.cycle.vertex i,D.boundary.owner o)∈f.positiveEdges) :
    f.val={C.cycle.vertex i,D.boundary.owner o,D.boundary.owner (D.boundary.next o)} := by
  rcases C.positive_cross_face_cases hoff hinterior i o f hpos with h | ⟨p,hop,hface,hopp⟩
  · exact False.elim (hstop h.1)
  · have hadj : VoronoiAdjacent D.center (D.boundary.owner o) (D.boundary.owner p) :=
      ⟨D.owner_injective.ne hop,D.witness f,
        D.witness_nearest f (by rw [hface]; simp),
        D.witness_nearest f (by rw [hface]; simp)⟩
    rcases D.thirteen_owner_edge_adjacent hB o p hadj with h | h
    · simpa only [← h] using hface
    · have hreverse : (D.boundary.owner p,D.boundary.owner o)∈f.positiveEdges := by
        have hforward := D.boundary_face_forward p f
          (by rw [hface]; simp) (by rw [h,hface]; simp)
        simpa only [h] using hforward
      exact False.elim (DiskCovering.N22.Lower.Classification.ActualFace.positiveEdges_no_reverse f _ hopp hreverse)

end ActualAngularCycle
end StrictVoronoiCover
end
end DiskCovering.N22.Lower.Classification
