module

public import DiskCovering.N22.Lower.Classification.FillingInterior
public import DiskCovering.N22.Lower.Classification.MarkedCapacity

@[expose] public section

/-!
The actual III filling has exactly the original directed cycle as boundary.
The F₂ identity first identifies unordered edges.  No orientation is lost:
the filling is a subfamily of III, and the selected cycle already occurs in
the oriented III boundary, so its reverse cannot occur in the filling.
These statements provide the original actual triangle family and its full
boundary incidence for the subsequent finite normal forms.
-/

namespace DiskCovering.N22.Lower.Classification
open Geometry.Basic (length)

open Geometry.UnitDiskVoronoi Geometry.Rod.FiniteDirectedCycles Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section

theorem actualDirectedEdges_mono {m : ℕ} {centers : Fin m → Point}
    {F G : Finset (ActualFace centers)} (hFG : F⊆G) :
    actualDirectedEdges F⊆actualDirectedEdges G := by
  intro e he
  obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp he
  exact Finset.mem_biUnion.mpr ⟨f,hFG hf,hef⟩

namespace StrictVoronoiCover.ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

theorem skeletonEdge_injective : Function.Injective C.skeletonEdge := by
  intro i j hij
  have hp := congrArg Subtype.val hij
  change s(C.cycle.vertex i,C.cycle.vertex (finRotate C.cycle.length i))=
    s(C.cycle.vertex j,C.cycle.vertex (finRotate C.cycle.length j)) at hp
  rcases Sym2.eq_iff.mp hp with h | h
  · exact C.cycle.vertex_injective h.1
  · have hrev : (C.cycle.vertex (finRotate C.cycle.length i),C.cycle.vertex i)∈
        (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary D) := by
      rw [h.1,h.2]
      exact C.cycle.edge_mem j
    exact False.elim ((Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary_simple D).2 _ (C.cycle.edge_mem i) hrev)

theorem edgeChain_skeletonEdge (i : Fin C.cycle.length) :
    C.edgeChain (C.skeletonEdge i)=1 := by
  simp only [edgeChain,Finset.sum_apply,edgeUnitChain]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    apply ite_eq_right
    intro h
    exact hji (C.skeletonEdge_injective h.symm)
  · intro hi
    exact (hi (Finset.mem_univ _)).elim

theorem edgeChain_support (e : ActualEdge D.center) (he : C.edgeChain e≠0) :
    ∃ i : Fin C.cycle.length,e=C.skeletonEdge i := by
  by_contra! hnone
  apply he
  simp only [edgeChain,Finset.sum_apply,edgeUnitChain]
  apply Finset.sum_eq_zero
  intro i _
  simp [hnone i]

theorem filling_cycle_edge_has_face (i : Fin C.cycle.length) :
    ∃ f∈C.fillingFaces,C.cycle.vertex i∈f.val ∧
      C.cycle.vertex (finRotate C.cycle.length i)∈f.val := by
  have hb := congrFun C.fillingFaces_boundary (C.skeletonEdge i)
  rw [C.edgeChain_skeletonEdge] at hb
  simp only [Finset.sum_apply] at hb
  have hne := (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary_simple D).1 _ (C.cycle.edge_mem i)
  by_contra! hnone
  have hz : (∑ f∈C.fillingFaces,actualEdgeFaceBoundary f (C.skeletonEdge i))=0 := by
    apply Finset.sum_eq_zero
    intro f hf
    apply ite_eq_right
    intro he
    have hp := (f.linkTriangle_edge _ _).mp he
    exact hnone f hf hp.2.1 hp.2.2
  rw [hz] at hb
  norm_num at hb

theorem cycle_edge_mem_filling_boundary (i : Fin C.cycle.length) :
    (C.cycle.vertex i,C.cycle.vertex (finRotate C.cycle.length i))∈
      actualDirectedBoundary C.fillingFaces := by
  obtain ⟨f,hf,hleft,hright⟩ := C.filling_cycle_edge_has_face i
  let e := (C.cycle.vertex i,C.cycle.vertex (finRotate C.cycle.length i))
  have heIII : e∈(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary D) := C.cycle.edge_mem i
  have hnrev : e.swap∉actualDirectedEdges (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D) :=
    (Finset.mem_filter.mp heIII).2
  have hne : e.1≠e.2 := (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary_simple D).1 e heIII
  have hpos : e∈f.positiveEdges := by
    rcases (f.positive_edge_iff_pair e hne).mpr ⟨hleft,hright⟩ with hp | hn
    · exact hp
    · exact False.elim (hnrev (Finset.mem_biUnion.mpr
        ⟨f,C.fillingFaces_subset_III hf,hn⟩))
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_biUnion.mpr ⟨f,hf,hpos⟩,?_⟩
  intro hn
  exact hnrev (actualDirectedEdges_mono C.fillingFaces_subset_III hn)

theorem filling_boundary_subset_cycle :
    actualDirectedBoundary C.fillingFaces⊆C.cycle.edges := by
  intro e he
  have heall := (Finset.mem_filter.mp he).1
  have hnrev := (Finset.mem_filter.mp he).2
  obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp heall
  obtain ⟨hne,k,hik,hjk,hif,hjf,hkf,_⟩ :=
    f.positive_edge_side D.prepared.general_position.no_three e hef
  let edge : ActualEdge D.center := ⟨s(e.1,e.2),by
    rw [SimpleGraph.mem_edgeSet]
    exact ⟨hne,D.witness f,D.witness_nearest f hif,D.witness_nearest f hjf⟩⟩
  have htouch : edge.val∈f.linkTriangle.edges :=
    (f.linkTriangle_edge e.1 e.2).mpr ⟨hne,hif,hjf⟩
  have hunique (g : D.Face) (hg : g∈C.fillingFaces)
      (hge : edge.val∈g.linkTriangle.edges) : g=f := by
    have hpair := (g.linkTriangle_edge e.1 e.2).mp hge
    rcases (g.positive_edge_iff_pair e hne).mpr hpair.2 with hpos | hneg
    · exact positive_actual_edge_unique D.distinct D.prepared.general_position.no_three
        D.prepared.general_position.no_four D.prepared.general_position.no_boundary_three
        g f e hpos hef
    · exact False.elim (hnrev (Finset.mem_biUnion.mpr ⟨g,hg,hneg⟩))
  have hsum : (∑ g∈C.fillingFaces,actualEdgeFaceBoundary g edge)=1 := by
    rw [Finset.sum_eq_single f]
    · simp [actualEdgeFaceBoundary,htouch]
    · intro g hg hgf
      apply ite_eq_right
      intro hge
      exact hgf (hunique g hg hge)
    · intro hnot
      exact (hnot hf).elim
  have hb := congrFun C.fillingFaces_boundary edge
  simp only [Finset.sum_apply] at hb
  rw [hsum] at hb
  obtain ⟨i,hi⟩ := C.edgeChain_support edge (by rw [← hb]; norm_num)
  have hp := congrArg Subtype.val hi
  change s(e.1,e.2)=s(C.cycle.vertex i,C.cycle.vertex (finRotate C.cycle.length i)) at hp
  rcases Sym2.eq_iff.mp hp with hforward | hreverse
  · apply Finset.mem_image.mpr
    refine ⟨i,Finset.mem_univ _,?_⟩
    exact Prod.ext hforward.1.symm hforward.2.symm
  · have hcycle := C.cycle.edge_mem i
    have hno := (Finset.mem_filter.mp hcycle).2
    have heIII := actualDirectedEdges_mono C.fillingFaces_subset_III heall
    apply False.elim
    apply hno
    have heq : e=(C.cycle.vertex (finRotate C.cycle.length i),C.cycle.vertex i) :=
      Prod.ext hreverse.1 hreverse.2
    rw [heq] at heIII
    exact heIII

/-- Exact oriented boundary, not only the mod-two edge chain. -/
theorem filling_boundary_eq_cycle :
    actualDirectedBoundary C.fillingFaces=C.cycle.edges := by
  apply Finset.Subset.antisymm C.filling_boundary_subset_cycle
  intro e he
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  exact C.cycle_edge_mem_filling_boundary i

theorem fillingFaces_nonempty : C.fillingFaces.Nonempty := by
  obtain ⟨f,hf,_⟩ := C.filling_cycle_edge_has_face ⟨0,C.cycle.length_pos⟩
  exact ⟨f,hf⟩

/-- In the one-extra-interior-site branches, every actual filling face
uses only the original cycle labels and the original origin-covering site.
-/
theorem filling_vertices_one_remaining
    (hinterior : D.interiorSites=insert D.originSite C.cycleVertices)
    (f : D.Face) (hf : f∈C.fillingFaces) (x : Fin D.m) (hxf : x∈f.val) :
    x=D.originSite ∨ ∃ i : Fin C.cycle.length,x=C.cycle.vertex i := by
  have hxIII := ((Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.mem_IIIfaces D) f).mp (C.fillingFaces_subset_III hf) x hxf
  have hx : x∈D.interiorSites := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hxIII⟩
  rw [hinterior] at hx
  rcases Finset.mem_insert.mp hx with h | h
  · exact Or.inl h
  · obtain ⟨i,hi⟩ := (C.mem_cycleVertices x).mp h
    exact Or.inr ⟨i,hi.symm⟩

theorem thirteen_eight_filling_vertices (hB : D.B=13) (hk : C.cycle.length=8)
    (f : D.Face) (hf : f∈C.fillingFaces) (x : Fin D.m) (hxf : x∈f.val) :
    x=D.originSite ∨ ∃ i : Fin C.cycle.length,x=C.cycle.vertex i :=
  C.filling_vertices_one_remaining (C.thirteen_eight_complete_count hB hk).2.2
    f hf x hxf

theorem fourteen_seven_filling_vertices (hB : D.B=14) (hk : C.cycle.length=7)
    (f : D.Face) (hf : f∈C.fillingFaces) (x : Fin D.m) (hxf : x∈f.val) :
    x=D.originSite ∨ ∃ i : Fin C.cycle.length,x=C.cycle.vertex i :=
  C.filling_vertices_one_remaining (C.fourteen_seven_complete_count hB hk).2.2
    f hf x hxf

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N22.Lower.Classification
