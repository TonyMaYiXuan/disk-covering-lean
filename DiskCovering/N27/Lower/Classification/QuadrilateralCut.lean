module

public import DiskCovering.N27.Lower.Classification.FourCycleFrames
public import DiskCovering.N27.Lower.Classification.TriangleFrontier
public import DiskCovering.Geometry.Circle.QuadrilateralRegion

@[expose] public section

/-!
# Exact semantic bridge for the four-cycle dual-cut test

A finite family of ORIGINAL faces, with every free edge on a specified
four-cycle, is entirely in that quadrilateral. Its non-cycle vertices
therefore number at most one. The proof uses the whole frontier and the
common diagonal kernel, not a supplied Jordan or dual-flooding assertion.
Disconnected face families are allowed. All count and cut premises are
finite combinatorial facts suitable for a pure certificate checker.
-/
namespace DiskCovering.N27.Classification.ActualCompetitor
open UnitDiskVoronoi ActualFaceGeometry QuadrilateralRegion
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

/-- An uncancelled oriented edge has exactly one incident face in this
same family. The converse is unnecessary for the cut soundness theorem. -/
theorem boundary_pair_card_one (S : Finset C.Face)
    {e : Fin C.siteCount × Fin C.siteCount}
    (he : e∈actualDirectedBoundary S) :
    (S.filter (fun f => e.1∈f.val ∧ e.2∈f.val)).card=1 := by
  classical
  obtain ⟨f,hf,hfe⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
  have hne := (f.positive_edge_side C.prepared.general_position.no_three e hfe).1
  have hpair := (f.positive_edge_iff_pair e hne).mp (Or.inl hfe)
  have hsingle : S.filter (fun f => e.1∈f.val ∧ e.2∈f.val)={f} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨Finset.mem_filter.mpr ⟨hf,hpair⟩,?_⟩
    intro g hg
    rcases (Face.positive_edge_iff_pair g e hne).mpr (Finset.mem_filter.mp hg).2 with hgpos | hgneg
    · exact positive_actual_edge_unique C.prepared.general_position.injective
        C.prepared.general_position.no_three C.prepared.general_position.no_four
        C.prepared.general_position.no_boundary_three g f e hgpos hfe
    · exact False.elim ((Finset.mem_filter.mp he).2
        (Finset.mem_biUnion.mpr ⟨g,(Finset.mem_filter.mp hg).1,hgneg⟩))
  rw [hsingle,Finset.card_singleton]

/-- Every free edge of S is one of the four actual boundary pairs. -/
def QuadCut (S : Finset C.Face) (i j k l : Fin C.siteCount) : Prop :=
  ∀a b : Fin C.siteCount, a≠b →
    (S.filter (fun f => a∈f.val ∧ b∈f.val)).card=1 → s(a,b)∈edges i j k l

/-- The computed cut has its TRUE bounded geometric side. A certificate
need not assert a winding number, convexity, or connected interior. -/
theorem quad_cut_enclosure (S : Finset C.Face) {i j k l : Fin C.siteCount}
    (habc : 0<orient (C.centers i) (C.centers j) (C.centers k))
    (hacd : 0<orient (C.centers i) (C.centers k) (C.centers l))
    (hcut : C.QuadCut S i j k l) :
    triangleUnion S⊆EmptyQuadrilateral.region
      (C.centers i) (C.centers j) (C.centers k) (C.centers l) := by
  apply CompactStarEnclosure.subset_of_frontier_subset
    (triangleUnion_isCompact C.prepared.normalizedCover C.prepared.normalized S)
    (blend (1/2) (C.centers i) (C.centers k))
    (Or.inl (midpoint_both (C.centers i) (C.centers j) (C.centers k) (C.centers l)).1)
    (kernel habc hacd)
  intro p hp
  obtain ⟨e,he,t,ht,ht1,rfl⟩ := triangleUnion_frontier_subset_trace
    C.prepared.normalizedCover C.prepared.normalized S hp
  have hne := (actualDirectedBoundary_simple C.prepared.general_position.no_three S).1 e he
  have hedge := hcut e.1 e.2 hne (C.boundary_pair_card_one S he)
  have hmapped : s(C.centers e.1,C.centers e.2) ∈
      edges (C.centers i) (C.centers j) (C.centers k) (C.centers l) := by
    simp only [edges,Finset.mem_insert,Finset.mem_singleton] at hedge ⊢
    rcases hedge with h | h | h | h
    · exact Or.inl (congrArg (Sym2.map C.centers) h)
    · exact Or.inr (Or.inl (congrArg (Sym2.map C.centers) h))
    · exact Or.inr (Or.inr (Or.inl (congrArg (Sym2.map C.centers) h)))
    · exact Or.inr (Or.inr (Or.inr (congrArg (Sym2.map C.centers) h)))
  exact edge_mem_region hmapped ht ht1

def cutVertices (S : Finset C.Face) (i j k l : Fin C.siteCount) : Finset (Fin C.siteCount) :=
  S.biUnion (fun f => f.val) \ {i,j,k,l}

/-- A vertex of a certified bounded cut is a genuine geometric interior
site, not merely a label called `interior` by the generator. -/
theorem cutVertices_subset_interior (S : Finset C.Face) {i j k l : Fin C.siteCount}
    (hij : VoronoiAdjacent C.centers i j) (hjk : VoronoiAdjacent C.centers j k)
    (hkl : VoronoiAdjacent C.centers k l) (hli : VoronoiAdjacent C.centers l i)
    (hik : i≠k)
    (habc : 0<orient (C.centers i) (C.centers j) (C.centers k))
    (hacd : 0<orient (C.centers i) (C.centers k) (C.centers l))
    (hcut : C.QuadCut S i j k l) :
    C.cutVertices S i j k l⊆C.quadrilateralInterior i j k l := by
  classical
  intro z hz
  obtain ⟨hzS,hznot⟩ := Finset.mem_sdiff.mp hz
  obtain ⟨f,hf,hzf⟩ := Finset.mem_biUnion.mp hzS
  have hneq : z≠i ∧ z≠j ∧ z≠k ∧ z≠l := by simpa using hznot
  have htri : C.centers z∈triangleUnion S := by
    have hh := Face.positive_labels f
    have he := Face.eq_three_members f hh.1 hh.2.2.1 hh.2.1
      hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2
    rw [he] at hzf
    simp only [Finset.mem_insert,Finset.mem_singleton] at hzf
    have harea := Face.positive_orientation C.prepared.general_position.no_three f
    refine ⟨f,hf,?_⟩
    change InTriangle (C.centers (f.labels 0)) (C.centers (Face.positiveSecond f))
      (C.centers (Face.positiveThird f)) (C.centers z)
    rcases hzf with h | h | h <;> rw [h]
    · exact triangle_of_halfplanes harea (by simp [orient,cross,vsub])
        (by rw [← orient_cyclic]; exact harea.le) (by simp [orient,cross,vsub,mul_comm])
    · exact triangle_of_halfplanes harea (by simp [orient,cross,vsub,mul_comm])
        (by simp [orient,cross,vsub])
        (by rw [orient_cyclic]; exact harea.le)
    · exact triangle_of_halfplanes harea harea.le (by simp [orient,cross,vsub,mul_comm])
        (by simp [orient,cross,vsub])
  have hn := C.prepared.general_position.no_three
  exact C.mem_quadrilateralInterior.mpr
    (strict_of_region habc hacd (C.quad_cut_enclosure S habc hacd hcut htri)
      (hn i j z hij.1 hneq.2.1.symm hneq.1.symm)
      (hn j k z hjk.1 hneq.2.2.1.symm hneq.2.1.symm)
      (hn k l z hkl.1 hneq.2.2.2.symm hneq.2.2.1.symm)
      (hn l i z hli.1 hneq.1.symm hneq.2.2.2.symm)
      (hn i k z hik hneq.2.2.1.symm hneq.1.symm))

/-- The checker may use ANY finite face subfamily whose free edges are
among the four cycle edges; if it has two noncycle vertices, it is impossible. -/
theorem quad_cut_vertices_card_le_one (S : Finset C.Face) {i j k l : Fin C.siteCount}
    (hij : VoronoiAdjacent C.centers i j) (hjk : VoronoiAdjacent C.centers j k)
    (hkl : VoronoiAdjacent C.centers k l) (hli : VoronoiAdjacent C.centers l i)
    (hik : i≠k)
    (habc : 0<orient (C.centers i) (C.centers j) (C.centers k))
    (hacd : 0<orient (C.centers i) (C.centers k) (C.centers l))
    (hcut : C.QuadCut S i j k l) : (C.cutVertices S i j k l).card≤1 :=
  (Finset.card_le_card (C.cutVertices_subset_interior S hij hjk hkl hli hik
    habc hacd hcut)).trans
    (C.quadrilateral_interior_card_le_one hij hjk hkl hli habc hacd)

/-- Orientation-free version consumed by a finite four-cycle cut checker.
The set of cut vertices is unchanged by any cyclic shift or reversal. -/
theorem four_cycle_cut_card_le_one (S : Finset C.Face) {i j k l : Fin C.siteCount}
    (hij : VoronoiAdjacent C.centers i j) (hjk : VoronoiAdjacent C.centers j k)
    (hkl : VoronoiAdjacent C.centers k l) (hli : VoronoiAdjacent C.centers l i)
    (hik : i≠k) (hjl : j≠l) (hcut : C.QuadCut S i j k l) :
    (C.cutVertices S i j k l).card≤1 := by
  classical
  have hset1 : ({i,l,k,j} : Finset (Fin C.siteCount))={i,j,k,l} := by
    ext x; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
  have hset2 : ({j,k,l,i} : Finset (Fin C.siteCount))={i,j,k,l} := by
    ext x; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
  have hset3 : ({j,i,l,k} : Finset (Fin C.siteCount))={i,j,k,l} := by
    ext x; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
  rcases C.four_cycle_has_positive_frame hij hjk hkl hli hik hjl with h | h | h | h
  · exact C.quad_cut_vertices_card_le_one S hij hjk hkl hli hik h.1 h.2 hcut
  · have hcut' : C.QuadCut S i l k j := by
      simpa only [QuadCut,edges_reverse] using hcut
    have hh := C.quad_cut_vertices_card_le_one S
      (voronoiDualGraph_symmetric C.centers hli)
      (voronoiDualGraph_symmetric C.centers hkl)
      (voronoiDualGraph_symmetric C.centers hjk)
      (voronoiDualGraph_symmetric C.centers hij) hik h.1 h.2 hcut'
    simpa only [cutVertices,hset1] using hh
  · have hcut' : C.QuadCut S j k l i := by
      simpa only [QuadCut,edges_rotate] using hcut
    have hh := C.quad_cut_vertices_card_le_one S hjk hkl hli hij hjl h.1 h.2 hcut'
    simpa only [cutVertices,hset2] using hh
  · have he : edges j i l k=edges i j k l := by
      rw [edges_reverse j k l i,edges_rotate]
    have hcut' : C.QuadCut S j i l k := by
      simpa only [QuadCut,he] using hcut
    have hh := C.quad_cut_vertices_card_le_one S
      (voronoiDualGraph_symmetric C.centers hij)
      (voronoiDualGraph_symmetric C.centers hli)
      (voronoiDualGraph_symmetric C.centers hkl)
      (voronoiDualGraph_symmetric C.centers hjk) hjl h.1 h.2 hcut'
    simpa only [cutVertices,hset3] using hh

/-- A positive finite rejection certificate: two noncycle labels in the
same certified cut contradict global minimality of the actual cover. -/
theorem four_cycle_cut_excluded (S : Finset C.Face) {i j k l : Fin C.siteCount}
    (hij : VoronoiAdjacent C.centers i j) (hjk : VoronoiAdjacent C.centers j k)
    (hkl : VoronoiAdjacent C.centers k l) (hli : VoronoiAdjacent C.centers l i)
    (hik : i≠k) (hjl : j≠l) (hcut : C.QuadCut S i j k l)
    (hvertices : 2≤(C.cutVertices S i j k l).card) : False := by
  have h := C.four_cycle_cut_card_le_one S hij hjk hkl hli hik hjl hcut
  omega


end
end DiskCovering.N27.Classification.ActualCompetitor
