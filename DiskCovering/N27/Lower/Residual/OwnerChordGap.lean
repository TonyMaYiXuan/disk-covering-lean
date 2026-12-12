module

public import DiskCovering.N27.Lower.Residual.MixedOwnerEdges

@[expose] public section

/-! Original-owner-index consequences of a genuine short OO chord.  This
is the public adapter for diagrams with a separately certified owner
dihedral frame; no diagram-specific center map is rebuilt here. -/
namespace DiskCovering.N27.Lower.Residual.OwnerArcFilling
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi Classification.ActualFaceGeometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 0
variable {R : ℝ} (C : ActualCompetitor R)

def InteriorUnused (start : Fin C.ownerCycle.count) (length : ℕ) : Prop :=
  ∀ j : ℕ,0<j → j<length → ∀ v : Fin C.siteCount,v∉C.owners →
    ¬VoronoiAdjacent C.centers (C.ownerCycle.owner (DiskCovering.N27.Lower.Residual.OwnerArcData.point start j)) v

theorem owner_chord_gap (hB : C.ownerCycle.count≤17)
    (ha : C.outsideBlock.card=0) (hcount : 6≤(supporters C).card)
    (a b : Fin C.ownerCycle.count)
    (hadj : VoronoiAdjacent C.centers (C.ownerCycle.owner a) (C.ownerCycle.owner b)) :
    ∃ length : Fin 5,0<length.val ∧
      ((DiskCovering.N27.Lower.Residual.OwnerArcData.point a length.val=b ∧ InteriorUnused C a length.val) ∨
       (DiskCovering.N27.Lower.Residual.OwnerArcData.point b length.val=a ∧ InteriorUnused C b length.val)) := by
  have hab : a≠b := fun h => hadj.1 (congrArg C.ownerCycle.owner h)
  have hspan : Classification.ShortPaths.cyclicSpan a b≤4 := by
    have hadj' : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.centers).Adj
        (C.ownerCycle.owner a) (C.ownerCycle.owner b) := hadj
    have h := C.owner_one_edge_span
      (SimpleGraph.Walk.cons hadj' SimpleGraph.Walk.nil) (by simp)
    have hc := C.ownerCycle_count
    omega
  have hB18 : C.ownerCycle.count≤18 := by omega
  have hlarge := C.ownerCycle_count_ge_fourteen
  obtain ⟨length,hpos,hdir⟩ := DiskCovering.N27.Lower.Residual.OwnerArcData.short_arc hB18 hlarge a b hab hspan
  have hl : length.val≤4 := by have := length.isLt; omega
  have hlt : length.val<C.ownerCycle.count := by omega
  have hp : length.val+1<(supporters C).card := by omega
  have unused (start finish : Fin C.ownerCycle.count)
      (he : DiskCovering.N27.Lower.Residual.OwnerArcData.point start length.val=finish)
      (hadj : VoronoiAdjacent C.centers (C.ownerCycle.owner start) (C.ownerCycle.owner finish)) :
      InteriorUnused C start length.val := by
    intro j hj0 hjl v hv
    have htwo : 2≤length.val := by omega
    have hsite : site C start length.val=C.ownerCycle.owner finish := congrArg C.ownerCycle.owner he
    have chord : VoronoiAdjacent C.centers (site C start 0) (site C start length.val) := by
      rw [hsite]
      exact hadj
    exact interior_no_nonowner C hB18 ha start hl htwo hlt hj0 hjl chord hp hv
  refine ⟨length,hpos,?_⟩
  rcases hdir with he|he
  · exact Or.inl ⟨he,unused a b he hadj⟩
  · exact Or.inr ⟨he,unused b a he (voronoiDualGraph_symmetric C.centers hadj)⟩

theorem InteriorUnused.not_support {start : Fin C.ownerCycle.count} {length : ℕ}
    (h : InteriorUnused C start length) (j : ℕ) (hj0 : 0<j) (hjl : j<length)
    (q : Fin C.actualBoundary.size) :
    C.actualBoundary.support q≠C.ownerCycle.owner (DiskCovering.N27.Lower.Residual.OwnerArcData.point start j) := by
  intro he
  let v := C.actualBoundary.vertex q
  have hv : v∉C.owners := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp
    (C.block_subset_nonowners (Finset.mem_inter.mp (C.actualBoundary.vertex_mem q)).1)
  let f := C.actualBoundary.outsideFace q
  have hoF : C.actualBoundary.support q∈f.val := by rw [C.actualBoundary.outside_vertices]; simp
  have hvF : v∈f.val := by rw [C.actualBoundary.outside_vertices]; simp [v]
  have hne : C.actualBoundary.support q≠v := fun h => hv (h ▸ C.actualBoundary.support_outer q)
  have hadj := C.face_adjacency f hoF hvF hne
  rw [he] at hadj
  exact h j hj0 hjl v hv hadj

theorem owner_chord_support_gap (hB : C.ownerCycle.count≤17)
    (ha : C.outsideBlock.card=0) (hcount : 6≤(supporters C).card)
    (a b : Fin C.ownerCycle.count)
    (hadj : VoronoiAdjacent C.centers (C.ownerCycle.owner a) (C.ownerCycle.owner b)) :
    ∃ length : Fin 5,0<length.val ∧
      ((DiskCovering.N27.Lower.Residual.OwnerArcData.point a length.val=b ∧ ∀ j : ℕ,0<j → j<length.val →
          ∀ q,C.actualBoundary.support q≠C.ownerCycle.owner (DiskCovering.N27.Lower.Residual.OwnerArcData.point a j)) ∨
       (DiskCovering.N27.Lower.Residual.OwnerArcData.point b length.val=a ∧ ∀ j : ℕ,0<j → j<length.val →
          ∀ q,C.actualBoundary.support q≠C.ownerCycle.owner (DiskCovering.N27.Lower.Residual.OwnerArcData.point b j))) := by
  obtain ⟨length,hpos,hdir⟩ := owner_chord_gap C hB ha hcount a b hadj
  refine ⟨length,hpos,?_⟩
  rcases hdir with ⟨he,hu⟩|⟨he,hu⟩
  · exact Or.inl ⟨he,fun j hj0 hjl q => InteriorUnused.not_support C hu j hj0 hjl q⟩
  · exact Or.inr ⟨he,fun j hj0 hjl q => InteriorUnused.not_support C hu j hj0 hjl q⟩

/-- A literal two-step owner chord completes a genuine three-clique;
the ear is the original actual face, with its original witness. -/
theorem two_step_owner_face (start : Fin C.ownerCycle.count)
    (chord : VoronoiAdjacent C.centers (C.ownerCycle.owner start)
      (C.ownerCycle.owner (DiskCovering.N27.Lower.Residual.OwnerArcData.point start 2))) :
    ∃ f : C.Face,f.val={C.ownerCycle.owner start,
      C.ownerCycle.owner (DiskCovering.N27.Lower.Residual.OwnerArcData.point start 1),
      C.ownerCycle.owner (DiskCovering.N27.Lower.Residual.OwnerArcData.point start 2)} := by
  exact C.clique_has_actual_face (step_adjacent C start 0) (step_adjacent C start 1)
    (voronoiDualGraph_symmetric C.centers chord)


end
end DiskCovering.N27.Lower.Residual.OwnerArcFilling
