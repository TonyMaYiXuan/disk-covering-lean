module

public import DiskCovering.N27.Lower.Classification.ActualOuterProduct
public import DiskCovering.N27.Lower.Classification.ActualOuterFaceCount
public import DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCentralFaceCount

@[expose] public section

/-! Actual outer product and COMPLETE original face family for all four
parents. This file removes the central-card premise using the independently
bound original central catalogues. It is valid on ANY original shell
boundary D and ANY common actual support lift L, so a downstream canonical
word and central record can use exactly the same physical frame.

The remaining original-frontier row/index transport is not asserted here.
Every source module and finite gate in this chain awaits local Lean. -/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.ActualParentOuter

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
open Classification.SupportRunOrder Classification.ActualOuterData
open scoped Classical
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

abbrev InFour : Prop :=
  DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.InParent C DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.first ∨ DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.InParent C DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.second ∨
    DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.InParent C DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.third ∨ DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.InParent C DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.fourth

theorem owners_ge_fifteen (h : InFour C) : 15 ≤ C.owners.card := by
  rcases h with h | h | h | h
  · have hh : C.owners.card=16 := h.1
    omega
  · have hh : C.owners.card=16 := h.1
    omega
  · have hh : C.owners.card=17 := h.1
    omega
  · have hh : C.owners.card=17 := h.1
    omega

theorem outside_zero (h : InFour C) : C.outsideBlock.card=0 := by
  rcases h with h | h | h | h <;> exact h.2.2.2

theorem deep_subset (h : InFour C) : deepSites C.centers ⊆ C.block :=
  C.all_deep_in_block_of_fifteen_le (owners_ge_fifteen C h)

variable (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block)

theorem parent_pattern (h : InFour C) : Classification.SupportPatternBounds.Parent C.owners.card D.size := by
  have hs := D.size_eq_shell_card
  rcases h with h | h | h | h
  · exact Or.inl ⟨h.1,hs.trans h.2.1⟩
  · exact Or.inr (Or.inl ⟨h.1,hs.trans h.2.1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h.1,hs.trans h.2.1⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h.1,hs.trans h.2.1⟩))

variable (L : ActualSupportLift C D)

/-- No outer-face completeness, planar embedding or central-count premise
remains in this theorem. It starts from the four original count tuples. -/
theorem all_faces (h : InFour C) : allFaces C D L = Finset.univ :=
  Classification.ActualOuterFaceCount.all_faces_eq_univ C D L (parent_pattern C D h)
    (outside_zero C h) (deep_subset C h) (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCentralFaceCount.parent C D h)

theorem complete_outer_product (h : InFour C) :
    (outerFaces C D L).image Subtype.val ∈ Classification.ActualOuterProduct.rawOuter C D L :=
  Classification.ActualOuterProduct.actual_mem_rawOuter C D L (parent_pattern C D h)
    (outside_zero C h) (deep_subset C h)

theorem nonowner_neighborhood (h : InFour C) {v : Fin C.siteCount} (hv : v ∉ C.owners) :
    neighbors C D L v = DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors C.centers v :=
  Classification.ActualOuterData.neighbors_eq_actual C D L (parent_pattern C D h)
    (outside_zero C h) (deep_subset C h) hv

theorem degree_ge_four (h : InFour C) {v : Fin C.siteCount} (hv : v ∉ C.owners) :
    4 ≤ (neighbors C D L v).card :=
  Classification.ActualOuterData.degree_ge_four C D L (parent_pattern C D h)
    (outside_zero C h) (deep_subset C h) hv

theorem no_adjacent_four_four (h : InFour C) {v w : Fin C.siteCount}
    (hv : v ∉ C.owners) (hw : w ∉ C.owners) (hadj : Adj C D L v w)
    (hdv : (neighbors C D L v).card=4) (hdw : (neighbors C D L w).card=4) : False :=
  Classification.ActualOuterData.no_adjacent_four_four C D L (parent_pattern C D h)
    (outside_zero C h) (deep_subset C h) hv hw hadj hdv hdw

theorem every_three_clique_is_listed (h : InFour C) {a b c : Fin C.siteCount}
    (hab : Adj C D L a b) (hbc : Adj C D L b c) (hca : Adj C D L c a) :
    ∃ f ∈ allFaces C D L, f.val={a,b,c} :=
  Classification.ActualOuterFaceCount.original_three_clique_retained C D L (parent_pattern C D h)
    (outside_zero C h) (deep_subset C h) (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCentralFaceCount.parent C D h) hab hbc hca

theorem original_face_same_witness (h : InFour C) (f : C.Face) :
    f ∈ allFaces C D L ∧
      ∀ v ∈ f.val, sqDist (C.faceWitness f) (C.centers v) ≤ C.coveringRadius^2 := by
  exact ⟨by rw [all_faces C D L h]; exact Finset.mem_univ _,fun _ hv => C.faceWitness_rods f hv⟩

/-- This is exactly the independent short-owner-chord filter used by
B16 k=10 and B17. It applies to every actual OO edge in the chosen network. -/
theorem owner_edge_span {i j : Fin C.ownerCycle.count}
    (hadj : Adj C D L (C.ownerCycle.owner i) (C.ownerCycle.owner j)) :
    Classification.ShortPaths.cyclicSpan i j ≤ C.owners.card-13 := by
  let p : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.centers).Walk
      (C.ownerCycle.owner i) (C.ownerCycle.owner j) :=
    .cons (Classification.ActualOuterData.adj_real C D L hadj) .nil
  exact C.owner_one_edge_span p (by change 1 ≤ 1; omega)

/-- Simultaneous actual entrance before any independent finite source or
canonical word is selected. The same D and L feed all local sectors. -/
theorem actual_outer_entry (h : InFour C) :
    ∃ D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block, ∃ L : ActualSupportLift C D,
      (outerFaces C D L).image Subtype.val ∈ Classification.ActualOuterProduct.rawOuter C D L ∧
      allFaces C D L = Finset.univ ∧
      ∀ v ∉ C.owners, neighbors C D L v = DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors C.centers v := by
  let D := C.boundary_of_fifteen_le (owners_ge_fifteen C h)
  obtain ⟨L⟩ := actual_support_lift C D (deep_subset C h)
  exact ⟨D,L,complete_outer_product C D L h,all_faces C D L h,
    fun _ hv => nonowner_neighborhood C D L h hv⟩










end
end DiskCovering.N27.Lower.Residual.PhaseClosure.ActualParentOuter
