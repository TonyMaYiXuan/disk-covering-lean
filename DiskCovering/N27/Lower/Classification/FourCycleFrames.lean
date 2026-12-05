module

public import DiskCovering.N27.Lower.Classification.ShortCycles
public import DiskCovering.N27.Lower.Geometry.QuadrilateralOrientation

@[expose] public section

/-! Orientation and internal-diagonal selection for every actual simple
four-cycle. All alternatives are cyclic shifts or reversal of the same
four physical labels; none is a fresh geometry or an assumed convex frame. -/
namespace DiskCovering.N27.Classification.ActualCompetitor
open UnitDiskVoronoi QuadrilateralOrientation
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

theorem four_cycle_has_positive_frame {i j k l : Fin C.siteCount}
    (hij : VoronoiAdjacent C.centers i j)
    (hjk : VoronoiAdjacent C.centers j k)
    (hkl : VoronoiAdjacent C.centers k l)
    (hli : VoronoiAdjacent C.centers l i)
    (hik : i≠k) (hjl : j≠l) :
    PositiveFrame (C.centers i) (C.centers j) (C.centers k) (C.centers l) := by
  have hnc := C.prepared.normalizedCover.no_three_collinear
  apply positiveFrame_of_noncrossing
    (hnc i j k hij.1 hjk.1 hik)
    (hnc j k l hjk.1 hkl.1 hjl)
    (hnc k l i hkl.1 hli.1 hik.symm)
    (hnc l i j hli.1 hij.1 hjl.symm)
  · rintro ⟨s,t,hs,hs1,ht,ht1,he⟩
    exact voronoiDualGraph_crossing_free C.centers
      C.prepared.normalizedCover.no_four_cocircular
      hij.1 hik hli.1.symm hjk.1 hjl hkl.1 hij hkl hs hs1 ht ht1 he
  · rintro ⟨s,t,hs,hs1,ht,ht1,he⟩
    exact voronoiDualGraph_crossing_free C.centers
      C.prepared.normalizedCover.no_four_cocircular
      hjk.1 hjl hij.1.symm hkl.1 hik.symm hli.1 hjk hli hs hs1 ht ht1 he

/-- The continuous four-cycle replacement theorem with no supplied internal
diagonal: one of these four label-preserving frames exists, has two positive
triangles, and its bounded interior has at most ONE original site. -/
theorem four_cycle_replacement {i j k l : Fin C.siteCount}
    (hij : VoronoiAdjacent C.centers i j)
    (hjk : VoronoiAdjacent C.centers j k)
    (hkl : VoronoiAdjacent C.centers k l)
    (hli : VoronoiAdjacent C.centers l i)
    (hik : i≠k) (hjl : j≠l) :
    (0<orient (C.centers i) (C.centers j) (C.centers k) ∧
      0<orient (C.centers i) (C.centers k) (C.centers l) ∧
      (C.quadrilateralInterior i j k l).card≤1) ∨
    (0<orient (C.centers i) (C.centers l) (C.centers k) ∧
      0<orient (C.centers i) (C.centers k) (C.centers j) ∧
      (C.quadrilateralInterior i l k j).card≤1) ∨
    (0<orient (C.centers j) (C.centers k) (C.centers l) ∧
      0<orient (C.centers j) (C.centers l) (C.centers i) ∧
      (C.quadrilateralInterior j k l i).card≤1) ∨
    (0<orient (C.centers j) (C.centers i) (C.centers l) ∧
      0<orient (C.centers j) (C.centers l) (C.centers k) ∧
      (C.quadrilateralInterior j i l k).card≤1) := by
  rcases C.four_cycle_has_positive_frame hij hjk hkl hli hik hjl with
    h | h | h | h
  · exact Or.inl ⟨h.1,h.2,
      C.quadrilateral_interior_card_le_one hij hjk hkl hli h.1 h.2⟩
  · exact Or.inr (Or.inl ⟨h.1,h.2,
      C.quadrilateral_interior_card_le_one
        (voronoiDualGraph_symmetric C.centers hli)
        (voronoiDualGraph_symmetric C.centers hkl)
        (voronoiDualGraph_symmetric C.centers hjk)
        (voronoiDualGraph_symmetric C.centers hij) h.1 h.2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h.1,h.2,
      C.quadrilateral_interior_card_le_one hjk hkl hli hij h.1 h.2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h.1,h.2,
      C.quadrilateral_interior_card_le_one
        (voronoiDualGraph_symmetric C.centers hij)
        (voronoiDualGraph_symmetric C.centers hli)
        (voronoiDualGraph_symmetric C.centers hkl)
        (voronoiDualGraph_symmetric C.centers hjk) h.1 h.2⟩))


end
end DiskCovering.N27.Classification.ActualCompetitor
