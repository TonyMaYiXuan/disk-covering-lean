module

public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnyEdgeScreen
public import DiskCovering.Geometry.Basic.QuadrilateralFiveDisks
public import DiskCovering.Geometry.UnitDiskVoronoi.QuadrilateralWinding
public import DiskCovering.N27.Lower.Classification.ReplacementBudget

@[expose] public section

/-! Extend the accepted four-cycle replacement to retained owner labels.
Only the strict edge-witness provider changes; the same original coverage,
SCREEN calculation, two diagonal triangles, and five-disks estimate remain.
This is needed by the ORIGINAL frontier's arbitrary nonowner degree filter. -/
namespace DiskCovering.N27.Classification.ActualCompetitor

open UnitDiskVoronoi VoronoiInteriorLink VoronoiEdgeScreen QuadrilateralWinding
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

/-- The retained cycle need only be positively triangulated along one diagonal.
The two diagonal triangles may form a nonconvex quadrilateral. -/
theorem fourCycle_deleted_card_le_one_any
    (deleted : Finset (Fin C.siteCount)) (boundary : Fin 4 → Fin C.siteCount)
    (hkeep : ∀ i, boundary i ∉ deleted)
    (hedge : ∀ i, (siteGraph C.centers).Adj (boundary i) (boundary (finRotate 4 i)))
    (hABC : 0 < orient (C.centers (boundary 0)) (C.centers (boundary 1))
      (C.centers (boundary 2)))
    (hACD : 0 < orient (C.centers (boundary 0)) (C.centers (boundary 2))
      (C.centers (boundary 3)))
    (hinside : ∀ i ∈ deleted,
      InTriangle (C.centers (boundary 0)) (C.centers (boundary 1))
          (C.centers (boundary 2)) (C.centers i) ∨
        InTriangle (C.centers (boundary 0)) (C.centers (boundary 2))
          (C.centers (boundary 3)) (C.centers i)) :
    deleted.card ≤ 1 := by
  classical
  let a := C.centers ∘ boundary
  let region : Set Point := {p | InTriangle (a 0) (a 1) (a 2) p ∨ InTriangle (a 0) (a 2) (a 3) p}
  have hdiag : boundary 0 ≠ boundary 2 := by
    intro he
    rw [he, orient_first] at hABC
    exact (lt_irrefl _ hABC)
  let r := C.coveringRadius
  have hnormal := C.prepared.normalizedCover
  choose w hleft hright hstrict using fun j =>
    exists_strict_pair_witness hnormal (hedge j)
  have hleft' (j : Fin 4) : sqDist (w j) (a j) ≤ r ^ 2 :=
    cell_distance_le C.covers_actual (hleft j)
  have hright' (j : Fin 4) : sqDist (w j) (a (finRotate 4 j)) ≤ r ^ 2 :=
    cell_distance_le C.covers_actual (hright j)
  have hside (j : Fin 4) : sqDist (a j) (a (finRotate 4 j)) ≤ 4 * r ^ 2 := by
    have hs (p q : Point) : sqDist p q = sqDist q p := by
      rw [sqDist_eq, sqDist_eq, dot_comm p q, add_comm (sqNorm p)]
    exact TwoDiskFiveCycle.same_disk_sqDist_le
      (by rw [hs]; exact hleft' j) (by rw [hs]; exact hright' j)
  apply C.deleted_card_le_one_of_region deleted region (QuadrilateralFiveDisks.mid (a 0) (a 2))
  · intro i hi p hp houtside
    by_contra! hmiss
    have hne (j : Fin 4) : i ≠ boundary j := fun he => hkeep j (he ▸ hi)
    have hnoncollinear {j k : Fin 4} (hjk : boundary j ≠ boundary k) :
        orient (a j) (a k) (C.centers i) ≠ 0 :=
      hnormal.no_three_collinear _ _ _ hjk (hne k).symm (hne j).symm
    have hturn := cycleTurn_eq_of_uncovered (finRotate 4)
      (fun j => le_antisymm ((hleft j).2 _) ((hright j).2 _)) hleft'
      (fun j => hstrict j i (hne j) (hne (finRotate 4 j))) (fun j => hp.2 (boundary j))
      (fun j => hmiss (boundary j) (hkeep j))
    rw [cycleTurn_four, cycleTurn_four] at hturn
    have hzero := turn_zero_outside hABC hACD houtside
    have hpos := turn_pos_inside hABC hACD (hinside i hi)
      (hnoncollinear (hedge 0).1) (hnoncollinear (hedge 1).1) (hnoncollinear hdiag)
      (hnoncollinear (hedge 2).1) (hnoncollinear (hedge 3).1)
    linarith only [hturn, hzero, hpos]
  · intro p hp _
    rcases QuadrilateralFiveDisks.five_disks_cover_diagonal_triangles
      (hside 0) (hside 1) (hside 2) (hside 3) hp with h | h | h | h | h
    · exact Or.inl ⟨boundary 0, hkeep 0, h⟩
    · exact Or.inl ⟨boundary 1, hkeep 1, h⟩
    · exact Or.inl ⟨boundary 2, hkeep 2, h⟩
    · exact Or.inl ⟨boundary 3, hkeep 3, h⟩
    · exact Or.inr h

end
end DiskCovering.N27.Classification.ActualCompetitor
