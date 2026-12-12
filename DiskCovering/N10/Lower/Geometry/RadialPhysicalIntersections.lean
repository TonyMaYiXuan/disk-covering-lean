module

public import DiskCovering.Geometry.Radial.RadialCycleNeighbors
public import DiskCovering.Geometry.Circle.CirclePairInnerPoint

@[expose] public section

/-!
physical intersections of actual boundary neighbors.

The radius is the fixed target R. The real cover has radius sigma<R, so
each actual boundary switch lies strictly inside its two neighboring
radius-R disks. The common radial wall produces an explicit interior
intersection. Physical no-triple capacity then excludes every other
boundary disk, and the true smaller-radius cover assigns the intersection
to the actual complementary labels. No physical general-position premise,
changed circle radius, or limiting uncovered wedge is used.
-/

namespace DiskCovering.N10.Lower.Geometry.UnitDiskVoronoi.RadialPhysicalIntersections
open DiskCovering.Geometry.Basic (sqNorm)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.Geometry.Circle.CirclePairInnerPoint
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialArcCapacity
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialCycleNeighbors

noncomputable section

def _root_.DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.innerIntersection {n : ℕ} {centers : Fin n → Point}
    (C : BoundaryCycle centers) (R : ℝ) (i : Fin C.count) : Point :=
  innerPoint (centers (C.owner i)) (centers (C.owner (C.next i))) (C.switch i) R

theorem _root_.DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.innerIntersection_properties
    {n : ℕ} {centers : Fin n → Point} {σ R : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R)
    (hc : covers n centers σ) (hσR : σ < R) (i : Fin C.count) :
    sqNorm (C.innerIntersection R i) < 1 ∧
      sqDist (C.innerIntersection R i) (centers (C.owner i)) = R^2 ∧
      sqDist (C.innerIntersection R i) (centers (C.owner (C.next i))) = R^2 :=
  innerPoint_properties (h.radial_wall _) (h.radial_wall _)
    (C.switch_unit i) (C.switch_equidistant i) (C.switch_distance_lt hc hσR i)

theorem _root_.DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.innerIntersection_other_boundary_distance
    {n : ℕ} {centers : Fin n → Point} {σ R : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R < 1/2)
    (hc : covers n centers σ) (hσR : σ < R)
    (hbudget : ((C.count : ℝ)-3)*Real.arcsin R + Real.arcsin (2*R) < Real.pi)
    (i : Fin C.count) {j : Fin n} (hj : j ∈ unitBoundaryCells centers)
    (hji : j ≠ C.owner i) (hjn : j ≠ C.owner (C.next i)) :
    R^2 < sqDist (C.innerIntersection R i) (centers j) := by
  have hcount := C.seven_le_count h hR
  have hpair := C.neighbor_labels_ne (by omega) i
  have hp := C.innerIntersection_properties h hc hσR i
  by_contra hnot
  exact boundary_triple_impossible C h hR hbudget
    (C.owner i) (C.owner (C.next i)) j (C.owner_boundary i)
    (C.owner_boundary (C.next i)) hj hpair (Ne.symm hjn) (Ne.symm hji)
    (C.innerIntersection R i) ⟨hp.2.1.le,hp.2.2.le,le_of_not_gt hnot⟩

theorem _root_.DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.innerIntersection_covered_by_complement
    {n : ℕ} {centers : Fin n → Point} {σ R : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R < 1/2)
    (hc : covers n centers σ) (hσR : σ < R)
    (hbudget : ((C.count : ℝ)-3)*Real.arcsin R + Real.arcsin (2*R) < Real.pi)
    (i : Fin C.count) :
    ∃ j : Fin n, j ∉ unitBoundaryCells centers ∧
      sqDist (C.innerIntersection R i) (centers j) ≤ σ^2 := by
  have hcount := C.seven_le_count h hR
  have hp := C.innerIntersection_properties h hc hσR i
  apply strict_cover_assigns_complement hc hσR (unitBoundaryCells centers)
    (C.neighbor_labels_ne (by omega) i) hp.1 hp.2.1 hp.2.2
  intro j hj hji hjn
  exact C.innerIntersection_other_boundary_distance h hR hc hσR hbudget i hj hji hjn

/-- The two remaining labels are enumerated from the complete actual
boundary-owner set, not from a supplied two-disk assignment. -/
theorem exists_two_complement_labels
    {n : ℕ} {centers : Fin n → Point} (C : BoundaryCycle centers)
    (hcodim : n = C.count+2) :
    ∃ left right : Fin n, left ≠ right ∧
      ∀ j, j ∉ unitBoundaryCells centers ↔ j=left ∨ j=right := by
  classical
  let remaining := (Finset.univ : Finset (Fin n)) \ unitBoundaryCells centers
  have hcard : remaining.card = 2 := by
    dsimp [remaining]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, ← C.count_eq_boundary_card]
    omega
  obtain ⟨left,right,hne,hset⟩ := Finset.card_eq_two.mp hcard
  refine ⟨left,right,hne,?_⟩
  intro j
  have hmem : j ∈ remaining ↔ j ∉ unitBoundaryCells centers := by simp [remaining]
  rw [← hmem, hset]
  simp

theorem _root_.DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.innerIntersections_covered_by_two
    {n : ℕ} {centers : Fin n → Point} {σ R : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R < 1/2)
    (hc : covers n centers σ) (hσR : σ < R) (hcodim : n = C.count+2)
    (hbudget : ((C.count : ℝ)-3)*Real.arcsin R + Real.arcsin (2*R) < Real.pi) :
    ∃ left right : Fin n, left ≠ right ∧
      (∀ j, j ∉ unitBoundaryCells centers ↔ j=left ∨ j=right) ∧
      ∀ i : Fin C.count,
        sqDist (C.innerIntersection R i) (centers left) ≤ σ^2 ∨
        sqDist (C.innerIntersection R i) (centers right) ≤ σ^2 := by
  obtain ⟨left,right,hne,hlabels⟩ := exists_two_complement_labels C hcodim
  refine ⟨left,right,hne,hlabels,?_⟩
  intro i
  obtain ⟨j,hj,hcover⟩ := C.innerIntersection_covered_by_complement h hR hc hσR hbudget i
  rcases (hlabels j).1 hj with hleft | hright
  · exact Or.inl (by simpa [hleft] using hcover)
  · exact Or.inr (by simpa [hright] using hcover)

end
end DiskCovering.N10.Lower.Geometry.UnitDiskVoronoi.RadialPhysicalIntersections
