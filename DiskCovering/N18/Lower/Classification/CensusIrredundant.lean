module

public import DiskCovering.Geometry.CentralPatch.StarBoundaryCover

@[expose] public section

/-! The actual clipped-cell union and its nonseparation consequence reuse the
common compact Voronoi-cell and private-witness theorems. -/
namespace DiskCovering.N18.Lower.Classification.CensusIrredundant
open Geometry.UnitDiskVoronoi (PrivateWitnesses VoronoiCell unitBoundaryCells)

open Geometry.UnitDiskVoronoi
noncomputable section

abbrev cellRegion {n : Nat} (c : Fin n → Point) (s : Finset (Fin n)) : Set Point :=
  Geometry.CentralPatch.StarBoundaryCover.cellUnion c s

theorem mem_cellRegion {n : Nat} (c : Fin n → Point) (s : Finset (Fin n)) (p : Point) :
    p ∈ cellRegion c s ↔ ∃ i ∈ s, VoronoiCell c i p := Iff.rfl

/-- The two cells share this actual frontier point. -/
theorem frontier_shared {n : Nat} [NeZero n] {c : Fin n → Point} {s : Finset (Fin n)}
    (hinner : ∀ i ∈ s, i ∉ unitBoundaryCells c) {p : Point}
    (hp : p ∈ frontier (cellRegion c s)) :
    ∃ i ∈ s, ∃ j ∉ s, VoronoiCell c i p ∧ VoronoiCell c j p := by
  have hpK : p ∈ cellRegion c s := by
    have h := hp.1
    rwa [(Geometry.CentralPatch.StarBoundaryCover.cellUnion_isCompact c s).isClosed.closure_eq] at h
  obtain ⟨i, hi, hip⟩ := hpK
  obtain ⟨_, _, j, hj, _, hjp⟩ :=
    Geometry.CentralPatch.StarBoundaryCover.cellUnion_frontier_has_external_neighbor s hinner hp
  exact ⟨i, hi, j, hj, hip, hjp⟩

/-- A common point of the separator disks contradicts a private point in a
nonempty union of actual inner Voronoi cells. -/
theorem no_common_witness_separator {n : Nat} [NeZero n]
    {c : Fin n → Point} {r : ℝ} (hcover : covers n c r)
    (hprivate : PrivateWitnesses c r) (inside separator : Finset (Fin n))
    (hinside : inside.Nonempty) (_hseparator : separator.Nonempty)
    (hdisjoint : Disjoint inside separator)
    (hinner : ∀ i ∈ inside, i ∉ unitBoundaryCells c)
    (separates : ∀ i ∈ inside, ∀ j ∉ inside, VoronoiAdjacent c i j → j ∈ separator)
    (u : Point) (common : ∀ j ∈ separator, sqDist u (c j) ≤ r ^ 2) : False := by
  obtain ⟨i, hi⟩ := hinside
  have hio : i ∉ separator := Finset.disjoint_left.mp hdisjoint hi
  exact (Geometry.CentralPatch.StarBoundaryCover.private_cellUnion_frontier_not_covered
    hprivate inside separator i hi hio u common)
      (Geometry.CentralPatch.StarBoundaryCover.cellUnion_frontier_cover_of_adjacency_cut
        hcover inside separator hinner separates)

end
end DiskCovering.N18.Lower.Classification.CensusIrredundant
