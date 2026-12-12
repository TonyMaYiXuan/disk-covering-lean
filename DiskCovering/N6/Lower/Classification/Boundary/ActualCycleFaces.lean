module

public import DiskCovering.N6.Lower.Classification.Boundary.BoundaryCount
public import DiskCovering.N6.Lower.Classification.Boundary.BoundaryCycle
public import DiskCovering.N6.Lower.Classification.Boundary.FaceIncidence

@[expose] public section

/-!
Unconditional transport from an arbitrary strict six-disk cover to the same
normalized centers, their six real boundary cells and the actual complete
Voronoi face family.  This is a necessary structural reduction; it does not
yet classify those faces or rule out a strict cover.
-/

namespace DiskCovering.N6.Lower.Classification.Boundary
open Root (radius)
open Geometry.Basic (sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell unitBoundaryCells)

open Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle

noncomputable section

theorem strict_cover_has_six_cycle_and_real_faces
    {original : Fin 6 → Point} {r : ℝ}
    (hc : covers 6 original r) (hr : r < radius) :
    ∃ (σ : ℝ) (moved : Fin 6 → Point) (C : BoundaryCycle moved),
      r < σ ∧ σ < radius ∧ covers 6 moved σ ∧
      NormalizedCover moved radius ∧ unitBoundaryCells moved = Finset.univ ∧
      C.count = 6 ∧
      (∀ i : Fin C.count,
        (∃ q k, sqNorm q < 1 ∧ k ≠ C.owner i ∧ k ≠ C.owner (C.next i) ∧
          VoronoiCell moved (C.owner i) q ∧
          VoronoiCell moved (C.owner (C.next i)) q ∧ VoronoiCell moved k q ∧
          sqDist q (moved (C.owner i)) < radius ^ 2 ∧
          sqDist q (moved (C.owner (C.next i))) < radius ^ 2 ∧
          sqDist q (moved k) < radius ^ 2) ∧
        (∃! f : VoronoiFace moved,
          C.owner i ∈ f.val ∧ C.owner (C.next i) ∈ f.val)) ∧
      (∀ (f : VoronoiFace moved) (i j : Fin C.count),
        i ≠ j → C.owner i ∈ f.val → C.owner j ∈ f.val →
        C.next i ≠ j → C.next j ≠ i →
        ∃ g : VoronoiFace moved,
          g ≠ f ∧ C.owner i ∈ g.val ∧ C.owner j ∈ g.val) := by
  obtain ⟨σ, moved, hrσ, hσR, hcover, hnorm, hall⟩ :=
    strict_cover_has_six_boundary_cells hc hr
  obtain ⟨C⟩ := normalized_boundary_cycle_exists hnorm
  have hcount : C.count = 6 := by
    rw [C.count_eq_boundary_card, hall]
    simp
  have htwo : 2 ≤ C.count := by omega
  refine ⟨σ, moved, C, hrσ, hσR, hcover, hnorm, hall, hcount, ?_, ?_⟩
  · intro i
    exact ⟨cycle_edge_has_strict_face hnorm hcover hσR C htwo i,
      cycle_edge_has_unique_actual_face hnorm C htwo i⟩
  · intro f i j hij hi hj hnotij hnotji
    exact interior_pair_has_second_actual_face hnorm C htwo f i j hij
      hi hj hnotij hnotji

end
end DiskCovering.N6.Lower.Classification.Boundary
