module

public import DiskCovering.N20.Lower.Candidate.Actual
public import DiskCovering.N20.Configuration

@[expose] public section

/-! Candidate isolation instantiated at the actual root.  The caller supplies
only a genuine competing realization and its actual LOCAL angular box.
-/

namespace DiskCovering.N20.Lower.Candidate
open Geometry.Basic (sqNorm)
open Root (radius_pos radius_sq)

open Exact.Interval Geometry.UnitDiskVoronoi

theorem actualRoot_inTinyBox : ActualCandidate.InTinyBox Root.actualRoot := by
  intro i
  simpa only [ActualCandidate.rootBox, Contains, Rat.cast_sub, Rat.cast_add] using
    Root.actualRoot_bounds i

theorem realization_eq (z : Root.Vertex → Point)
    (hrod : ∀ e, sqDist (z (Root.edges e).1) (z (Root.edges e).2) ≤ radius^2)
    (hunit : ∀ a, sqNorm (z (Root.anchor a)) = 1)
    (hfixed : z 0 = (1, 0))
    (hball : DiskCovering.N20.Lower.Candidate.AnchorIsolation.anchorSquare CoordinateRows.anchor
      (DiskCovering.N20.Lower.Candidate.AnchorIsolation.displacement z (Root.nodePos Root.actualRoot)) ≤ (11/100 : ℝ)^2) :
    z = Root.nodePos Root.actualRoot := by
  apply ActualCandidate.realization_eq Root.actualRoot actualRoot_inTinyBox
    Root.actualRoot_equations z
  · intro e
    simpa only [radius_sq] using hrod e
  · exact hunit
  · exact hfixed
  · exact hball

theorem local_realization_eq (k : Fin 102) (u : Fin 12 → ℝ)
    (hu : ∀ a, Contains (LocalBoxes.angle k a) (u a))
    (z : Root.Vertex → Point)
    (hanchor : ∀ a, z (Root.anchor a) = boundaryPoint (u a))
    (hfixed : z 0 = (1, 0))
    (hrod : ∀ e, sqDist (z (Root.edges e).1) (z (Root.edges e).2) ≤ radius^2) :
    z = Root.nodePos Root.actualRoot := by
  apply ActualCandidate.local_realization_eq Root.actualRoot actualRoot_inTinyBox
    Root.actualRoot_equations k u hu z hanchor hfixed
  intro e
  simpa only [radius_sq] using hrod e

/-- Complete LOCAL semantic leaf: strict shorter rods at any one of the 102
actual boxes are impossible.  In particular, no premise bounds the positions
of free centres or active face witnesses. -/
theorem no_strict_local_realization (k : Fin 102) (u : Fin 12 → ℝ)
    (hu : ∀ a, Contains (LocalBoxes.angle k a) (u a))
    (z : Root.Vertex → Point)
    (hanchor : ∀ a, z (Root.anchor a) = boundaryPoint (u a))
    (hfixed : z 0 = (1, 0)) (s : ℝ) (hs0 : 0 ≤ s) (hs : s < radius)
    (hrod : ∀ e, sqDist (z (Root.edges e).1) (z (Root.edges e).2) ≤ s^2) : False := by
  have hsq : s^2 < Root.radiusSq Root.actualRoot := by
    rw [← radius_sq]
    have hmul := mul_pos (sub_pos.mpr hs) (add_pos_of_pos_of_nonneg radius_pos hs0)
    nlinarith only [hmul]
  exact ActualCandidate.no_strict_local_realization Root.actualRoot actualRoot_inTinyBox
    Root.actualRoot_equations k u hu z hanchor hfixed (s^2) hsq hrod

end DiskCovering.N20.Lower.Candidate
