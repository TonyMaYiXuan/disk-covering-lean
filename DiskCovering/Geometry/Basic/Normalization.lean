module

public import DiskCovering.Geometry.Basic.Projection
public import DiskCovering.Geometry.Basic.Irredundant

@[expose] public section

namespace DiskCovering.Geometry.Basic
open DiskCovering.Geometry.UnitDiskVoronoi (PrivateWitnesses VoronoiCell irredundant_cell_contains_cap private_centers_injective)
open DiskCovering.Geometry.Circle (CircularCap)

/-- Every finite cover can be projected and reduced to a nonempty cover with
distinct centers in the unit disk and actual private points. -/
theorem normalize_cover {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (hc : covers n c r) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ ∃ d : Fin m → Point,
      covers m d r ∧ PrivateWitnesses d r ∧
      (∀ i, inUnitDisk (d i)) ∧ Function.Injective d := by
  let p : Fin n → Point := fun i => radialProjection (c i)
  have hp : covers n p r := covers_radialProjection hc
  obtain ⟨s, hs, hcard, hcover, hprivate⟩ := exists_irredundant_subcover hp
  refine ⟨s.card, Finset.card_pos.mpr hs, hcard, restrictCenters p s,
    covers_restrict hcover, private_restrict hprivate, ?_,
    private_centers_injective (private_restrict hprivate)⟩
  intro i
  exact radialProjection_inUnitDisk _

/-- The geometric no-return conclusion now follows from an arbitrary finite
cover; irredundancy and center normalization are no longer extra premises. -/
theorem normalize_cover_with_caps {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (hc : covers n c r) (hsmall : r^2 < 1) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ ∃ d : Fin m → Point,
      covers m d r ∧ PrivateWitnesses d r ∧ (∀ i, inUnitDisk (d i)) ∧
      ∀ i a b, sqNorm a = 1 → sqNorm b = 1 →
        VoronoiCell d i a → VoronoiCell d i b →
        ∀ x, CircularCap a b x → VoronoiCell d i x := by
  obtain ⟨m, hm, hmn, d, hd, hp, hu, _⟩ := normalize_cover hc
  let : NeZero m := ⟨ne_of_gt hm⟩
  exact ⟨m, hm, hmn, d, hd, hp, hu,
    fun i a b ha hb hai hbi => irredundant_cell_contains_cap hd hp hu hsmall i a b ha hb hai hbi⟩

end DiskCovering.Geometry.Basic
