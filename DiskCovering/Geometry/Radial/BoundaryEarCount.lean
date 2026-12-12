module

public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

@[expose] public section

/-!

The finite counting step for boundary ears. If an ear centered at label i
uses boundary edges i and next(i), uniqueness of a boundary edge's incident
face makes the ear set disjoint from its successor image. Each ear therefore
uses two distinct boundary edges. The theorem is independent of a geometric
embedding. Applying the count to an actual Voronoi dual requires proving
disjointness from its geometry.
-/

namespace DiskCovering.Geometry.Radial.BoundaryEarCount

/-- The exact finite pigeonhole argument. `next` is the actual successor
map on the boundary labels and need only be injective. -/
theorem twice_card_le_of_no_adjacent {m : ℕ}
    (ears : Finset (Fin m)) (next : Fin m → Fin m)
    (hinj : Function.Injective next)
    (hseparate : ∀ i ∈ ears, next i ∉ ears) : 2 * ears.card ≤ m := by
  classical
  have hdisjoint : Disjoint ears (ears.image next) := by
    apply Finset.disjoint_left.mpr
    intro j hj himage
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp himage
    exact hseparate i hi hj
  have hbound : (ears ∪ ears.image next).card ≤ m := by
    simpa using Finset.card_le_card (Finset.subset_univ (ears ∪ ears.image next))
  rw [Finset.card_union_of_disjoint hdisjoint,
    Finset.card_image_of_injective ears hinj] at hbound
  omega

theorem card_le_half_of_no_adjacent {m : ℕ}
    (ears : Finset (Fin m)) (next : Fin m → Fin m)
    (hinj : Function.Injective next)
    (hseparate : ∀ i ∈ ears, next i ∉ ears) : ears.card ≤ m / 2 := by
  have h := twice_card_le_of_no_adjacent ears next hinj hseparate
  omega

/-- The nine-boundary-label count used by the ten-disk one-inner branch.
It allows ears to share a retained endpoint; only edge sharing is excluded. -/
theorem nine_boundary_ears_le_four
    (ears : Finset (Fin 9)) (next : Fin 9 → Fin 9)
    (hinj : Function.Injective next)
    (hseparate : ∀ i ∈ ears, next i ∉ ears) : ears.card ≤ 4 := by
  have h := twice_card_le_of_no_adjacent ears next hinj hseparate
  omega

end DiskCovering.Geometry.Radial.BoundaryEarCount
