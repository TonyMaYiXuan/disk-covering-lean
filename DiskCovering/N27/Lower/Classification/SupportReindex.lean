module

public import DiskCovering.N27.Lower.Classification.SupportAccounting

@[expose] public section

/-! Reindexing a support assignment changes neither its physical fibers
nor the numbers of used and repeated owners. Both index maps are global
equivalences, independent of the individual face or rod. -/
namespace DiskCovering.N27.Classification.SupportAccounting

open scoped BigOperators

def reindex {k b k' b' : ℕ} (owner : Fin k → Fin b)
    (shell : Fin k' ≃ Fin k) (outer : Fin b ≃ Fin b') : Fin k' → Fin b' :=
  fun j => outer (owner (shell j))

theorem reindex_injective_iff {k b k' b' : ℕ} (owner : Fin k → Fin b)
    (shell : Fin k' ≃ Fin k) (outer : Fin b ≃ Fin b') :
    Function.Injective (reindex owner shell outer) ↔ Function.Injective owner := by
  constructor
  · intro h i j hij
    apply shell.symm.injective
    apply h
    simp only [reindex,Equiv.apply_symm_apply,hij]
  · intro h i j hij
    exact shell.injective (h (outer.injective hij))

theorem reindex_multiplicity {k b k' b' : ℕ} (owner : Fin k → Fin b)
    (shell : Fin k' ≃ Fin k) (outer : Fin b ≃ Fin b') (o : Fin b) :
    multiplicity (reindex owner shell outer) (outer o) = multiplicity owner o := by
  classical
  have heq : (fun j : Fin k' => if reindex owner shell outer j = outer o then (1 : ℕ) else 0) =
      (fun j : Fin k' => if owner (shell j) = o then 1 else 0) := by
    funext j
    simp only [reindex, outer.injective.eq_iff]
  calc
    _ = ∑ j : Fin k', if reindex owner shell outer j = outer o then (1 : ℕ) else 0 := by
      simp [multiplicity]
    _ = ∑ j : Fin k', if owner (shell j) = o then (1 : ℕ) else 0 := by rw [heq]
    _ = ∑ j : Fin k, if owner j = o then (1 : ℕ) else 0 :=
      Equiv.sum_comp shell (fun j => if owner j = o then (1 : ℕ) else 0)
    _ = multiplicity owner o := by simp [multiplicity]

theorem reindex_used {k b k' b' : ℕ} (owner : Fin k → Fin b)
    (shell : Fin k' ≃ Fin k) (outer : Fin b ≃ Fin b') :
    used (reindex owner shell outer) = (used owner).image outer := by
  classical
  ext o
  constructor
  · intro ho
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp ho
    exact Finset.mem_image.mpr ⟨owner (shell j),
      Finset.mem_image.mpr ⟨shell j, Finset.mem_univ _, rfl⟩, hj⟩
  · intro ho
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ho
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hp
    refine Finset.mem_image.mpr ⟨shell.symm j, Finset.mem_univ _, ?_⟩
    simp only [reindex, Equiv.apply_symm_apply, hj]

theorem reindex_used_card {k b k' b' : ℕ} (owner : Fin k → Fin b)
    (shell : Fin k' ≃ Fin k) (outer : Fin b ≃ Fin b') :
    (used (reindex owner shell outer)).card = (used owner).card := by
  rw [reindex_used, Finset.card_image_of_injective _ outer.injective]

theorem reindex_repeated {k b k' b' : ℕ} (owner : Fin k → Fin b)
    (shell : Fin k' ≃ Fin k) (outer : Fin b ≃ Fin b') :
    repeated (reindex owner shell outer) = (repeated owner).image outer := by
  classical
  ext o
  constructor
  · intro ho
    have h := Finset.mem_filter.mp ho
    rw [reindex_used] at h
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h.1
    refine Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, ?_⟩, rfl⟩
    simpa only [reindex_multiplicity] using h.2
  · intro ho
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ho
    have h := Finset.mem_filter.mp hp
    apply Finset.mem_filter.mpr
    constructor
    · rw [reindex_used]
      exact Finset.mem_image.mpr ⟨p, h.1, rfl⟩
    · simpa only [reindex_multiplicity] using h.2

theorem reindex_repeated_card {k b k' b' : ℕ} (owner : Fin k → Fin b)
    (shell : Fin k' ≃ Fin k) (outer : Fin b ≃ Fin b') :
    (repeated (reindex owner shell outer)).card = (repeated owner).card := by
  rw [reindex_repeated, Finset.card_image_of_injective _ outer.injective]

end DiskCovering.N27.Classification.SupportAccounting
