module

public import DiskCovering.N10.Lower.Classification.Ear.EarDeletion

@[expose] public section

/-!
Exact nine-label incidence facts used when extracting
the central vertices of the deleted-ear cycle. Only 9-by-9 label pairs are
checked; no family of face subsets is enumerated. The general-family
conclusions below retain membership in the complete selected ear family.
-/

namespace DiskCovering.N10.Lower.Classification.Ear.EarGapIncidence

open DiskCovering.N10.Lower.Classification.OuterFaceClassification DiskCovering.N10.Lower.Classification.Ear.EarDeletion

/-- A boundary pair is contained only in the two ears with those middle
labels. The chosen complete ear family may contain neither of them. -/
theorem boundary_pair_ear_middles : ∀ l e : Fin 9,
    l ∈ earTriangle e → next l ∈ earTriangle e → e = l ∨ e = next l := by
  decide +kernel

/-- The distance-two diagonal belongs to exactly the intervening ear. -/
theorem diagonal_pair_ear_middle : ∀ l e : Fin 9,
    l ∈ earTriangle e → next (next l) ∈ earTriangle e → e = next l := by
  decide +kernel

theorem diagonal_endpoints_nonadjacent : ∀ l : Fin 9,
    next (next l) ≠ l ∧ next (next l) ≠ next l ∧
      next (next (next l)) ≠ l := by
  decide +kernel

theorem diagonal_endpoints_mem : ∀ l : Fin 9,
    l ∈ earTriangle (next l) ∧ next (next l) ∈ earTriangle (next l) := by
  decide +kernel

theorem ordinary_pair_no_selected_ear {ears : Finset (Fin 9)} {l e : Fin 9}
    (hl : l ∉ ears) (hn : next l ∉ ears) (he : e ∈ ears) :
    ¬ (l ∈ earTriangle e ∧ next l ∈ earTriangle e) := by
  rintro ⟨hi, hj⟩
  rcases boundary_pair_ear_middles l e hi hj with hel | hen
  · exact hl (hel ▸ he)
  · exact hn (hen ▸ he)

theorem ordinary_pair_no_face {faces : Finset (Finset (Fin 9))}
    (G : FamilyGeometry faces) {l : Fin 9}
    (hl : l ∉ earMiddles faces) (hn : next l ∉ earMiddles faces)
    {face : Finset (Fin 9)} (hf : face ∈ faces) :
    ¬ (l ∈ face ∧ next l ∈ face) := by
  rw [faces_eq_image_earMiddles G] at hf
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hf
  exact ordinary_pair_no_selected_ear hl hn he

theorem diagonal_pair_unique_face {faces : Finset (Finset (Fin 9))}
    (G : FamilyGeometry faces) {l : Fin 9}
    {face : Finset (Fin 9)} (hf : face ∈ faces)
    (hl : l ∈ face) (hnn : next (next l) ∈ face) :
    face = earTriangle (next l) := by
  rw [faces_eq_image_earMiddles G] at hf
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hf
  rw [diagonal_pair_ear_middle l e hl hnn]

theorem diagonal_pair_face_exists {faces : Finset (Finset (Fin 9))}
    (G : FamilyGeometry faces) {l : Fin 9} (he : next l ∈ earMiddles faces) :
    earTriangle (next l) ∈ faces := by
  rw [faces_eq_image_earMiddles G]
  exact Finset.mem_image.mpr ⟨next l, he, rfl⟩

end DiskCovering.N10.Lower.Classification.Ear.EarGapIncidence
