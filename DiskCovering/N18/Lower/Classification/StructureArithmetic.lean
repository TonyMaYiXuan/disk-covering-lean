module

public import DiskCovering.N18.Lower.Classification.OriginLines

@[expose] public section

/-! The finite resource accounting after the continuous support-circle
theorem. In particular, m=18 is derived before the eighteen-label census;
the code does not pad a cover with repeated or fictitious centers. -/

namespace DiskCovering.N18.Lower.Classification
open Root (arcCapA)

open scoped BigOperators

theorem selected_owner_resource {B k : ℕ}
    (arc : Fin B → ℝ) (selected : Finset (Fin B))
    (hsum : ∑ i, arc i = 1)
    (hcap : ∀ i, arc i ≤ (arcCapA : ℝ))
    (hcount : selected.card = k) :
    1 - ((B : ℝ) - (k : ℝ)) * (arcCapA : ℝ) ≤ ∑ i ∈ selected, arc i := by
  classical
  have hkB : k ≤ B := by
    have h := Finset.card_le_card (Finset.subset_univ selected)
    simpa [hcount] using h
  have hcompl : (Finset.univ \ selected).card = B - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hcount]
  have hrest : (∑ i ∈ Finset.univ \ selected, arc i) ≤
      ((B : ℝ) - (k : ℝ)) * (arcCapA : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ Finset.univ \ selected, (arcCapA : ℝ) :=
        Finset.sum_le_sum (fun i _ => hcap i)
      _ = ((Finset.univ \ selected).card : ℝ) * (arcCapA : ℝ) := by simp
      _ = _ := by rw [hcompl, Nat.cast_sub hkB]
  have hsplit := Finset.sum_add_sum_compl selected arc
  rw [hsum] at hsplit
  rw [Finset.compl_eq_univ_sdiff] at hsplit
  linarith

/-- The previous resource theorem applies to a k-edge circle only after the
actual guard map is known injective. Its image is a set of physical owners. -/
theorem injective_guard_resource {B k : ℕ}
    (arc : Fin B → ℝ) (guard : Fin k → Fin B)
    (hinj : Function.Injective guard)
    (hsum : ∑ i, arc i = 1)
    (hcap : ∀ i, arc i ≤ (arcCapA : ℝ)) :
    1 - ((B : ℝ) - (k : ℝ)) * (arcCapA : ℝ) ≤ ∑ i, arc (guard i) := by
  classical
  let selected : Finset (Fin B) := Finset.univ.image guard
  have hcard : selected.card = k := by
    simpa [selected] using Finset.card_image_of_injective Finset.univ hinj
  have hres := selected_owner_resource arc selected hsum hcap hcard
  have heq : (∑ j ∈ selected, arc j) = ∑ i, arc (guard i) := by
    dsimp [selected]
    exact Finset.sum_image (fun i _ j _ hij => hinj hij)
  rwa [heq] at hres

/-- The exact arithmetic of the single-deep-point step. The two strict
inequalities are supplied by the origin-containing III face, after excluding
the circle itself with the actual F/J support-line theorems. -/
theorem five_branch_arithmetic {m B I k : ℕ}
    (hm : m ≤ 18) (hcount : B + I = m) (hkI : k ≤ I)
    (hpre : (B = 11 ∧ 6 ≤ k) ∨ (B = 12 ∧ 5 ≤ k) ∨ (B = 13 ∧ 5 ≤ k))
    (hsix : B = 11 → k = 6 → k < I)
    (hfive : B = 12 → k = 5 → k < I) :
    m = 18 ∧
    ((B = 11 ∧ I = 7 ∧ k = 7) ∨
     (B = 11 ∧ I = 7 ∧ k = 6) ∨
     (B = 12 ∧ I = 6 ∧ k = 6) ∨
     (B = 12 ∧ I = 6 ∧ k = 5) ∨
     (B = 13 ∧ I = 5 ∧ k = 5)) := by
  rcases hpre with ⟨hB, hk⟩ | ⟨hB, hk⟩ | ⟨hB, hk⟩
  · have hs := hsix hB
    by_cases hkeq : k = 6
    · have hlt := hs hkeq
      omega
    · omega
  · have hs := hfive hB
    by_cases hkeq : k = 5
    · have hlt := hs hkeq
      omega
    · omega
  · omega

end DiskCovering.N18.Lower.Classification
