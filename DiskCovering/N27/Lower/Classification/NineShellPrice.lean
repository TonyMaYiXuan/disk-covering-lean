module

public import DiskCovering.N27.Lower.Classification.SupportAccounting

@[expose] public section

namespace DiskCovering.N27.Classification.SupportAccounting

private theorem nine_used_of_price (K M : ℕ) (hcount : K + M ≤ 9)
    (hpaid : (9 / 5) * Real.pi <
      ((K : ℝ) - M) * (107 / 200) + M * (73 / 100) +
        (4 / 5) * (14 - K) * (233 / 1000)) : 9 ≤ K := by
  by_contra hnot
  have hk : K ≤ 8 := by omega
  have hcountR : (K : ℝ) + M ≤ 9 := by exact_mod_cast hcount
  have hkR : (K : ℝ) ≤ 8 := by exact_mod_cast hk
  have hm : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hpi := Real.pi_gt_d20
  norm_num at hpi
  linarith

/-- The common physical-owner price forces all nine support labels to be
distinct in the fourteen-owner, nine-shell branch. -/
theorem nine_shell_support_injective (owner : Fin 9 → Fin 14)
    (hpaid : (9 / 5) * Real.pi <
      (((used owner).card : ℝ) - (repeated owner).card) * (107 / 200) +
        (repeated owner).card * (73 / 100) +
        (4 / 5) * (14 - (used owner).card) * (233 / 1000)) :
    Function.Injective owner := by
  have hused : 9 ≤ (used owner).card :=
    nine_used_of_price _ _ (used_add_repeated_le owner) hpaid
  have hupper : (used owner).card ≤ 9 := by
    have h := used_add_repeated_le owner
    omega
  have heq : (Finset.univ.image owner).card = (Finset.univ : Finset (Fin 9)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact Nat.le_antisymm hupper hused
  intro i j hij
  exact Finset.card_image_iff.mp heq (Finset.mem_univ i) (Finset.mem_univ j) hij


theorem nine_shell_support_injective_of_card {k b : ℕ} (owner : Fin k → Fin b)
    (hk : k = 9) (hb : b = 14)
    (hpaid : (9 / 5) * Real.pi <
      (((used owner).card : ℝ) - (repeated owner).card) * (107 / 200) +
        (repeated owner).card * (73 / 100) +
        (4 / 5) * ((b : ℝ) - (used owner).card) * (233 / 1000)) :
    Function.Injective owner := by
  subst k
  subst b
  exact nine_shell_support_injective owner hpaid

end DiskCovering.N27.Classification.SupportAccounting
