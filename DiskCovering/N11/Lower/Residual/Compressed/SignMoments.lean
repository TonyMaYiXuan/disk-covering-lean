module

public import DiskCovering.N11.Lower.Residual.Compressed.Schema
public import DiskCovering.Energy.Simplex.QuarticSimplex

@[expose] public section

/-! Only four two-position masks and sixteen four-position masks are needed.
These tiny exact rational identities use ordinary kernel evaluation. There
is no general binomial/permutation normalization theorem to formalize. -/
namespace DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
open scoped BigOperators

def maskCount {d : ℕ} (mask : Fin d → Bool) : ℕ :=
  (Finset.univ.filter (fun i => mask i = true)).card

def signValue {d : ℕ} (mask : Fin d → Bool) (i : Fin d) : ℚ :=
  if mask i then -1 else 1

def subsetSignSum {d : ℕ} (mask : Fin d → Bool) (k : ℕ) : ℚ :=
  ∑ s ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
    ∏ i ∈ s, signValue mask i

private theorem signMoment_two : ∀ (mask : Fin 2 → Bool) (k : Fin 3),
    subsetSignSum mask k.val/(Nat.choose 2 k.val : ℚ) =
      signMoment 2 (maskCount mask) k.val := by
  decide +kernel

private theorem signMoment_four : ∀ (mask : Fin 4 → Bool) (k : Fin 5),
    subsetSignSum mask k.val/(Nat.choose 4 k.val : ℚ) =
      signMoment 4 (maskCount mask) k.val := by
  decide +kernel

private theorem signMoment_exact {d : ℕ} (hd : d = 2 ∨ d = 4)
    (mask : Fin d → Bool) (k : Fin (d+1)) :
    subsetSignSum mask k.val/(Nat.choose d k.val : ℚ) =
      signMoment d (maskCount mask) k.val := by
  rcases hd with rfl | rfl
  · exact signMoment_two mask k
  · exact signMoment_four mask k

noncomputable section

private theorem scaled_subset_sum {d : ℕ} (R : ℝ)
    (mask : Fin d → Bool) (k : Fin (d+1)) :
    (∑ s ∈ (Finset.univ : Finset (Fin d)).powersetCard k.val,
      ∏ i ∈ s, R*(signValue mask i : ℝ)) =
      R^k.val*(subsetSignSum mask k.val : ℝ) := by
  unfold subsetSignSum
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_eq_sum_ones]
  have hcard := (Finset.mem_powersetCard.mp hs).2
  simpa only [Finset.card_eq_sum_ones] using congrArg
    (fun n => R^n * ∏ i ∈ s, (signValue mask i : ℝ)) hcard

/-- Fixed-degree sign counting identifies the executable rational moment
with the labelled-subset polarization used by QuarticSimplex. -/
theorem polar_signMoment {I : Type*} [Fintype I] {d : ℕ}
    (hd : d = 2 ∨ d = 4)
    (mask : Fin d → Bool) (z : I → ℝ) (t : Fin d → I)
    (R : ℝ) (coefficient : Fin (d+1) → ℝ)
    (hz : ∀ i, z (t i) = R*(if mask i then (-1 : ℝ) else 1)) :
    DiskCovering.Energy.Simplex.QuarticSimplex.polar z coefficient t =
      ∑ k : Fin (d+1), coefficient k*R^k.val*
        (signMoment d (maskCount mask) k.val : ℝ) := by
  unfold DiskCovering.Energy.Simplex.QuarticSimplex.polar DiskCovering.Energy.Simplex.QuarticSimplex.monomial
  simp_rw [hz, mul_ite]
  apply Finset.sum_congr rfl
  intro k hk
  have hid := scaled_subset_sum R mask k
  simp only [signValue, apply_ite, Rat.cast_neg, Rat.cast_one] at hid
  rw [hid]
  have hmoment := congrArg ((↑) : ℚ → ℝ) (signMoment_exact hd mask k)
  simp only [Rat.cast_div, Rat.cast_natCast] at hmoment
  rw [← hmoment]
  ring

/-- The negative count in the finite table is literally the mask cardinal. -/
theorem negativeCount_eq_maskCount {B d : ℕ} (a b : Fin B)
    (t : Fin d → Fin B) :
    (negativeCount a b t).val = maskCount
      (fun i => decide (a.val ≤ (t i).val ∧ (t i).val < b.val)) := by
  simp only [negativeCount, maskCount, decide_eq_true_eq]

end
end DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
