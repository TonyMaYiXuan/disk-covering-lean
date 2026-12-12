module

public import DiskCovering.N19.Lower.Energy.Scalar.B14Analytic
public import DiskCovering.N19.Lower.Energy.Scalar.StrictBudget

@[expose] public section

/-!
The finite B14 arithmetic, for the actual five edge responsibilities.
Exactly two distinct incident edges receive the origin-endpoint support
line; the remaining three receive the ordinary F line.  The exact margin
is 451/150000.  No equal-arc or candidate-symmetry assumption occurs.
-/

namespace DiskCovering.N19.Lower.Energy.Scalar.B14Finite

open Classification.Model
open scoped BigOperators
noncomputable section

theorem five_edge_budget {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a cap : ι → ℝ) (j₀ j₁ : ι) (hne : j₀ ≠ j₁)
    (hfive : Fintype.card ι = 5)
    (hresource : 1 - 9 * Aplus < ∑ j, a j)
    (hF : ∀ j, cap j ≤ 2291 / 10000 - (2 / 3) * a j)
    (hJ₀ : cap j₀ ≤ 1099 / 5000 - (2 / 3) * a j₀)
    (hJ₁ : cap j₁ ≤ 1099 / 5000 - (2 / 3) * a j₁) :
    (∑ j, cap j) < 149549 / 150000 := by
  have hterm (j : ι) : cap j ≤
      2291 / 10000 - (2 / 3) * a j -
        (if j = j₀ then 93 / 10000 else 0) -
        (if j = j₁ then 93 / 10000 else 0) := by
    by_cases h₀ : j = j₀
    · subst j
      simp only [ite_eq_right hne, ite_true, sub_zero]
      linarith
    · by_cases h₁ : j = j₁
      · subst j
        simp only [ite_eq_right (Ne.symm hne), ite_true, sub_zero]
        linarith
      · simp only [ite_eq_right h₀, ite_eq_right h₁, sub_zero]
        exact hF j
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hterm j)
  have hformula : (∑ j : ι,
      (2291 / 10000 - (2 / 3) * a j -
        (if j = j₀ then 93 / 10000 else 0) -
        (if j = j₁ then 93 / 10000 else 0))) =
      5 * (2291 / 10000 : ℝ) - (2 / 3) * (∑ j, a j) - 2 * (93 / 10000) := by
    simp [Finset.sum_sub_distrib, ← Finset.mul_sum, hfive]
    ring
  rw [hformula] at hsum
  norm_num [Aplus] at hresource
  linarith

theorem exclude_five_edges {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a cap : ι → ℝ) (j₀ j₁ : ι) (hne : j₀ ≠ j₁)
    (hfive : Fintype.card ι = 5)
    (hresource : 1 - 9 * Aplus < ∑ j, a j)
    (hcover : 1 ≤ ∑ j, cap j)
    (hF : ∀ j, cap j ≤ 2291 / 10000 - (2 / 3) * a j)
    (hJ₀ : cap j₀ ≤ 1099 / 5000 - (2 / 3) * a j₀)
    (hJ₁ : cap j₁ ≤ 1099 / 5000 - (2 / 3) * a j₁) : False := by
  have h := five_edge_budget a cap j₀ j₁ hne hfive hresource hF hJ₀ hJ₁
  linarith

/-- With K=k no responsibility is charged twice.  This equality retains
the actual supportOwner map and its source indices. -/
theorem owner_injective {ρ : ℝ} (raw : RawCircle ρ)
    (hK : raw.supportCount = raw.k) : Function.Injective raw.supportOwner := by
  classical
  have hcard : (Finset.univ.image raw.supportOwner).card =
      (Finset.univ : Finset (Fin raw.k)).card := by
    simpa only [Classification.Model.RawCircle.supportCount, Finset.card_univ, Fintype.card_fin] using hK
  have hinj := Finset.card_image_iff.mp hcard
  intro i j hij
  exact hinj (Finset.mem_univ i) (Finset.mem_univ j) hij

theorem selected_resource {ρ : ℝ} (raw : RawCircle ρ)
    (hB : raw.B = 14) (hk : raw.k = 5) (hK : raw.supportCount = 5) :
    1 - 9 * Aplus < ∑ j : Fin raw.k, raw.arc (raw.supportOwner j) := by
  classical
  let s := Finset.univ.image raw.supportOwner
  have hc : s.card = 5 := hK
  have hsmall : s.card < raw.B := by omega
  have h := DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.selected_arc_strict raw s hsmall
  have hinj := owner_injective raw (hK.trans hk.symm)
  have he : (∑ i ∈ s, raw.arc i) =
      ∑ j : Fin raw.k, raw.arc (raw.supportOwner j) := by
    exact Finset.sum_image (fun i _ j _ hij => hinj hij)
  rw [he, hc, hB] at h
  have hA := DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.A_lt_Aplus
  norm_num at h
  linarith

end
end DiskCovering.N19.Lower.Energy.Scalar.B14Finite
