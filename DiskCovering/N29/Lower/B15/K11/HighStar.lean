module

public import DiskCovering.N29.Lower.B15.StarPrice
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven

open scoped BigOperators

/-- Charge each outer face at its actual inside face. An inside face in the
complete star can unpair at most one outer face. Its one-face surcharge is
absorbed directly into the strict saving for that star face. -/
theorem deep_faces_le_eight {V S : Type*} [DecidableEq V] [Fintype S]
    (original : Finset (Finset V)) (inside : S → Finset V) (x : V)
    (inner : Finset V → ℝ) (outer : S → ℝ) (angle : Finset V → ℝ)
    (faces : original.card = 15) (shell : Fintype.card S = 11)
    (actual : ∀ i, inside i ∈ original)
    (demand : 49143/2000 ≤ (∑ f ∈ original, inner f) + ∑ i, outer i)
    (angle_sum : (∑ f ∈ original.filter (x ∈ ·), angle f) = 2*Real.pi)
    (star : ∀ f ∈ original, x ∈ f →
      angle f ∈ Set.Icc (0:ℝ) Real.pi ∧ inner f ≤ Real.sin (angle f)*(1+Real.cos (angle f)))
    (at_most_one : ∀ f ∈ original, x ∈ f → (Finset.univ.filter (fun i => inside i = f)).card ≤ 1)
    (ordinary : ∀ i, x ∈ inside i → outer i ≤ 6032/10000)
    (cluster : ∀ f ∈ original, x ∉ f →
      inner f + (∑ i ∈ Finset.univ.filter (fun i => inside i = f), outer i) ≤
        13/10 + ((Finset.univ.filter (fun i => inside i = f)).card:ℝ)*(2743/5000)) :
    (original.filter (x ∈ ·)).card ≤ 8 := by
  classical
  let slots (f : Finset V) := Finset.univ.filter (fun i => inside i = f)
  let indicator (f : Finset V) : ℝ := if x ∈ f then 1 else 0
  let turn (f : Finset V) : ℝ := if x ∈ f then angle f else 0
  have invoice (f : Finset V) (hf : f ∈ original) :
      inner f + (∑ i ∈ slots f, outer i) ≤
        13/10 + ((slots f).card:ℝ)*(2743/5000) + (47/50)*turn f - (3827/5000)*indicator f := by
    by_cases hit : x ∈ f
    · have ⟨domain, bound⟩ := star f hf hit
      have main := bound.trans (DiskCovering.N29.Lower.B15.Classification.FifteenStarPrice.eleven_high_angles domain)
      have outer_bound : (∑ i ∈ slots f, outer i) ≤ ((slots f).card:ℝ)*(6032/10000) := by
        calc
          _ ≤ ∑ _i ∈ slots f, (6032/10000 : ℝ) := Finset.sum_le_sum (fun i hi =>
            ordinary i (show x ∈ inside i from (Finset.mem_filter.mp hi).2.symm ▸ hit))
          _ = _ := by simp [nsmul_eq_mul]
      have one : ((slots f).card:ℝ) ≤ 1 := by exact_mod_cast at_most_one f hf hit
      simp only [turn, indicator, ite_eq_left hit]
      linarith only [main, outer_bound, one]
    · simpa only [turn, indicator, ite_eq_right hit, mul_zero, add_zero, sub_zero] using cluster f hf hit
  have regroup : (∑ f ∈ original, ∑ i ∈ slots f, outer i) = ∑ i, outer i :=
    Finset.sum_fiberwise_of_maps_to (fun i _ => actual i) outer
  have count : (∑ f ∈ original, (slots f).card) = 11 := by
    rw [← Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := original)
      (f := inside) (fun i _ => actual i), Finset.card_univ, shell]
  have countR : (∑ f ∈ original, ((slots f).card:ℝ)) = 11 := by exact_mod_cast count
  have turns : (∑ f ∈ original, turn f) = 2*Real.pi := by
    rw [← angle_sum, Finset.sum_filter]
  have marks : (∑ f ∈ original, indicator f) = ((original.filter (x ∈ ·)).card:ℝ) := by
    dsimp only [indicator]
    rw [← Finset.sum_filter]
    simp
  have total := Finset.sum_le_sum invoice
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, faces, regroup, countR, turns, marks] at total
  by_contra! high
  have nine : (9:ℝ) ≤ (original.filter (x ∈ ·)).card := by exact_mod_cast (show 9 ≤ _ by omega)
  norm_num at total
  linarith only [total, demand, nine, Real.pi_lt_d4]

end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven
