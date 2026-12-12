module

public import DiskCovering.N16.Lower.Classification.TwoCoreInnerTotalTurn
public import DiskCovering.N16.Lower.Classification.TwoCoreArcBudget

@[expose] public section

/-! Exact Q/F accounting for a four-owner short cap on a four-point core.
The geometric caller supplies the actual edge prices and arc sums. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open scoped BigOperators

noncomputable section

/-- The three possible numbers of cap-end guards all cost strictly less
than one turn. `inside` is the set of the four actual core edges supported
at a cap endpoint; `outsideArc` is indexed by those same edges. -/
theorem four_core_short_cap_price_contradiction
    (increment outsideArc : Fin 4 → ℝ) (inside : Finset (Fin 4)) (width : ℝ)
    (hcard : inside.card ≤ 2)
    (hwidth : width ≤ 21143/100000)
    (hlower : 1-8*(9974/100000 : ℝ) ≤ width)
    (houtside : 1-width-(4+inside.card)*(9974/100000 : ℝ) ≤
      ∑ i ∈ Finset.univ \ inside, outsideArc i)
    (hturn : 2*Real.pi ≤ |∑ i : Fin 4, increment i|)
    (hprice : ∀ i, |increment i| < 2*Real.pi*
      (if i ∈ inside then 865/1000-3*width else 19/40-3*outsideArc i)) : False := by
  classical
  let other : Finset (Fin 4) := Finset.univ \ inside
  have hother : other.card = 4-inside.card := by
    dsimp [other]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ inside)]
    simp
  have hinsideFilter : (Finset.univ : Finset (Fin 4)).filter (fun i => i ∈ inside) = inside := by
    ext i
    simp
  have houtsideFilter : (Finset.univ : Finset (Fin 4)).filter (fun i => i ∉ inside) = other := by
    ext i
    simp [other]
  have hmul : (∑ i ∈ other, (3 : ℝ)*outsideArc i) =
      3*(∑ i ∈ other, outsideArc i) := by rw [Finset.mul_sum]
  have hout : (∑ i ∈ other, ((19/40 : ℝ)-3*outsideArc i)) =
      (other.card : ℝ)*(19/40)-3*(∑ i ∈ other, outsideArc i) := by
    rw [Finset.sum_sub_distrib,hmul]
    simp
  have hsum : (∑ i : Fin 4, if i ∈ inside then (865/1000 : ℝ)-3*width
      else 19/40-3*outsideArc i) =
      (inside.card : ℝ)*(865/1000-3*width) +
        ((4-inside.card : ℕ) : ℝ)*(19/40)-3*(∑ i ∈ other, outsideArc i) := by
    rw [Finset.sum_ite,hinsideFilter,houtsideFilter,hout,hother]
    simp
    ring
  have hp := winding_sum_strict_price (by decide : 0 < 4) increment
    (fun i => if i ∈ inside then 865/1000-3*width else 19/40-3*outsideArc i)
    hturn hprice
  rw [hsum] at hp
  change 1-width-(4+inside.card)*(9974/100000 : ℝ) ≤
    ∑ i ∈ other, outsideArc i at houtside
  have hk : inside.card = 0 ∨ inside.card = 1 ∨ inside.card = 2 := by omega
  rcases hk with hk | hk | hk <;> simp [hk] at hp houtside <;> nlinarith

end
end DiskCovering.N16.Lower.Classification
