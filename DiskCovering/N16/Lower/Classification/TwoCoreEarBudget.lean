module

public import DiskCovering.N16.Lower.Classification.TwoCoreCapGuardBudget

@[expose] public section

/-! Sharp ear accounting with exact rational coefficients. The geometric
inputs are prices on the same actual supported edges, including a net price
for a two-edge block. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open scoped BigOperators

noncomputable section

def fiveCoreEarBlockPrice (k : ℕ) (width : ℝ) : ℝ :=
  if k = 0 then 0 else if k = 1 then 865/1000-3*width else 10628/10000-3*width

/-- One actual ear is impossible on the five-core ring, whether zero, one,
or two of its endpoints support the ring. The two-guard input is the net W
price, so no separate absolute-value bound is assumed for its two edges. -/
theorem five_core_ear_price_contradiction
    (increment guardArc : Fin 5 → ℝ) (inside : Finset (Fin 5)) (width : ℝ)
    (hcard : inside.card ≤ 2) (hwidth : width ≤ 21143/100000)
    (houtside : 1-width-(3+inside.card)*(9974/100000 : ℝ) ≤
      ∑ i ∈ Finset.univ \ inside, guardArc i)
    (hturn : 2*Real.pi ≤ |∑ i : Fin 5, increment i|)
    (hblock : |∑ i ∈ inside, increment i| ≤
      2*Real.pi*fiveCoreEarBlockPrice inside.card width)
    (hprice : ∀ i ∉ inside, |increment i| < 2*Real.pi*(19/40-3*guardArc i)) :
    False := by
  classical
  let outside := (Finset.univ : Finset (Fin 5)) \ inside
  have hex : ∃ i : Fin 5, i ∉ inside := by
    by_contra hn
    push Not at hn
    have hfull : inside = Finset.univ := by
      apply Finset.eq_univ_of_forall
      exact hn
    rw [hfull] at hcard
    simp at hcard
  have houtsideCard : outside.card = 5-inside.card := by
    dsimp [outside]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ inside)]
    simp
  have hp := winding_block_strict_price increment
    (fun i => 19/40-3*guardArc i) inside (fiveCoreEarBlockPrice inside.card width)
    hex hturn hblock hprice
  have hsum : (∑ i ∈ outside, ((19/40 : ℝ)-3*guardArc i)) =
      ((5-inside.card : ℕ) : ℝ)*(19/40)-3*(∑ i ∈ outside, guardArc i) := by
    rw [Finset.sum_sub_distrib,←Finset.mul_sum]
    simp [houtsideCard]
  change 1 < fiveCoreEarBlockPrice inside.card width +
    ∑ i ∈ outside, ((19/40 : ℝ)-3*guardArc i) at hp
  rw [hsum] at hp
  change 1-width-(3+inside.card)*(9974/100000 : ℝ) ≤
    ∑ i ∈ outside, guardArc i at houtside
  have hk : inside.card = 0 ∨ inside.card = 1 ∨ inside.card = 2 := by omega
  rcases hk with hk | hk | hk <;>
    simp [hk,fiveCoreEarBlockPrice] at hp houtside <;> nlinarith

/-- On a four-core ring a zero-guard ear contradicts the F 6/5 price. -/
theorem four_core_no_guard_ear_price_contradiction
    (increment guardArc : Fin 4 → ℝ) (width : ℝ)
    (hwidth : width ≤ 21143/100000)
    (harcs : 1-width-5*(9974/100000 : ℝ) ≤ ∑ i : Fin 4, guardArc i)
    (hturn : 2*Real.pi ≤ |∑ i : Fin 4, increment i|)
    (hprice : ∀ i, |increment i| < 2*Real.pi*(328/1000-(6/5)*guardArc i)) :
    False := by
  have hp := winding_sum_strict_price (by decide : 0 < 4) increment
    (fun i => 328/1000-(6/5)*guardArc i) hturn hprice
  have hsum : (∑ i : Fin 4, ((328/1000 : ℝ)-(6/5)*guardArc i)) =
      4*(328/1000 : ℝ)-(6/5)*(∑ i : Fin 4, guardArc i) := by
    rw [Finset.sum_sub_distrib,←Finset.mul_sum]
    simp
  rw [hsum] at hp
  nlinarith

/-- Combine L and W for the same net turn; the middle owner's arc is at
most A, so the endpoint guard arcs sum to at least width minus A. -/
theorem two_guard_ear_mixed_price (turn width endpoints : ℝ)
    (hendpoints : width-9974/100000 ≤ endpoints)
    (hL : |turn| < 2*Real.pi*((5266/10000)-(3/5)*endpoints))
    (hW : |turn| < 2*Real.pi*((10628/10000)-3*width)) :
    |turn| ≤ 2*Real.pi*
      ((3/4)*((5266/10000)-(3/5)*(width-9974/100000)) +
       (1/4)*((10628/10000)-3*width)) := by
  have hnon : 0 ≤ (2*Real.pi)*(endpoints-(width-9974/100000)) :=
    mul_nonneg (by positivity) (by linarith)
  nlinarith

/-- The mixed L/W net price rules out a two-guard ear on the four-core
ring. The cancellation of the actual ear width is exact. -/
theorem four_core_two_guard_ear_price_contradiction
    (increment guardArc : Fin 4 → ℝ) (inside : Finset (Fin 4)) (width : ℝ)
    (hcard : inside.card = 2)
    (houtside : 1-width-7*(9974/100000 : ℝ) ≤
      ∑ i ∈ Finset.univ \ inside, guardArc i)
    (hturn : 2*Real.pi ≤ |∑ i : Fin 4, increment i|)
    (hblock : |∑ i ∈ inside, increment i| ≤ 2*Real.pi*
      ((3/4)*((5266/10000)-(3/5)*(width-9974/100000)) +
       (1/4)*((10628/10000)-3*width)))
    (hprice : ∀ i ∉ inside, |increment i| < 2*Real.pi*(328/1000-(6/5)*guardArc i)) :
    False := by
  classical
  let outside := (Finset.univ : Finset (Fin 4)) \ inside
  have hex : ∃ i : Fin 4, i ∉ inside := by
    by_contra hn
    push Not at hn
    have hfull : inside = Finset.univ := Finset.eq_univ_of_forall hn
    rw [hfull] at hcard
    simp at hcard
  have houtsideCard : outside.card = 2 := by
    dsimp [outside]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ inside)]
    simp [hcard]
  have hp := winding_block_strict_price increment (fun i => 328/1000-(6/5)*guardArc i)
    inside ((3/4)*((5266/10000)-(3/5)*(width-9974/100000)) +
      (1/4)*((10628/10000)-3*width)) hex hturn hblock hprice
  have hsum : (∑ i ∈ outside, ((328/1000 : ℝ)-(6/5)*guardArc i)) =
      2*(328/1000 : ℝ)-(6/5)*(∑ i ∈ outside, guardArc i) := by
    rw [Finset.sum_sub_distrib,←Finset.mul_sum]
    simp [houtsideCard]
  change 1 < _ + ∑ i ∈ outside, ((328/1000 : ℝ)-(6/5)*guardArc i) at hp
  rw [hsum] at hp
  change 1-width-7*(9974/100000 : ℝ) ≤ ∑ i ∈ outside, guardArc i at houtside
  nlinarith

end
end DiskCovering.N16.Lower.Classification
