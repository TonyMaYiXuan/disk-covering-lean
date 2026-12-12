module

public import DiskCovering.N16.Lower.Classification.TwoCoreEarPrices

@[expose] public section

/-! Ear exclusions use the original boundary arcs, core winding and the
net price of the two supported edges. No global bound on ear count is assumed. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open Root
open DiskCovering.N16.Lower.Classification.Model
open Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators

noncomputable section

theorem twoCore_ear_width_endpoints (ρ : ℝ) (s : TwoCoreInput ρ)
    (start : Fin s.B) :
    (∑ j ∈ twoCoreEarCap ρ s start, twoCoreArc ρ s j) - 9974/100000 ≤
      twoCoreArc ρ s start + twoCoreArc ρ s ((finRotate s.B)^[2] start) := by
  classical
  have hB : 11 ≤ s.B := by rcases s.counts with h | h <;> omega
  have hwidth : (∑ j ∈ twoCoreEarCap ρ s start, twoCoreArc ρ s j) =
      twoCoreArc ρ s start + twoCoreArc ρ s ((finRotate s.B)^[1] start) +
        twoCoreArc ρ s ((finRotate s.B)^[2] start) := by
    change (∑ j ∈ twoCoreOwnerBlockSet ρ s start 3, twoCoreArc ρ s j) = _
    rw [twoCoreOwnerBlockSet,
      Finset.sum_image (twoCoreOwnerBlock_injective ρ s start 3 (by omega)).injOn]
    simp [Fin.sum_univ_succ,twoCoreOwnerBlock,add_assoc]
  have hm := (twoCoreArc_bounds ρ s ((finRotate s.B)^[1] start)).2
  linarith

/-- There is no real outer ear on the five-point core. -/
theorem TwoCoreSupportedCycle.five_no_outer_ear {ρ : ℝ} {s : TwoCoreInput ρ}
    {hn : 5 = s.I} (c : TwoCoreSupportedCycle ρ s 5 hn)
    (hB : s.B = 11) (start : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s start 0)
      (twoCoreOwnerAfter ρ s start 2)) : False := by
  classical
  let cap := twoCoreEarCap ρ s start
  let width := ∑ j ∈ cap, twoCoreArc ρ s j
  let inside := (Finset.univ : Finset (Fin 5)).filter (fun edge => c.guardIndex edge ∈ cap)
  let inc := fun edge : Fin 5 => signedIncrement (c.cycle.point edge) (c.cycle.point (next edge))
  have hcard := c.five_ear_has_two_guards hB start chord
  change inside.card = 2 at hcard
  have hdata := c.ear_Q_and_arc_budget start chord 3 (by omega)
  change inside.card ≤ 2 ∧ width ≤ 21143/100000 ∧
    (∀ edge ∈ inside, |inc edge| < 2*Real.pi*(865/1000-3*width)) ∧
    1-width-((3+inside.card : ℕ) : ℝ)*(9974/100000) ≤
      ∑ edge ∈ Finset.univ \ inside, twoCoreArc ρ s (c.guardIndex edge) at hdata
  obtain ⟨hle,hwidth,_,harcs⟩ := hdata
  have hp := c.two_ear_guards_prices start chord hcard
  change |∑ edge ∈ inside, inc edge| < 2*Real.pi*(10628/10000-3*width) ∧ _ at hp
  have hblock : |∑ edge ∈ inside, inc edge| ≤
      2*Real.pi*fiveCoreEarBlockPrice inside.card width := by
    simpa [hcard,fiveCoreEarBlockPrice] using le_of_lt hp.1
  have hguard : 1-width-(3+inside.card)*(9974/100000 : ℝ) ≤
      ∑ edge ∈ Finset.univ \ inside, twoCoreArc ρ s (c.guardIndex edge) := by
    push_cast at harcs
    exact harcs
  apply five_core_ear_price_contradiction inc
    (fun edge => twoCoreArc ρ s (c.guardIndex edge)) inside width hle hwidth hguard
    c.five_winding_lower hblock
  intro edge _
  exact c.actual_F_price edge

/-- Every real outer ear on the four-point core has exactly one guard. -/
theorem TwoCoreSupportedCycle.four_ear_exactly_one_guard {ρ : ℝ} {s : TwoCoreInput ρ}
    {hn : 4 = s.I} (c : TwoCoreSupportedCycle ρ s 4 hn)
    (hB : s.B = 12) (start : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s start 0)
      (twoCoreOwnerAfter ρ s start 2)) :
    ((Finset.univ : Finset (Fin 4)).filter
      (fun edge => c.guardIndex edge ∈ twoCoreEarCap ρ s start)).card = 1 := by
  classical
  let cap := twoCoreEarCap ρ s start
  let width := ∑ j ∈ cap, twoCoreArc ρ s j
  let inside := (Finset.univ : Finset (Fin 4)).filter (fun edge => c.guardIndex edge ∈ cap)
  let inc := fun edge : Fin 4 => signedIncrement (c.cycle.point edge) (c.cycle.point (next edge))
  have hpos := c.four_ear_has_guard hB start chord
  have hle := c.ear_guard_card_le_two start chord
  change 0 < inside.card at hpos
  change inside.card ≤ 2 at hle
  by_contra hbad
  change ¬ inside.card = 1 at hbad
  have hcard : inside.card = 2 := by omega
  have hdata := c.ear_Q_and_arc_budget start chord 5 (by omega)
  change inside.card ≤ 2 ∧ width ≤ 21143/100000 ∧
    (∀ edge ∈ inside, |inc edge| < 2*Real.pi*(865/1000-3*width)) ∧
    1-width-((5+inside.card : ℕ) : ℝ)*(9974/100000) ≤
      ∑ edge ∈ Finset.univ \ inside, twoCoreArc ρ s (c.guardIndex edge) at hdata
  obtain ⟨_,_,_,harcs⟩ := hdata
  have hp := c.two_ear_guards_prices start chord hcard
  change |∑ edge ∈ inside, inc edge| < 2*Real.pi*(10628/10000-3*width) ∧
    |∑ edge ∈ inside, inc edge| < 2*Real.pi*(5266/10000-(3/5)*
      (twoCoreArc ρ s start + twoCoreArc ρ s ((finRotate s.B)^[2] start))) at hp
  have hend : width-9974/100000 ≤
      twoCoreArc ρ s start + twoCoreArc ρ s ((finRotate s.B)^[2] start) :=
    twoCore_ear_width_endpoints ρ s start
  have hblock := two_guard_ear_mixed_price (∑ edge ∈ inside, inc edge) width
    (twoCoreArc ρ s start + twoCoreArc ρ s ((finRotate s.B)^[2] start)) hend hp.2 hp.1
  have hguard : 1-width-7*(9974/100000 : ℝ) ≤
      ∑ edge ∈ Finset.univ \ inside, twoCoreArc ρ s (c.guardIndex edge) := by
    simpa [hcard] using harcs
  apply four_core_two_guard_ear_price_contradiction inc
    (fun edge => twoCoreArc ρ s (c.guardIndex edge)) inside width hcard hguard
    c.four_winding_lower hblock
  intro edge _
  convert c.actual_F_six_fifths edge using 1
  norm_num

end
end DiskCovering.N16.Lower.Classification
