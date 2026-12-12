module

public import DiskCovering.N16.Lower.Classification.TwoCoreEarElimination
public import DiskCovering.N16.Lower.Classification.TwoCoreTwoEarBudget

@[expose] public section

/-! Two actual B12 ears with disjoint owner caps are impossible. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open Root
open DiskCovering.N16.Lower.Classification.Model
open Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators

noncomputable section

theorem TwoCoreSupportedCycle.four_disjoint_ears_impossible {ρ : ℝ} {s : TwoCoreInput ρ}
    {hn : 4 = s.I} (c : TwoCoreSupportedCycle ρ s 4 hn) (hB : s.B = 12)
    (a b : Fin s.B)
    (ha : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s a 0)
      (twoCoreOwnerAfter ρ s a 2))
    (hb : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s b 0)
      (twoCoreOwnerAfter ρ s b 2))
    (hdisjoint : Disjoint (twoCoreEarCap ρ s a) (twoCoreEarCap ρ s b)) : False := by
  classical
  let cap₁ := twoCoreEarCap ρ s a
  let cap₂ := twoCoreEarCap ρ s b
  let width₁ := ∑ k ∈ cap₁, twoCoreArc ρ s k
  let width₂ := ∑ k ∈ cap₂, twoCoreArc ρ s k
  let inside₁ := (Finset.univ : Finset (Fin 4)).filter (fun i => c.guardIndex i ∈ cap₁)
  let inside₂ := (Finset.univ : Finset (Fin 4)).filter (fun i => c.guardIndex i ∈ cap₂)
  let increment := fun i : Fin 4 => signedIncrement (c.cycle.point i) (c.cycle.point (next i))
  have hcard₁ := c.four_ear_exactly_one_guard hB a ha
  have hcard₂ := c.four_ear_exactly_one_guard hB b hb
  change inside₁.card = 1 at hcard₁
  change inside₂.card = 1 at hcard₂
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hcard₁
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hcard₂
  have himem : i ∈ inside₁ := by rw [hi]; simp
  have hjmem : j ∈ inside₂ := by rw [hj]; simp
  have hig : c.guardIndex i ∈ cap₁ := (Finset.mem_filter.mp himem).2
  have hjg : c.guardIndex j ∈ cap₂ := (Finset.mem_filter.mp hjmem).2
  have hij : i ≠ j := by
    intro he
    apply (Finset.disjoint_left.mp hdisjoint) hig
    simpa [he] using hjg
  have hdata₁ := c.ear_Q_and_arc_budget a ha 5 (by omega)
  have hdata₂ := c.ear_Q_and_arc_budget b hb 5 (by omega)
  change inside₁.card ≤ 2 ∧ width₁ ≤ 21143/100000 ∧
    (∀ k ∈ inside₁, |increment k| < 2*Real.pi*(865/1000-3*width₁)) ∧ _ at hdata₁
  change inside₂.card ≤ 2 ∧ width₂ ≤ 21143/100000 ∧
    (∀ k ∈ inside₂, |increment k| < 2*Real.pi*(865/1000-3*width₂)) ∧ _ at hdata₂
  have hQ₁ := hdata₁.2.2.1 i himem
  have hQ₂ := hdata₂.2.2.1 j hjmem
  let cap := cap₁ ∪ cap₂
  let inside := (Finset.univ : Finset (Fin 4)).filter (fun k => c.guardIndex k ∈ cap)
  have hcap₁ : cap₁.card = 3 := twoCoreOwnerBlock_card ρ s a 3 (by omega)
  have hcap₂ : cap₂.card = 3 := twoCoreOwnerBlock_card ρ s b 3 (by omega)
  have hcap : cap.card = 6 := by
    dsimp [cap]
    rw [Finset.card_union_of_disjoint hdisjoint,hcap₁,hcap₂]
  have hinside : inside = {i,j} := by
    have heq : inside = inside₁ ∪ inside₂ := by
      ext k
      simp [inside,inside₁,inside₂,cap]
    rw [heq,hi,hj]
    simp
  have hwidth : (∑ k ∈ cap, twoCoreArc ρ s k) = width₁+width₂ := by
    dsimp [cap,width₁,width₂]
    exact Finset.sum_union hdisjoint
  have harcs := twoCore_cap_outside_guard_lower ρ s cap c.guardIndex c.guardIndex_injective 2 (by omega)
  change 1-(∑ k ∈ cap, twoCoreArc ρ s k)-
      ((2+inside.card : ℕ) : ℝ)*(9974/100000) ≤
      ∑ k ∈ Finset.univ \ inside, twoCoreArc ρ s (c.guardIndex k) at harcs
  rw [hwidth,hinside] at harcs
  have hout : 1-width₁-width₂-4*(9974/100000 : ℝ) ≤
      ∑ k ∈ (Finset.univ : Finset (Fin 4)) \ {i,j}, twoCoreArc ρ s (c.guardIndex k) := by
    rw [show ({i,j} : Finset (Fin 4)).card = 2 by simp [hij]] at harcs
    norm_num at harcs ⊢
    linarith
  apply four_core_disjoint_two_ear_contradiction increment
    (fun k => twoCoreArc ρ s (c.guardIndex k)) i j hij width₁ width₂ hout
    c.four_winding_lower hQ₁ hQ₂
  intro k _
  exact c.actual_F_price k

end
end DiskCovering.N16.Lower.Classification
