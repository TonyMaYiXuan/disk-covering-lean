module

public import DiskCovering.N16.Lower.Classification.TwoCoreEarSupport

@[expose] public section

/-! The two possible relative positions of two actual B12 ears. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open Root
open DiskCovering.N16.Lower.Classification.Model

noncomputable section

def earBlock {B : ℕ} (i : Fin B) : Finset (Fin B) :=
  {i,finRotate B i,(finRotate B)^[2] i}

theorem twoCoreEarCap_eq_block (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B) :
    twoCoreEarCap ρ s i = earBlock i := by
  have hu : (Finset.univ : Finset (Fin 3)) = {0,1,2} := by decide +kernel
  simp [twoCoreEarCap,twoCoreOwnerBlockSet,twoCoreOwnerBlock,earBlock,hu]

private theorem earBlock12_cases : ∀ a b : Fin 12,
    a ≠ b → b ≠ finRotate 12 a → a ≠ finRotate 12 b →
    Disjoint (earBlock a) (earBlock b) ∨
      b = (finRotate 12)^[2] a ∨ a = (finRotate 12)^[2] b := by
  decide +kernel

theorem earBlock_B12_cases {B : ℕ} (hB : B = 12) (a b : Fin B)
    (hne : a ≠ b) (h₁ : b ≠ finRotate B a) (h₂ : a ≠ finRotate B b) :
    Disjoint (earBlock a) (earBlock b) ∨
      b = (finRotate B)^[2] a ∨ a = (finRotate B)^[2] b := by
  subst B
  exact earBlock12_cases a b hne h₁ h₂

/-- Two different genuine ears have disjoint caps or share exactly the
endpoint determined by their two-step relative position. -/
theorem twoCore_B12_two_ear_positions (ρ : ℝ) (s : TwoCoreInput ρ)
    (hB : s.B = 12) (a b : Fin s.B) (hne : a ≠ b)
    (ha : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s a 0)
      (twoCoreOwnerAfter ρ s a 2))
    (hb : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s b 0)
      (twoCoreOwnerAfter ρ s b 2)) :
    Disjoint (twoCoreEarCap ρ s a) (twoCoreEarCap ρ s b) ∨
      b = (finRotate s.B)^[2] a ∨ a = (finRotate s.B)^[2] b := by
  have h₁ : b ≠ finRotate s.B a := by
    intro h
    subst b
    apply twoCore_adjacent_short_chords_impossible ρ s a ha
    simpa [twoCoreOwnerAfter,Function.iterate_succ_apply'] using hb
  have h₂ : a ≠ finRotate s.B b := by
    intro h
    subst a
    apply twoCore_adjacent_short_chords_impossible ρ s b hb
    simpa [twoCoreOwnerAfter,Function.iterate_succ_apply'] using ha
  simpa [twoCoreEarCap_eq_block] using earBlock_B12_cases hB a b hne h₁ h₂

end
end DiskCovering.N16.Lower.Classification
