module

public import DiskCovering.N16.Lower.Classification.TwoCoreBBChordEar
public import DiskCovering.N16.Lower.Classification.TwoCoreThreeChordBudget

@[expose] public section

/-! Assemble the actual 11/12-owner three-step exclusions into the
unconditional real BB-chord-to-ear conclusion. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open Root
open DiskCovering.N16.Lower.Classification.Model

noncomputable section

theorem twoCore_no_three_step_chord (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B) :
    ¬ (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 3) := by
  rcases s.counts with ⟨hB,_⟩ | ⟨hB,_⟩
  · exact twoCore_no_three_step_chord_B11 ρ s hB i
  · exact twoCore_no_three_step_chord_B12 ρ s hB i

/-- Every actual non-boundary BB edge cuts off a real 2-step BBB ear in
the original face table, with no additional classification premise. -/
theorem twoCore_actual_BB_chord_is_ear_unconditional (ρ : ℝ) (s : TwoCoreInput ρ)
    (a b : Fin s.B)
    (hedge : (actualLinkSkeleton s.centers).Adj (twoCoreBoundaryOwner ρ s a)
      (twoCoreBoundaryOwner ρ s b))
    (hboundary : ¬ IsBoundaryEdge s.B a.val b.val) :
    ∃ (start : Fin s.B) (h : Fin s.faces.length),
      ((start = a ∧ (finRotate s.B)^[2] start = b) ∨
       (start = b ∧ (finRotate s.B)^[2] start = a)) ∧
      faceVertices (s.faces.get h) = {(twoCoreOwnerAfter ρ s start 0).val,
        (twoCoreOwnerAfter ρ s start 1).val,(twoCoreOwnerAfter ρ s start 2).val} := by
  exact twoCore_actual_BB_chord_is_ear ρ s (twoCore_no_three_step_chord ρ s)
    a b hedge hboundary

end
end DiskCovering.N16.Lower.Classification
