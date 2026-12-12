module

public import DiskCovering.N16.Lower.Classification.TwoCoreBBChordExit

@[expose] public section

/-! A three-step exclusion converts every real BB chord to an actual ear. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open Root
open DiskCovering.N16.Lower.Classification.Model

noncomputable section

/-- Once 3-step chords are excluded for this same s, each real BB chord
is a 2-step chord and its three original owners form an actual face row. -/
theorem twoCore_actual_BB_chord_is_ear (ρ : ℝ) (s : TwoCoreInput ρ)
    (hno3 : ∀ i : Fin s.B,
      ¬ (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
        (twoCoreOwnerAfter ρ s i 3))
    (a b : Fin s.B)
    (hedge : (actualLinkSkeleton s.centers).Adj (twoCoreBoundaryOwner ρ s a)
      (twoCoreBoundaryOwner ρ s b))
    (hboundary : ¬ IsBoundaryEdge s.B a.val b.val) :
    ∃ (start : Fin s.B) (h : Fin s.faces.length),
      ((start = a ∧ (finRotate s.B)^[2] start = b) ∨
       (start = b ∧ (finRotate s.B)^[2] start = a)) ∧
      faceVertices (s.faces.get h) = {(twoCoreOwnerAfter ρ s start 0).val,
        (twoCoreOwnerAfter ρ s start 1).val,(twoCoreOwnerAfter ρ s start 2).val} := by
  obtain ⟨start,span,h,hdir,hspan,hchord,_,_⟩ :=
    twoCore_actual_BB_chord_short_exit ρ s a b hedge hboundary
  rcases hspan with h2 | ⟨_,h3⟩
  · subst span
    obtain ⟨ear,_,hfaces⟩ := twoCoreShort_BBB_row2 ρ s start hchord
    exact ⟨start,ear,hdir,hfaces⟩
  · subst span
    exact (hno3 start hchord).elim

/-- B11 already has the three-step exclusion, so its actual BB chords are
unconditionally 2-step BBB ears. -/
theorem twoCore_actual_B11_BB_chord_is_ear (ρ : ℝ) (s : TwoCoreInput ρ)
    (hB : s.B = 11) (a b : Fin s.B)
    (hedge : (actualLinkSkeleton s.centers).Adj (twoCoreBoundaryOwner ρ s a)
      (twoCoreBoundaryOwner ρ s b))
    (hboundary : ¬ IsBoundaryEdge s.B a.val b.val) :
    ∃ (start : Fin s.B) (h : Fin s.faces.length),
      ((start = a ∧ (finRotate s.B)^[2] start = b) ∨
       (start = b ∧ (finRotate s.B)^[2] start = a)) ∧
      faceVertices (s.faces.get h) = {(twoCoreOwnerAfter ρ s start 0).val,
        (twoCoreOwnerAfter ρ s start 1).val,(twoCoreOwnerAfter ρ s start 2).val} := by
  exact twoCore_actual_BB_chord_is_ear ρ s
    (twoCore_no_three_step_chord_B11 ρ s hB) a b hedge hboundary

end
end DiskCovering.N16.Lower.Classification
