module

public import DiskCovering.N16.Lower.Classification.TwoCoreB11Boundary
public import DiskCovering.N16.Lower.Classification.TwoCoreActiveWord

@[expose] public section

/-! Actual boundary words change only across an actual supported core edge. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open DiskCovering Root
open DiskCovering.N16.Lower.Classification.Model
open Geometry.FiniteComplex.FiniteDirectedCycles

noncomputable section

/-- When the inner site of consecutive original BBI rows changes, their
boundary owner is the guard of precisely that core edge. -/
theorem TwoCoreSupportedCycle.B11_word_change {ρ : ℝ} {s : TwoCoreInput ρ}
    {hn : 5 = s.I} (c : TwoCoreSupportedCycle ρ s 5 hn) (_hB : s.B = 11)
    (word : Fin s.B → Fin 5) (row : Fin s.B → Fin s.faces.length)
    (hrow : ∀ i, faceVertices (s.faces.get (row i)) =
      {(twoCoreOwnerAfter ρ s i 0).val,(twoCoreOwnerAfter ρ s i 1).val,
        (twoCoreInnerSite ρ s 5 hn (word i)).val})
    (i : Fin s.B) (hdiff : word i ≠ word (finRotate s.B i)) :
    ∃ edge : Fin 5, c.guardIndex edge = finRotate s.B i ∧
      ((word i = edge ∧ word (finRotate s.B i) = next edge) ∨
       (word (finRotate s.B i) = edge ∧ word i = next edge)) := by
  classical
  let j := finRotate s.B i
  exact c.active_word_change j (word i) (word j) hdiff (row i) (row j)
    (by rw [hrow i]; simp [j,twoCoreOwnerAfter,twoCoreBoundaryOwner])
    (by rw [hrow j]; simp [twoCoreOwnerAfter,twoCoreBoundaryOwner])
    (by rw [hrow i]; simp) (by rw [hrow j]; simp)

/-- Conversely, every real guard causes a change in the boundary word. -/
theorem TwoCoreSupportedCycle.B11_guard_changes_word {ρ : ℝ} {s : TwoCoreInput ρ}
    {hn : 5 = s.I} (c : TwoCoreSupportedCycle ρ s 5 hn) (hB : s.B = 11)
    (word : Fin s.B → Fin 5) (row : Fin s.B → Fin s.faces.length)
    (hrow : ∀ i, faceVertices (s.faces.get (row i)) =
      {(twoCoreOwnerAfter ρ s i 0).val,(twoCoreOwnerAfter ρ s i 1).val,
        (twoCoreInnerSite ρ s 5 hn (word i)).val})
    (edge : Fin 5) :
    word ((finRotate s.B).symm (c.guardIndex edge)) ≠ word (c.guardIndex edge) := by
  let g := c.guardIndex edge
  let a := (finRotate s.B).symm g
  let b := finRotate s.B g
  have hrot : finRotate s.B a = g := (finRotate s.B).apply_symm_apply g
  have he₀ : twoCoreOwnerAfter ρ s a 0 = twoCoreBoundaryOwner ρ s a := rfl
  have he₁ : twoCoreOwnerAfter ρ s a 1 = twoCoreBoundaryOwner ρ s g := by
    change twoCoreBoundaryOwner ρ s (finRotate s.B a) = _
    rw [hrot]
  have he₂ : twoCoreOwnerAfter ρ s a 2 = twoCoreBoundaryOwner ρ s b := by
    change twoCoreBoundaryOwner ρ s (finRotate s.B (finRotate s.B a)) = _
    rw [hrot]
  have hab : a ≠ b := by
    intro h
    exact twoCoreOwnerAfter_ne ρ s a (a := 0) (b := 2)
      (by omega) (by omega) (by decide)
      (he₀.trans ((congrArg (twoCoreBoundaryOwner ρ s) h).trans he₂.symm))
  have hag : a ≠ g := by
    intro h
    exact twoCoreOwnerAfter_ne ρ s a (a := 0) (b := 1)
      (by omega) (by omega) (by decide)
      (he₀.trans ((congrArg (twoCoreBoundaryOwner ρ s) h).trans he₁.symm))
  have hbg : b ≠ g := by
    intro h
    exact twoCoreOwnerAfter_ne ρ s a (a := 1) (b := 2)
      (by omega) (by omega) (by decide)
      (he₁.trans ((congrArg (twoCoreBoundaryOwner ρ s) h.symm).trans he₂.symm))
  apply c.active_guard_changes_word edge a b hab hag hbg (word a) (word g) (row a) (row g)
  · rw [hrow a,he₀,he₁]
    rfl
  · exact hrow g

end
end DiskCovering.N16.Lower.Classification
