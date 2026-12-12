module

public import DiskCovering.N16.Lower.Classification.BoundaryOwnerWinding

@[expose] public section

/-! Return the checked normalized anchor winding to the original actual
Voronoi-site labels without changing their geometric identity. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter length)

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model
open scoped BigOperators

theorem signedIncrement_rotatePoint (turn : ℝ) (x y : Point) :
    signedIncrement (rotatePoint turn x) (rotatePoint turn y) = signedIncrement x y := by
  let θ := 2 * Real.pi * turn
  let u := pointComplex (circlePoint θ)
  have hu : u ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    have htrig := Real.cos_sq_add_sin_sq θ
    simp [u, pointComplex, circlePoint] at hre him
    rw [hre, him] at htrig
    norm_num at htrig
  have hrot (p : Point) : pointComplex (rotatePoint turn p) = u * pointComplex p := by
    apply Complex.ext <;>
      simp [u, θ, pointComplex, circlePoint, rotatePoint,
        Geometry.UnitDiskVoronoi.rotatePoint, Complex.mul_re, Complex.mul_im]; ring
  unfold signedIncrement
  rw [hrot y, hrot x, mul_div_mul_left _ _ hu]

/-- The original, unrotated physical boundary owners wind once in the
actual cyclic owner order. -/
theorem CyclicBoundaryOwnerWalk.boundary_site_winding
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k)) :
    (∑ i : Fin model.ownerEntrySequence.length,
      signedIncrement (centers (model.boundaryCycleSiteIndex i))
        (centers (model.boundaryCycleSiteIndex (model.nextEntryIndex i)))) = 2 * Real.pi := by
  let B := model.ownerEntrySequence.length
  let σ : Equiv.Perm (Fin B) :=
    ⟨model.nextEntryIndex, model.previousEntryIndex,
      model.previousEntryIndex_nextEntryIndex,
      model.nextEntryIndex_previousEntryIndex⟩
  let turn := -(model.entryTurn ⟨0, by
    have h := model.ownerEntrySequence_length_ge_eleven; omega⟩)
  have heq (i : Fin B) : model.anchorOwner i = rotatePoint turn
      (centers (model.boundaryCycleSiteIndex (model.nextEntryIndex i))) := by
    rfl
  have hstep (i : Fin B) :
      signedIncrement (model.anchorOwner i) (model.anchorOwner (model.nextEntryIndex i)) =
        signedIncrement (centers (model.boundaryCycleSiteIndex (σ i)))
          (centers (model.boundaryCycleSiteIndex (model.nextEntryIndex (σ i)))) := by
    rw [heq i, heq (model.nextEntryIndex i), signedIncrement_rotatePoint]
    rfl
  calc
    (∑ i : Fin B, signedIncrement (centers (model.boundaryCycleSiteIndex i))
        (centers (model.boundaryCycleSiteIndex (model.nextEntryIndex i)))) =
      ∑ i : Fin B, signedIncrement (centers (model.boundaryCycleSiteIndex (σ i)))
        (centers (model.boundaryCycleSiteIndex (model.nextEntryIndex (σ i)))) := by
          exact (Equiv.sum_comp σ _).symm
    _ = ∑ i : Fin B, signedIncrement (model.anchorOwner i)
          (model.anchorOwner (model.nextEntryIndex i)) := by
          apply Finset.sum_congr rfl
          intro i _
          exact (hstep i).symm
    _ = 2 * Real.pi := model.boundary_owner_winding hnoBoundary

end DiskCovering.N16.Lower.Classification
