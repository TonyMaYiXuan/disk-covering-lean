module

public import DiskCovering.N16.Lower.Classification.Model

@[expose] public section

/-! The explicit rotation/reflection used to normalize an actual anchor. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length length_nonneg length_sq sqNorm vsub)

open DiskCovering.N16.Root

open DiskCovering
open DiskCovering.N16.Lower.Classification.Model

noncomputable section

/-- Rotate the selected anchor to angle zero, optionally reversing the
    boundary direction. -/
def normalizedOrientation (θ : ℝ) (reverse : Bool) (p : Point) : Point :=
  (Real.cos θ*p.1 + Real.sin θ*p.2,
    if reverse then -(Real.cos θ*p.2-Real.sin θ*p.1)
    else Real.cos θ*p.2-Real.sin θ*p.1)

theorem normalizedOrientation_preserves_length (θ : ℝ) (reverse : Bool) (p q : Point) :
    length (vsub (normalizedOrientation θ reverse p) (normalizedOrientation θ reverse q)) =
      length (vsub p q) := by
  have hsq :
      sqNorm (vsub (normalizedOrientation θ reverse p) (normalizedOrientation θ reverse q)) =
        (Real.cos θ^2+Real.sin θ^2)*sqNorm (vsub p q) := by
    cases reverse <;> dsimp [normalizedOrientation, sqNorm, vsub] <;> ring
  apply (sq_eq_sq₀ (length_nonneg _) (length_nonneg _)).mp
  rw [length_sq, length_sq, hsq, Real.cos_sq_add_sin_sq, one_mul]

theorem normalizedOrientation_circle (θ t : ℝ) (reverse : Bool) :
    normalizedOrientation θ reverse (circlePoint t) =
      circlePoint (if reverse then θ-t else t-θ) := by
  cases reverse <;> apply Prod.ext <;>
    simp [normalizedOrientation, circlePoint, Real.cos_sub, Real.sin_sub] <;> ring

theorem normalizedOrientation_anchor (θ : ℝ) (reverse : Bool) :
    normalizedOrientation θ reverse (circlePoint θ) = (1,0) := by
  rw [normalizedOrientation_circle]
  cases reverse <;> simp [circlePoint]

end
end DiskCovering.N16.Lower.Classification
