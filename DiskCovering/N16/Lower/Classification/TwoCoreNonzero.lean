module

public import DiskCovering.N16.Lower.Classification.CommonAnchor

@[expose] public section

/-! Sites in a face incident to a boundary owner are actually nonzero. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open DiskCovering
open DiskCovering.N16.Lower.Classification.Model

noncomputable section

theorem twoCore_face_site_nonzero (ρ : ℝ) (s : TwoCoreInput ρ)
    (i : Fin s.B) (v : Fin 16) (h : Fin s.faces.length)
    (hi : i.val ∈ faceVertices (s.faces.get h))
    (hv : v.val ∈ faceVertices (s.faces.get h)) : s.centers v ≠ (0,0) := by
  intro hz
  have hnear := twoCore_left_anchor_near ρ s i v h hi hv
  have hnorm : ‖pointComplex (s.centers v) -
      pointComplex (circlePoint (s.boundary.angle ⟨i.val, by omega⟩))‖ = 1 := by
    have hzero : pointComplex (0,0) = 0 := by apply Complex.ext <;> rfl
    rw [hz, hzero, zero_sub, norm_neg]
    exact pointComplex_circle_norm (s.boundary.angle ⟨i.val, by omega⟩)
  rw [hnorm] at hnear
  have hr := twoCore_radius_le_sharp ρ s
  nlinarith

end
end DiskCovering.N16.Lower.Classification
