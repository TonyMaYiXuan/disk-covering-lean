module

public import DiskCovering.N16.Lower.Classification.PriceLGeometry
public import DiskCovering.N16.Lower.Classification.TwoCoreArc

@[expose] public section

/-! The L price on the actual owner and its real boundary anchors. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length vsub)

open DiskCovering.N16.Root

open DiskCovering
open DiskCovering.N16.Lower.Classification.Model
open InnerProductGeometry

noncomputable section

/-- Two arbitrary sites at the required 2ρ and ρ distances from the same
actual owner have the L angular price for that owner's responsibility arc. -/
theorem twoCore_price_L_cones (ρ : ℝ) (s : TwoCoreInput ρ)
    (i : Fin s.B) (x y : Point)
    (hx : length (vsub x (s.centers ⟨i.val, lt_of_lt_of_le i.isLt s.boundary_le⟩)) ≤ 2*ρ)
    (hy : length (vsub y (s.centers ⟨i.val, lt_of_lt_of_le i.isLt s.boundary_le⟩)) ≤ ρ) :
    angle (pointComplex x)
        (pointComplex (s.centers ⟨i.val, lt_of_lt_of_le i.isLt s.boundary_le⟩)) +
      angle (pointComplex y)
        (pointComplex (s.centers ⟨i.val, lt_of_lt_of_le i.isLt s.boundary_le⟩)) <
      Real.pi*(5266/10000-(6/5)*twoCoreArc ρ s i) := by
  have ha := twoCoreArc_bounds ρ s i
  obtain ⟨ci, hlo, hhi⟩ := lCells_cover (twoCoreArc ρ s i) ha.1 ha.2
  let owner : Fin 16 := ⟨i.val, lt_of_lt_of_le i.isLt s.boundary_le⟩
  let θ₀ := s.boundary.angle ⟨i.val, by omega⟩
  let θ₁ := s.boundary.angle ⟨i.val+1, by omega⟩
  have hθ : θ₁-θ₀ = 2*Real.pi*twoCoreArc ρ s i := by
    dsimp [θ₀, θ₁, twoCoreArc]
    field_simp
  have h₀ : ‖pointComplex (circlePoint θ₀)-pointComplex (s.centers owner)‖ ≤ ρ := by
    dsimp [θ₀, owner]
    rw [pointComplex_sub, pointComplex_norm]
    exact s.boundary.left_rod i
  have h₁ : ‖pointComplex (circlePoint θ₁)-pointComplex (s.centers owner)‖ ≤ ρ := by
    dsimp [θ₁, owner]
    rw [pointComplex_sub, pointComplex_norm]
    exact s.boundary.right_rod i
  have hxb : ‖pointComplex x-pointComplex (s.centers owner)‖ ≤ 2*ρ := by
    rw [pointComplex_sub, pointComplex_norm]
    exact hx
  have hyb : ‖pointComplex y-pointComplex (s.centers owner)‖ ≤ ρ := by
    rw [pointComplex_sub, pointComplex_norm]
    exact hy
  exact lCell_cones (lCells ci) (lCells_checked ci) ρ θ₀ θ₁
    (twoCoreArc ρ s i) (pointComplex (s.centers owner)) (pointComplex x) (pointComplex y)
    s.radius_nonneg (twoCore_radius_le_sharp ρ s) ha.1 ha.2 hlo hhi hθ h₀ h₁ hxb hyb

end
end DiskCovering.N16.Lower.Classification
