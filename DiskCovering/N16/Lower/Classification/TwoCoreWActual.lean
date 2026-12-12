module

public import DiskCovering.N16.Lower.Classification.PriceW
public import DiskCovering.N16.Lower.Classification.TwoCoreAnchorCap

@[expose] public section

/-! The W price on the same actual middle face and its outer anchors. -/

set_option maxHeartbeats 0

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open DiskCovering
open DiskCovering.N16.Lower.Classification.Model
open scoped RealInnerProductSpace
open InnerProductGeometry

noncomputable section

/-- If the two exposed owners' real outer anchors have turn separation `a`,
the same actual three-face fan satisfies the W net-angle price.  Both far
anchor rods come from the middle face and its own real witness. -/
theorem twoCore_unit_fan_W_price (ρ : ℝ) (s : TwoCoreInput ρ)
    (ib ic : Fin s.B) (u v w : Fin 16)
    (h₁ h₂ h₃ : Fin s.faces.length)
    (h₁b : ib.val ∈ faceVertices (s.faces.get h₁))
    (h₁u : u.val ∈ faceVertices (s.faces.get h₁))
    (h₁v : v.val ∈ faceVertices (s.faces.get h₁))
    (h₂b : ib.val ∈ faceVertices (s.faces.get h₂))
    (h₂c : ic.val ∈ faceVertices (s.faces.get h₂))
    (h₂v : v.val ∈ faceVertices (s.faces.get h₂))
    (h₃c : ic.val ∈ faceVertices (s.faces.get h₃))
    (h₃v : v.val ∈ faceVertices (s.faces.get h₃))
    (h₃w : w.val ∈ faceVertices (s.faces.get h₃))
    (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hbranch : a < 1-21143/100000)
    (hangle : Real.cos (s.boundary.angle ⟨ic.val+1, by omega⟩ -
        s.boundary.angle ⟨ib.val, by omega⟩) = Real.cos (2*Real.pi*a)) :
    |signedIncrement (s.centers u) (s.centers v) +
      signedIncrement (s.centers v) (s.centers w)| <
      2*Real.pi*(10628/10000-3*a) := by
  let b : Fin 16 := ⟨ib.val, lt_of_lt_of_le ib.isLt s.boundary_le⟩
  let c : Fin 16 := ⟨ic.val, lt_of_lt_of_le ic.isLt s.boundary_le⟩
  let p := s.witness h₂
  let θb := s.boundary.angle ⟨ib.val, by omega⟩
  let θc := s.boundary.angle ⟨ic.val+1, by omega⟩
  have hb₁ : b.val ∈ faceVertices (s.faces.get h₁) := h₁b
  have hb₂ : b.val ∈ faceVertices (s.faces.get h₂) := h₂b
  have hc₂ : c.val ∈ faceVertices (s.faces.get h₂) := h₂c
  have hc₃ : c.val ∈ faceVertices (s.faces.get h₃) := h₃c
  have hnearB : ‖pointComplex (circlePoint θb)-pointComplex (s.centers b)‖ ≤ ρ := by
    dsimp [θb,b]
    rw [pointComplex_sub, pointComplex_norm]
    exact s.boundary.left_rod ib
  have hnearC : ‖pointComplex (circlePoint θc)-pointComplex (s.centers c)‖ ≤ ρ := by
    dsimp [θc,c]
    rw [pointComplex_sub, pointComplex_norm]
    exact s.boundary.right_rod ic
  have hfarB := twoCore_right_anchor_near ρ s ic b h₂ h₂c hb₂
  have hfarC := twoCore_left_anchor_near ρ s ib c h₂ h₂b hc₂
  rw [norm_sub_rev] at hfarB hfarC
  have hub : ‖pointComplex (s.centers u)-pointComplex (s.centers b)‖ ≤ 2*ρ := by
    rw [pointComplex_sub, pointComplex_norm]
    exact twoCore_face_pair_distance ρ s u b h₁ h₁u hb₁
  have hwc : ‖pointComplex (s.centers w)-pointComplex (s.centers c)‖ ≤ 2*ρ := by
    rw [pointComplex_sub, pointComplex_norm]
    exact twoCore_face_pair_distance ρ s w c h₃ h₃w hc₃
  have hpb : ‖pointComplex p-pointComplex (s.centers b)‖ ≤ ρ := by
    rw [pointComplex_sub, pointComplex_norm]
    exact s.witness_rods h₂ b hb₂
  have hpc : ‖pointComplex p-pointComplex (s.centers c)‖ ≤ ρ := by
    rw [pointComplex_sub, pointComplex_norm]
    exact s.witness_rods h₂ c hc₂
  have hab : Real.cos (θc-θb) = Real.cos (2*Real.pi*a) := hangle
  have hac : Real.cos (θb-θc) = Real.cos (2*Real.pi*a) := by
    rw [show θb-θc = -(θc-θb) by ring, Real.cos_neg]
    exact hab
  have haCap : a ≤ 21143/100000 := le_of_lt
    (twoCore_shared_face_short_width ρ s ib ic h₂ h₂b h₂c a ha0 ha1 hbranch hangle)
  have hB := near_far_cones_W ρ θb θc a (pointComplex (s.centers b))
    (pointComplex (s.centers u)) (pointComplex p) s.radius_nonneg
    (twoCore_radius_le_sharp ρ s) ha0 haCap hab hnearB hfarB hub hpb
  have hC := near_far_cones_W ρ θc θb a (pointComplex (s.centers c))
    (pointComplex (s.centers w)) (pointComplex p) s.radius_nonneg
    (twoCore_radius_le_sharp ρ s) ha0 haCap hac hnearC hfarC hwc hpc
  have hnet := twoCore_unit_fan_angle_bound ρ s ib ic u v w h₁ h₂ h₃
    h₁b h₁u h₁v h₂b h₂c h₂v h₃c h₃v h₃w
  dsimp only at hnet
  linarith

end
end DiskCovering.N16.Lower.Classification
