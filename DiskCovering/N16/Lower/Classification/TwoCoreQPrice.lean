module

public import DiskCovering.N16.Lower.Classification.PriceQGeometry
public import DiskCovering.N16.Lower.Classification.TwoCoreEdge

@[expose] public section

/-! The Q price for an actual supported face and a near/far anchor pair. -/

set_option maxHeartbeats 0

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length length_vsub_swap)

open DiskCovering.N16.Root

open DiskCovering
open DiskCovering.N16.Lower.Classification.Model

noncomputable section

/-- The far anchor's three-rod bound and its turn separation are explicit;
    both are supplied by the actual ear and its consistent angle lift. -/
theorem twoCore_price_Q (ρ : ℝ) (s : TwoCoreInput ρ)
    (i : Fin s.B) (v w : Fin 16) (h : Fin s.faces.length)
    (hi : i.val ∈ faceVertices (s.faces.get h))
    (hv : v.val ∈ faceVertices (s.faces.get h))
    (hw : w.val ∈ faceVertices (s.faces.get h))
    (a θfar : ℝ) (ha0 : 0 ≤ a) (haCap : a ≤ 21143/100000)
    (hfar : ‖pointComplex (circlePoint θfar) -
      pointComplex (s.centers ⟨i.val, lt_of_lt_of_le i.isLt s.boundary_le⟩)‖ ≤ 3*ρ)
    (hangle : Real.cos (θfar-s.boundary.angle ⟨i.val, by omega⟩) =
      Real.cos (2*Real.pi*a)) :
    |signedIncrement (s.centers v) (s.centers w)| < 2*Real.pi*(865/1000-3*a) := by
  by_cases hsmall : a ≤ 113/600
  · have hedge := twoCore_face_edge_sharp_actual ρ s i v w h hi hv hw
    have hbudget : 0 ≤ 2*Real.pi*(865/1000-3*a-3/10) := by
      apply mul_nonneg (by positivity)
      linarith
    nlinarith
  · have hlarge : 113/600 ≤ a := le_of_lt (lt_of_not_ge hsmall)
    obtain ⟨ci, hlo, hhi⟩ := qCells_cover a hlarge haCap
    let owner : Fin 16 := ⟨i.val, lt_of_lt_of_le i.isLt s.boundary_le⟩
    let b := pointComplex (s.centers owner)
    let p := pointComplex (s.witness h)
    let x := pointComplex (s.centers v)
    let y := pointComplex (s.centers w)
    let θnear := s.boundary.angle ⟨i.val, by omega⟩
    have hnear : ‖pointComplex (circlePoint θnear)-b‖ ≤ ρ := by
      dsimp [θnear,b,owner]
      rw [pointComplex_sub, pointComplex_norm]
      exact s.boundary.left_rod i
    have hpb : ‖p-b‖ ≤ ρ := by
      dsimp [p,b]
      rw [pointComplex_sub, pointComplex_norm]
      exact s.witness_rods h owner hi
    have hxp : ‖x-p‖ ≤ ρ := by
      dsimp [x,p]
      rw [pointComplex_sub, pointComplex_norm, length_vsub_swap]
      exact s.witness_rods h v hv
    have hyp : ‖y-p‖ ≤ ρ := by
      dsimp [y,p]
      rw [pointComplex_sub, pointComplex_norm, length_vsub_swap]
      exact s.witness_rods h w hw
    have hresult := qCell_edge (qCells ci) (qCells_checked ci) ρ θnear θfar a b p x y
      s.radius_nonneg (twoCore_radius_le_sharp ρ s) ha0 haCap hlo hhi hangle
      hnear hfar hpb hxp hyp
      (pointComplex_ne_zero (twoCore_face_site_nonzero ρ s i v h hi hv))
      (pointComplex_ne_zero (twoCore_face_site_nonzero ρ s i w h hi hw))
    exact hresult

end
end DiskCovering.N16.Lower.Classification
