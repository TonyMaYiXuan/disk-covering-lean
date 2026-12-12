module

public import DiskCovering.N16.Lower.Classification.TwoCoreQPrice
public import DiskCovering.N16.Lower.Classification.TwoCoreAnchorCap

@[expose] public section

/-! Q on either actual endpoint of the same short BB chord. The checked
Q cells are shared; no reflected copy of the configuration is introduced. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length length_vsub_swap)

open DiskCovering.N16.Root

open DiskCovering
open DiskCovering.N16.Lower.Classification.Model

noncomputable section

theorem twoCore_price_Q_from_anchor (ρ : ℝ) (s : TwoCoreInput ρ)
    (i : Fin s.B) (v w : Fin 16) (h : Fin s.faces.length)
    (hi : i.val ∈ faceVertices (s.faces.get h))
    (hv : v.val ∈ faceVertices (s.faces.get h))
    (hw : w.val ∈ faceVertices (s.faces.get h))
    (a θnear θfar : ℝ) (ha0 : 0 ≤ a) (haCap : a ≤ 21143/100000)
    (hnear : ‖pointComplex (circlePoint θnear) -
      pointComplex (s.centers ⟨i.val, lt_of_lt_of_le i.isLt s.boundary_le⟩)‖ ≤ ρ)
    (hfar : ‖pointComplex (circlePoint θfar) -
      pointComplex (s.centers ⟨i.val, lt_of_lt_of_le i.isLt s.boundary_le⟩)‖ ≤ 3*ρ)
    (hangle : Real.cos (θfar-θnear) = Real.cos (2*Real.pi*a)) :
    |signedIncrement (s.centers v) (s.centers w)| < 2*Real.pi*(865/1000-3*a) := by
  by_cases hsmall : a ≤ 113/600
  · have hedge := twoCore_face_edge_sharp_actual ρ s i v w h hi hv hw
    have hbudget : 0 ≤ 2*Real.pi*(865/1000-3*a-3/10) := by
      apply mul_nonneg (by positivity)
      linarith
    nlinarith
  · have hlarge : 113/600 ≤ a := le_of_lt (lt_of_not_ge hsmall)
    obtain ⟨ci,hlo,hhi⟩ := qCells_cover a hlarge haCap
    let owner : Fin 16 := ⟨i.val,lt_of_lt_of_le i.isLt s.boundary_le⟩
    let b := pointComplex (s.centers owner)
    let p := pointComplex (s.witness h)
    let x := pointComplex (s.centers v)
    let y := pointComplex (s.centers w)
    have hpb : ‖p-b‖ ≤ ρ := by
      dsimp [p,b,owner]
      rw [pointComplex_sub,pointComplex_norm]
      exact s.witness_rods h owner hi
    have hxp : ‖x-p‖ ≤ ρ := by
      dsimp [x,p]
      rw [pointComplex_sub,pointComplex_norm,length_vsub_swap]
      exact s.witness_rods h v hv
    have hyp : ‖y-p‖ ≤ ρ := by
      dsimp [y,p]
      rw [pointComplex_sub,pointComplex_norm,length_vsub_swap]
      exact s.witness_rods h w hw
    exact qCell_edge (qCells ci) (qCells_checked ci) ρ θnear θfar a b p x y
      s.radius_nonneg (twoCore_radius_le_sharp ρ s) ha0 haCap hlo hhi hangle
      hnear hfar hpb hxp hyp
      (pointComplex_ne_zero (twoCore_face_site_nonzero ρ s i v h hi hv))
      (pointComplex_ne_zero (twoCore_face_site_nonzero ρ s i w h hi hw))

/-- The right endpoint is handled with its own right anchor and the same
actual shared BB face. The cosine identity reverses the same chord arc. -/
theorem twoCore_price_Q_outer_anchors_right (ρ : ℝ) (s : TwoCoreInput ρ)
    (ib ic : Fin s.B) (v w : Fin 16) (h nearFar : Fin s.faces.length)
    (hi : ic.val ∈ faceVertices (s.faces.get h))
    (hv : v.val ∈ faceVertices (s.faces.get h))
    (hw : w.val ∈ faceVertices (s.faces.get h))
    (hfarB : ib.val ∈ faceVertices (s.faces.get nearFar))
    (hfarC : ic.val ∈ faceVertices (s.faces.get nearFar))
    (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hbranch : a < 1-21143/100000)
    (hangle : Real.cos (s.boundary.angle ⟨ic.val+1, by omega⟩ -
        s.boundary.angle ⟨ib.val, by omega⟩) = Real.cos (2*Real.pi*a)) :
    |signedIncrement (s.centers v) (s.centers w)| < 2*Real.pi*(865/1000-3*a) := by
  let owner : Fin 16 := ⟨ic.val,lt_of_lt_of_le ic.isLt s.boundary_le⟩
  have hnear : ‖pointComplex (circlePoint (s.boundary.angle ⟨ic.val+1,by omega⟩)) -
      pointComplex (s.centers owner)‖ ≤ ρ := by
    rw [pointComplex_sub,pointComplex_norm]
    exact s.boundary.right_rod ic
  have hfar := twoCore_left_anchor_near ρ s ib owner nearFar hfarB hfarC
  rw [norm_sub_rev] at hfar
  have hcap : a ≤ 21143/100000 := le_of_lt
    (twoCore_shared_face_short_width ρ s ib ic nearFar hfarB hfarC a ha0 ha1 hbranch hangle)
  have hangle' : Real.cos (s.boundary.angle ⟨ib.val,by omega⟩ -
      s.boundary.angle ⟨ic.val+1,by omega⟩) = Real.cos (2*Real.pi*a) := by
    rw [show s.boundary.angle ⟨ib.val,by omega⟩ -
      s.boundary.angle ⟨ic.val+1,by omega⟩ =
        -(s.boundary.angle ⟨ic.val+1,by omega⟩ - s.boundary.angle ⟨ib.val,by omega⟩) by ring,
      Real.cos_neg]
    exact hangle
  exact twoCore_price_Q_from_anchor ρ s ic v w h hi hv hw a _ _ ha0 hcap hnear hfar hangle'

end
end DiskCovering.N16.Lower.Classification
