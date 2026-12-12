module

public import DiskCovering.N16.Lower.Classification.TwoCoreQPrice
public import DiskCovering.N16.Lower.Classification.TwoCoreAnchorCap

@[expose] public section

/-! Q price from real faces and the two exposed boundary anchors. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open DiskCovering
open DiskCovering.N16.Lower.Classification.Model

noncomputable section

/-- A supported inner edge and a shared boundary face supply Q's near/far
rods and its four-rod width bound for the selected short arc. -/
theorem twoCore_price_Q_outer_anchors (ρ : ℝ) (s : TwoCoreInput ρ)
    (ib ic : Fin s.B) (v w : Fin 16) (h nearFar : Fin s.faces.length)
    (hi : ib.val ∈ faceVertices (s.faces.get h))
    (hv : v.val ∈ faceVertices (s.faces.get h))
    (hw : w.val ∈ faceVertices (s.faces.get h))
    (hfarB : ib.val ∈ faceVertices (s.faces.get nearFar))
    (hfarC : ic.val ∈ faceVertices (s.faces.get nearFar))
    (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hbranch : a < 1-21143/100000)
    (hangle : Real.cos (s.boundary.angle ⟨ic.val+1, by omega⟩ -
        s.boundary.angle ⟨ib.val, by omega⟩) = Real.cos (2*Real.pi*a)) :
    |signedIncrement (s.centers v) (s.centers w)| < 2*Real.pi*(865/1000-3*a) := by
  let owner : Fin 16 := ⟨ib.val, lt_of_lt_of_le ib.isLt s.boundary_le⟩
  have hfar := twoCore_right_anchor_near ρ s ic owner nearFar hfarC hfarB
  rw [norm_sub_rev] at hfar
  have hcap : a ≤ 21143/100000 := le_of_lt
    (twoCore_shared_face_short_width ρ s ib ic nearFar hfarB hfarC a ha0 ha1 hbranch hangle)
  exact twoCore_price_Q ρ s ib v w h hi hv hw a
    (s.boundary.angle ⟨ic.val+1, by omega⟩) ha0 hcap hfar hangle

end
end DiskCovering.N16.Lower.Classification
