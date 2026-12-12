module

public import DiskCovering.N16.Lower.Classification.TwoCoreNonzero
public import DiskCovering.N16.Lower.Classification.PriceThree
public import DiskCovering.N16.Lower.Classification.PriceFive
public import DiskCovering.N16.Lower.Classification.PriceTwelve

@[expose] public section

/-! Three supported-edge prices with no extra nonzero-site premises. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model

noncomputable section

theorem twoCore_price_six_fifths (ρ : ℝ) (s : TwoCoreInput ρ)
    (i : Fin s.B) (v w : Fin 16) (h : Fin s.faces.length)
    (hi : i.val ∈ faceVertices (s.faces.get h))
    (hv : v.val ∈ faceVertices (s.faces.get h))
    (hw : w.val ∈ faceVertices (s.faces.get h)) :
    |signedIncrement (s.centers v) (s.centers w)| <
      2*Real.pi*(41/125-(6/5)*twoCoreArc ρ s i) := by
  exact twoCore_face_price_six_fifths ρ s i v w h hi hv hw
    (twoCore_face_site_nonzero ρ s i v h hi hv)
    (twoCore_face_site_nonzero ρ s i w h hi hw)

theorem twoCore_price_twelve_sevenths (ρ : ℝ) (s : TwoCoreInput ρ)
    (i : Fin s.B) (v w : Fin 16) (h : Fin s.faces.length)
    (hi : i.val ∈ faceVertices (s.faces.get h))
    (hv : v.val ∈ faceVertices (s.faces.get h))
    (hw : w.val ∈ faceVertices (s.faces.get h)) :
    |signedIncrement (s.centers v) (s.centers w)| <
      2*Real.pi*(361/1000-(12/7)*twoCoreArc ρ s i) := by
  exact twoCore_face_price_twelve_sevenths ρ s i v w h hi hv hw
    (twoCore_face_site_nonzero ρ s i v h hi hv)
    (twoCore_face_site_nonzero ρ s i w h hi hw)

theorem twoCore_price_three (ρ : ℝ) (s : TwoCoreInput ρ)
    (i : Fin s.B) (v w : Fin 16) (h : Fin s.faces.length)
    (hi : i.val ∈ faceVertices (s.faces.get h))
    (hv : v.val ∈ faceVertices (s.faces.get h))
    (hw : w.val ∈ faceVertices (s.faces.get h)) :
    |signedIncrement (s.centers v) (s.centers w)| <
      2*Real.pi*(19/40-3*twoCoreArc ρ s i) := by
  exact twoCore_face_price_three ρ s i v w h hi hv hw
    (twoCore_face_site_nonzero ρ s i v h hi hv)
    (twoCore_face_site_nonzero ρ s i w h hi hw)

end
end DiskCovering.N16.Lower.Classification
