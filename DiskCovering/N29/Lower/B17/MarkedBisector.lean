module

public import DiskCovering.N29.Lower.B17.MarkedGridChecks
public import DiskCovering.Geometry.Circle.EqualRadiusBisector

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.MarkedLedger.Chart.Bisector
open Geometry.Basic (cross dot length sqNorm)
open Geometry.Rod.TwoLayerBoundaryCount
noncomputable section
abbrev middle := Geometry.Circle.EqualRadiusBisector.middle
abbrev normal := Geometry.Circle.EqualRadiusBisector.normal
theorem gram (x y : Point) : (dot x y)^2+(cross x y)^2=sqNorm x*sqNorm y := Geometry.Circle.EqualRadiusBisector.gram x y

theorem conservation {x y c : Point} (eq : sqDist c x=sqDist c y) :
    let d := sqDist x y
    let e := sqDist c x
    let J := cross x y
    4*e-d=4*sqNorm (normal x y c) ∧
    d*(e+dot x y-sqNorm c)^2=(4*e-d)*J^2 := Geometry.Circle.EqualRadiusBisector.conservation eq

/-- The original outer switch, and the opposite branch of the same perpendicular
bisector when its unconstrained minimum lies outside the unit lens. -/
theorem radial {x y c : Point} (eq : sqDist c x=sqDist c y) (cap : sqDist c x≤1) :
    let d := sqDist x y
    let j := cross x y
    let g := sqNorm c-1-dot x y
    let h := 1+dot x y-sqNorm c
    (0≤g → d*g^2≤(4-d)*j^2) ∧
    ((sqNorm x-sqNorm y)^2≤4*sqNorm c*d) ∧
    (d*(4-d)≤4*j^2 → 0≤h → d*h^2≤(4-d)*j^2) ∧
    length (middle x y)≤length c+Real.sqrt (1-d/4) := Geometry.Circle.EqualRadiusBisector.radial eq cap
end
end DiskCovering.N29.Lower.B17.B17Unit22.MarkedLedger.Chart.Bisector
