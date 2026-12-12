module

public import DiskCovering.N29.Lower.Classification.OriginalFaceArea

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim)
open Geometry.Basic (cross)
open DiskCovering.N29.Lower.Classification.OriginalArea
open scoped BigOperators Classical
noncomputable section

variable {n k : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}

def central (d : Fin n → Point) (v : Fin k → Fin n) :=
  (∑ i, cross (d (v i)) (d (v (finRotate k i)))) / 2

def whole (D : PhysicalDiagram d mark r) :=
  ∑ e ∈ D.labels.2, cross (d e.1) (d e.2) / 2

structure Budgets (D : PhysicalDiagram d mark r) (v : Fin k → Fin n) : Prop where
  lower : 8991/500*r^2 < central d v
  upper : central d v ≤ 14*(faceCap:ℝ)*r^2
  rim : whole D ≤ (41*(faceCap:ℝ)-119/100)*r^2
  annulus : whole D-central d v < (41*(faceCap:ℝ)-119/100-8991/500)*r^2

end
end DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea
