module

public import DiskCovering.N27.Lower.B16.K8.Area.Rows
public import DiskCovering.Geometry.Basic.Planar

@[expose] public section

namespace DiskCovering.N27.Lower.B16.K8.Area.Classification.B16AreaEight
open DiskCovering.N27.Root (upperRadius)
open Geometry.Basic (cross sqNorm)

open scoped BigOperators

noncomputable section

def area16 (q : Fin 16 → Point) : ℝ :=
  (∑ i, cross (q i) (q (successor i)))/2

def RefutedRods (rods : List Rod) : Prop :=
  ∀ (z : Fin 80 → Point) (d : ℝ), 0 ≤ d → d ≤ upperRadius →
    (∀ i : Fin 16, sqNorm (z (site i.val))=1) →
    (∀ a ∈ rods, sqDist (z a.1) (z a.2) ≤ d^2) →
    (30323/10000 : ℝ) ≤ area16 (fun i => z (site i.val)) → False

abbrev Refuted (p : Shape) := RefutedRods p.rods

abbrev ShapeBlock := {ps : List Shape // ∀ p ∈ ps, Refuted p}

end

end DiskCovering.N27.Lower.B16.K8.Area.Classification.B16AreaEight
