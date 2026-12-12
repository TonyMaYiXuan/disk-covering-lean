module

public import DiskCovering.N21.Lower.Classification.SupportedCore

@[expose] public section

/-! A complete physical wheel records the original inner sites and the
triangles incident to its central site. -/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Basic (length)

namespace StrictVoronoiCover.ActualAngularCycle

variable {R : ℝ} {D : StrictVoronoiCover R} (C : D.ActualAngularCycle)

structure CompleteWheel where
  deep : Fin D.m
  deep_inner : deep ∈ D.interiorSites
  deep_off : ∀ i, deep ≠ C.cycle.vertex i
  inside_eq : ∀ i, (C.support i).inside.val =
    {C.cycle.vertex i, C.cycle.vertex (finRotate C.cycle.length i), deep}

namespace CompleteWheel

variable {C} (W : C.CompleteWheel)

/-- Central wheel rods are consequences of membership in the original
inside face, and share its one original Voronoi witness. -/
theorem central_rods (i : Fin C.cycle.length) :
    sqDist (D.witness (C.support i).inside) (D.center (C.cycle.vertex i)) ≤ D.rho^2 ∧
    sqDist (D.witness (C.support i).inside)
      (D.center (C.cycle.vertex (finRotate C.cycle.length i))) ≤ D.rho^2 ∧
    sqDist (D.witness (C.support i).inside) (D.center W.deep) ≤ D.rho^2 := by
  have hm (j : Fin D.m)
      (hj : j ∈ ({C.cycle.vertex i,
        C.cycle.vertex (finRotate C.cycle.length i), W.deep} : Finset (Fin D.m))) :
      j ∈ (C.support i).inside.val := by rwa [W.inside_eq i]
  exact ⟨D.witness_rods _ (hm _ (by simp)),
    D.witness_rods _ (hm _ (by simp)), D.witness_rods _ (hm _ (by simp))⟩

end CompleteWheel
end StrictVoronoiCover.ActualAngularCycle

end DiskCovering.N21.Lower.Classification
