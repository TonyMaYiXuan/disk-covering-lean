module

public import DiskCovering.Geometry.UnitDiskVoronoi.DirectedBoundary
public import DiskCovering.N20.Lower.Classification.SupportedCycle.FreeEdges
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[expose] public section

/-! The reduced boundary of a finite family of actual positive-oriented
faces: opposite internal occurrences cancel before angles are evaluated. -/

namespace DiskCovering.N20.Lower.Classification.SupportedCycle
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular PerturbationCurve)

open Geometry.UnitDiskVoronoi

open scoped BigOperators

noncomputable section

def actualDirectedEdges {m : ℕ} {centers : Fin m → Point}
    (faces : Finset (ActualFace centers)) : Finset (Fin m × Fin m) :=
  faces.biUnion ActualFace.positiveEdges

def actualDirectedBoundary {m : ℕ} {centers : Fin m → Point}
    (faces : Finset (ActualFace centers)) : Finset (Fin m × Fin m) := by
  classical
  exact (actualDirectedEdges faces).filter (fun e => e.swap ∉ actualDirectedEdges faces)

/-- The reduced directed boundary has no loop and never keeps both directions. -/
theorem actualDirectedBoundary_simple {m : ℕ} {centers : Fin m → Point}
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (faces : Finset (ActualFace centers)) :
    (∀ e ∈ actualDirectedBoundary faces, e.1 ≠ e.2) ∧
      (∀ e ∈ actualDirectedBoundary faces, e.swap ∉ actualDirectedBoundary faces) :=
  @Geometry.UnitDiskVoronoi.actualDirectedBoundary_simple m centers hnoThree faces

/-- The remaining directed boundary is balanced at every actual site. -/
theorem actualDirectedBoundary_balanced {m : ℕ} {centers : Fin m → Point}
    (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (faces : Finset (ActualFace centers)) (v : Fin m) :
    ((actualDirectedBoundary faces).filter (fun e => e.1 = v)).card =
      ((actualDirectedBoundary faces).filter (fun e => e.2 = v)).card :=
  @Geometry.UnitDiskVoronoi.actualDirectedBoundary_balanced m centers hinj hnoThree hnoFour hnoBoundary
    faces v

/-- An antisymmetric weight can be evaluated after all opposite face edges
have canceled. No geometric interpretation of the canceled edges is needed. -/
theorem actualDirectedBoundary_sum {m : ℕ} {centers : Fin m → Point}
    (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (faces : Finset (ActualFace centers)) (w : Fin m × Fin m → ℝ)
    (hw : ∀ e, w e.swap = -w e) :
    (∑ e ∈ actualDirectedBoundary faces, w e) =
      ∑ f ∈ faces, ∑ e ∈ f.positiveEdges, w e :=
  @Geometry.UnitDiskVoronoi.actualDirectedBoundary_sum m centers hinj hnoThree hnoFour hnoBoundary faces
    w hw

end
end DiskCovering.N20.Lower.Classification.SupportedCycle
