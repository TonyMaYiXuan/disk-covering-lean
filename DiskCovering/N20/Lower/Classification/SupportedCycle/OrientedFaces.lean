module

public import DiskCovering.Geometry.UnitDiskVoronoi.OrientedFaces

public import DiskCovering.N20.Lower.Classification.SupportedCycle.FaceSides
public import DiskCovering.Geometry.FiniteComplex.FiniteOrientedBoundary

@[expose] public section

/-! Positively oriented edges of actual Voronoi faces. -/

namespace DiskCovering.N20.Lower.Classification.SupportedCycle
open Geometry.Basic (PerturbationCurve cross vsub)

open Geometry.UnitDiskVoronoi

noncomputable section

def ActualFace.originalOrientation {m : ℕ} {centers : Fin m → Point}
    (f : ActualFace centers) : ℝ :=
  cross (vsub (centers (f.labels 1)) (centers (f.labels 0)))
    (vsub (centers (f.labels 2)) (centers (f.labels 0)))

def ActualFace.positiveSecond {m : ℕ} {centers : Fin m → Point}
    (f : ActualFace centers) : Fin m := by
  classical
  exact if 0 < f.originalOrientation then f.labels 1 else f.labels 2

def ActualFace.positiveThird {m : ℕ} {centers : Fin m → Point}
    (f : ActualFace centers) : Fin m := by
  classical
  exact if 0 < f.originalOrientation then f.labels 2 else f.labels 1

def ActualFace.positiveEdges {m : ℕ} {centers : Fin m → Point}
    (f : ActualFace centers) : Finset (Fin m × Fin m) :=
  {(f.labels 0, f.positiveSecond), (f.positiveSecond, f.positiveThird),
    (f.positiveThird, f.labels 0)}

theorem ActualFace.positive_labels {m : ℕ} {centers : Fin m → Point}
    (f : ActualFace centers) :
    f.labels 0 ≠ f.positiveSecond ∧
    f.positiveSecond ≠ f.positiveThird ∧
    f.labels 0 ≠ f.positiveThird ∧
    f.labels 0 ∈ f.val ∧ f.positiveSecond ∈ f.val ∧ f.positiveThird ∈ f.val :=
  @Geometry.UnitDiskVoronoi.VoronoiFace.positive_labels m centers f

theorem ActualFace.positive_orientation {m : ℕ} {centers : Fin m → Point}
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (f : ActualFace centers) :
    0 < cross (vsub (centers f.positiveSecond) (centers (f.labels 0)))
      (vsub (centers f.positiveThird) (centers (f.labels 0))) :=
  @Geometry.UnitDiskVoronoi.VoronoiFace.positive_orientation m centers hnoThree f

/-- The shoelace sum of each oriented actual face is strictly positive. -/
theorem ActualFace.positive_edges_area {m : ℕ} {centers : Fin m → Point}
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (f : ActualFace centers) :
    0 < ∑ e ∈ f.positiveEdges, cross (centers e.1) (centers e.2) :=
  @Geometry.UnitDiskVoronoi.VoronoiFace.positive_edges_area m centers hnoThree f

end
end DiskCovering.N20.Lower.Classification.SupportedCycle
