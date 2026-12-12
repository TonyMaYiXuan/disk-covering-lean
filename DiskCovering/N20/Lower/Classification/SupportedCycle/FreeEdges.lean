module

public import DiskCovering.Geometry.UnitDiskVoronoi.OrientedFaces

public import DiskCovering.N20.Lower.Classification.SupportedCycle.OrientedFaces

@[expose] public section

/-! Free edges of actual faces from the shared Voronoi geometry. -/

namespace DiskCovering.N20.Lower.Classification.SupportedCycle
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular PerturbationCurve cross vsub)

open Geometry.UnitDiskVoronoi

theorem ActualFace.positive_edge_side {m : ℕ} {centers : Fin m → Point}
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (f : ActualFace centers) (e : Fin m × Fin m) (he : e ∈ f.positiveEdges) :
    e.1 ≠ e.2 ∧ ∃ k, e.1 ≠ k ∧ e.2 ≠ k ∧ e.1 ∈ f.val ∧ e.2 ∈ f.val ∧ k ∈ f.val ∧
      0 < cross (vsub (centers e.2) (centers e.1)) (vsub (centers k) (centers e.1)) :=
  @Geometry.UnitDiskVoronoi.VoronoiFace.positive_edge_side m centers hnoThree f e he

/-- Distinct actual faces cannot contain the same positively oriented edge. -/
theorem positive_actual_edge_unique {m : ℕ} {centers : Fin m → Point}
    (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (f g : ActualFace centers) (e : Fin m × Fin m)
    (hf : e ∈ f.positiveEdges) (hg : e ∈ g.positiveEdges) : f = g :=
  @Geometry.UnitDiskVoronoi.positive_actual_edge_unique m centers hinj hnoThree hnoFour hnoBoundary f g
    e hf hg

/-- A triangle contains both distinct sites exactly when one orientation of
their pair is among its three positively oriented edges. -/
theorem ActualFace.positive_edge_iff_pair {m : ℕ} {centers : Fin m → Point}
    (f : ActualFace centers) (e : Fin m × Fin m) (hne : e.1 ≠ e.2) :
    (e ∈ f.positiveEdges ∨ e.swap ∈ f.positiveEdges) ↔
      e.1 ∈ f.val ∧ e.2 ∈ f.val :=
  @Geometry.UnitDiskVoronoi.VoronoiFace.positive_edge_iff_pair m centers f e hne

/-- Every nonempty subset of the actual three-center face set has an actual
site pair that occurs in exactly one of those faces. -/
theorem actual_faces_have_free_edge {m : ℕ} {centers : Fin m → Point}
    (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (faces : Finset (ActualFace centers)) (hne : faces.Nonempty) :
    ∃ i j : Fin m, i ≠ j ∧
      (faces.filter (fun f => i ∈ f.val ∧ j ∈ f.val)).card = 1 :=
  @Geometry.UnitDiskVoronoi.actual_faces_have_free_edge m centers hinj hnoThree hnoFour hnoBoundary
    faces hne

end DiskCovering.N20.Lower.Classification.SupportedCycle
