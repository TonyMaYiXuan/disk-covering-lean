module

public import DiskCovering.Geometry.UnitDiskVoronoi.PairIncidence
public import DiskCovering.N20.Lower.Classification.SupportedCycle.TripleEdge
public import DiskCovering.Geometry.UnitDiskVoronoi.Edges

@[expose] public section

/-! Actual shared Voronoi segments and the face witnesses at their ends. -/

namespace DiskCovering.N20.Lower.Classification.SupportedCycle
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular PerturbationCurve sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open Geometry.UnitDiskVoronoi

abbrev PairExtrema {m : ℕ} (centers : Fin m → Point) (i j : Fin m) :=
  Geometry.UnitDiskVoronoi.PairExtrema centers i j

/-- Projection extrema of the real common cell are distinct and each is
either a boundary tie or the witness of an extracted face. -/
theorem actual_pair_has_extrema {m : ℕ}
    (centers : Fin m → Point) (hinj : Function.Injective centers)
    (hcenters : ∀ i, inUnitDisk (centers i))
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    {i j : Fin m} (hij : i ≠ j)
    (hne : ∃ p, VoronoiCell centers i p ∧ VoronoiCell centers j p) :
    Nonempty (PairExtrema centers i j) :=
  @Geometry.UnitDiskVoronoi.actual_pair_has_extrema m centers hinj hcenters hnoThree hnoFour hnoBoundary
    i j hij hne

/-- Every actual triangular face containing the pair is witnessed at one
of the two endpoints of its shared Voronoi segment. -/
theorem PairExtrema.face_witness_at_endpoint {m : ℕ}
    {centers : Fin m → Point} {i j : Fin m}
    (e : PairExtrema centers i j) (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hij : i ≠ j) (f : ActualFace centers)
    (hif : i ∈ f.val) (hjf : j ∈ f.val) :
    f.witness = e.minimum ∨ f.witness = e.maximum :=
  @Geometry.UnitDiskVoronoi.PairExtrema.face_witness_at_endpoint m centers i j e hinj hnoThree hij f hif
    hjf

/-- The witness of every extracted face is strictly inside the unit disk. -/
theorem ActualFace.witness_interior {m : ℕ} {centers : Fin m → Point}
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (f : ActualFace centers) : sqNorm f.witness < 1 :=
  @Geometry.UnitDiskVoronoi.VoronoiFace.witness_interior m centers hnoThree hnoFour hnoBoundary f

/-- A point of the common cell on the unit circle is one of the two
projection extrema of that same cell. -/
theorem PairExtrema.boundary_at_endpoint {m : ℕ}
    {centers : Fin m → Point} {i j : Fin m}
    (e : PairExtrema centers i j) (hinj : Function.Injective centers)
    (hij : i ≠ j) {p : Point} (hpunit : sqNorm p = 1)
    (hpi : VoronoiCell centers i p) (hpj : VoronoiCell centers j p) :
    p = e.minimum ∨ p = e.maximum :=
  @Geometry.UnitDiskVoronoi.PairExtrema.boundary_at_endpoint m centers i j e hinj hij p hpunit hpi hpj

/-- An actual pair with no common boundary point has exactly two incident
three-center faces. -/
theorem pair_faces_eq_two_of_no_boundary {m : ℕ}
    (centers : Fin m → Point) (hinj : Function.Injective centers)
    (hcenters : ∀ i, inUnitDisk (centers i))
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    {i j : Fin m} (hij : i ≠ j)
    (hne : ∃ p, VoronoiCell centers i p ∧ VoronoiCell centers j p)
    (hnot : ∀ p, sqNorm p = 1 → ¬ (VoronoiCell centers i p ∧ VoronoiCell centers j p)) :
    (voronoiPairFaces centers i j).card = 2 :=
  @Geometry.UnitDiskVoronoi.pair_faces_eq_two_of_no_boundary m centers hinj hcenters hnoThree hnoFour
    hnoBoundary i j hij hne hnot

/-- If an actual pair meets the unit circle, at most one of its segment
endpoints can be a face witness. -/
theorem pair_faces_le_one_of_boundary {m : ℕ}
    (centers : Fin m → Point) (hinj : Function.Injective centers)
    (hcenters : ∀ i, inUnitDisk (centers i))
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    {i j : Fin m} (hij : i ≠ j) {p : Point} (hpunit : sqNorm p = 1)
    (hpi : VoronoiCell centers i p) (hpj : VoronoiCell centers j p) :
    (voronoiPairFaces centers i j).card ≤ 1 :=
  @Geometry.UnitDiskVoronoi.pair_faces_le_one_of_boundary m centers hinj hcenters hnoThree hnoFour
    hnoBoundary i j hij p hpunit hpi hpj

end DiskCovering.N20.Lower.Classification.SupportedCycle
