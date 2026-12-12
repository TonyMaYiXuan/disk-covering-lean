module

public import DiskCovering.Geometry.UnitDiskVoronoi.TripleEdge
public import DiskCovering.N20.Lower.Classification.SupportedCycle.FaceSides
public import DiskCovering.Geometry.UnitDiskVoronoi.Edges

@[expose] public section

/-! Nondegeneracy of actual common Voronoi cells, including an edge first
encountered at a three-owner vertex. -/

namespace DiskCovering.N20.Lower.Classification.SupportedCycle
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular PerturbationCurve sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open Geometry.UnitDiskVoronoi

/-- A three-owner vertex has a nearby strictly interior point on the same
pair bisector with exactly the two selected owners. -/
theorem triple_tie_has_nearby_two_owner_point {m : ℕ}
    (centers : Fin m → Point)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    {i j k : Fin m} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {p : Point} (hip : VoronoiCell centers i p) (hjp : VoronoiCell centers j p)
    (hkp : VoronoiCell centers k p) :
    ∃ q, q ≠ p ∧ sqNorm q < 1 ∧ VoronoiCell centers i q ∧ VoronoiCell centers j q ∧
      ∀ l, VoronoiCell centers l q → l = i ∨ l = j :=
  @Geometry.UnitDiskVoronoi.triple_tie_has_nearby_two_owner_point m centers hnoThree hnoFour hnoBoundary
    i j k hij hjk hik p hip hjp hkp

/-- Every actual adjacent pair has a nontrivial common Voronoi segment.
The shared point may lie on the unit circle, have two owners in the interior,
or be a trivalent vertex. -/
theorem actual_pair_cell_nontrivial {m : ℕ}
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
    ∃ p q, p ≠ q ∧ VoronoiCell centers i p ∧ VoronoiCell centers j p ∧
      VoronoiCell centers i q ∧ VoronoiCell centers j q :=
  @Geometry.UnitDiskVoronoi.actual_pair_cell_nontrivial m centers hinj hcenters hnoThree hnoFour
    hnoBoundary i j hij hne

end DiskCovering.N20.Lower.Classification.SupportedCycle
