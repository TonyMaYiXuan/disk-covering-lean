module

public import DiskCovering.Geometry.UnitDiskVoronoi.FaceSides

public import DiskCovering.Geometry.UnitDiskVoronoi.Faces
public import DiskCovering.Geometry.Basic.Planar

@[expose] public section

/-! The case-20 actual-face interface uses the shared Voronoi opposite-side theorems. -/

namespace DiskCovering.N20.Lower.Classification.SupportedCycle
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular PerturbationCurve cross vsub)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open Geometry.UnitDiskVoronoi

noncomputable abbrev ActualFace {m : ℕ} (centers : Fin m → Point) :=
  Geometry.UnitDiskVoronoi.VoronoiFace centers

/-- If a nearest site ties another site, the second site is also an owner at
the very same point. -/
theorem voronoi_owner_of_equal_distance {m : ℕ} {centers : Fin m → Point}
    {i j : Fin m} {p : Point} (hi : VoronoiCell centers i p)
    (hij : sqDist p (centers i) = sqDist p (centers j)) :
    VoronoiCell centers j p :=
  @Geometry.UnitDiskVoronoi.voronoi_owner_of_equal_distance m centers i j p hi hij

/-- A non-owner is strictly farther than any owner at the same point. -/
theorem voronoi_strictly_farther_of_not_owner {m : ℕ}
    {centers : Fin m → Point} {i j : Fin m} {p : Point}
    (hi : VoronoiCell centers i p) (hj : ¬ VoronoiCell centers j p) :
    sqDist p (centers i) < sqDist p (centers j) :=
  @Geometry.UnitDiskVoronoi.voronoi_strictly_farther_of_not_owner m centers i j p hi hj

/-- At two Voronoi vertices sharing the sites `i,j`, if the third owner at
each vertex is absent at the other, the two third sites lie strictly on
opposite sides of the line through the shared sites. -/
theorem voronoi_shared_pair_opposite_of_exclusive_owners {m : ℕ}
    (centers : Fin m → Point) (hinj : Function.Injective centers)
    {i j k l : Fin m} (hij : i ≠ j) {p q : Point}
    (hip : VoronoiCell centers i p) (hjp : VoronoiCell centers j p)
    (hkp : VoronoiCell centers k p)
    (hiq : VoronoiCell centers i q) (hjq : VoronoiCell centers j q)
    (hlq : VoronoiCell centers l q)
    (hlp : ¬ VoronoiCell centers l p) (hkq : ¬ VoronoiCell centers k q) :
    cross (vsub (centers j) (centers i)) (vsub (centers k) (centers i)) *
      cross (vsub (centers j) (centers i)) (vsub (centers l) (centers i)) < 0 :=
  @Geometry.UnitDiskVoronoi.voronoi_shared_pair_opposite_of_exclusive_owners m centers hinj i j k l hij
    p q hip hjp hkp hiq hjq hlq hlp hkq

/-- Exact face-level version: the same extracted faces and their chosen
circumcenter witnesses provide the two exclusive third owners. -/
theorem ActualFace.shared_pair_opposite {m : ℕ}
    {centers : Fin m → Point} (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (f g : ActualFace centers) {i j k l : Fin m} (hij : i ≠ j)
    (hif : i ∈ f.val) (hjf : j ∈ f.val) (hkf : k ∈ f.val)
    (hig : i ∈ g.val) (hjg : j ∈ g.val) (hlg : l ∈ g.val)
    (hlf : l ∉ f.val) (hkg : k ∉ g.val) :
    cross (vsub (centers j) (centers i)) (vsub (centers k) (centers i)) *
      cross (vsub (centers j) (centers i)) (vsub (centers l) (centers i)) < 0 :=
  @Geometry.UnitDiskVoronoi.VoronoiFace.shared_pair_opposite m centers hinj hnoThree hnoFour
    hnoBoundary f g i j k l hij hif hjf hkf hig hjg hlg hlf hkg

theorem ActualFace.eq_three_members {m : ℕ}
    {centers : Fin m → Point} (f : ActualFace centers)
    {i j k : Fin m} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : i ∈ f.val) (hj : j ∈ f.val) (hk : k ∈ f.val) :
    f.val = {i, j, k} :=
  @Geometry.UnitDiskVoronoi.VoronoiFace.eq_three_members m centers f i j k hij hik hjk hi hj hk

/-- The opposite-side conclusion for any two different actual faces sharing
two sites. The third labels are genuine members of the respective faces. -/
theorem ActualFace.distinct_shared_pair_opposite {m : ℕ}
    {centers : Fin m → Point} (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (f g : ActualFace centers) (hfg : f ≠ g) {i j k l : Fin m}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hil : i ≠ l) (hjl : j ≠ l)
    (hif : i ∈ f.val) (hjf : j ∈ f.val) (hkf : k ∈ f.val)
    (hig : i ∈ g.val) (hjg : j ∈ g.val) (hlg : l ∈ g.val) :
    cross (vsub (centers j) (centers i)) (vsub (centers k) (centers i)) *
      cross (vsub (centers j) (centers i)) (vsub (centers l) (centers i)) < 0 :=
  @Geometry.UnitDiskVoronoi.VoronoiFace.distinct_shared_pair_opposite m centers hinj hnoThree hnoFour
    hnoBoundary f g hfg i j k l hij hik hjk hil hjl hif hjf hkf hig hjg hlg

end DiskCovering.N20.Lower.Classification.SupportedCycle
