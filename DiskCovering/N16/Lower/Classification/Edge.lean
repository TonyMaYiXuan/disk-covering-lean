module

public import DiskCovering.Geometry.UnitDiskVoronoi.Edges
public import DiskCovering.N16.Lower.Classification.Face
public import Mathlib.Data.Finset.Card

@[expose] public section

/-! N16 names for the shared unit-disk Voronoi edge and incidence proofs. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular blend dot sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.N16.Root

/-- A direction normal to the perpendicular bisector of `a` and `b`. -/
noncomputable abbrev pairNormal (a b : Point) : Point :=
  Geometry.UnitDiskVoronoi.pairNormal (a := a) (b := b)

/-- Properly crossing empty-circle pairs would force their four sites onto
one circle. Thus under the no-four-cocircular condition, actual Voronoi
adjacencies have a noncrossing straight-site realization. -/
theorem no_crossing_pair_voronoi_adjacencies
    {m : ℕ} (centers : Fin m → Point)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    {i j k l : Fin m}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    {p q : Point} {a b : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1)
    (hip : VoronoiCell centers i p) (hjp : VoronoiCell centers j p)
    (hkq : VoronoiCell centers k q) (hlq : VoronoiCell centers l q)
    (hcross : blend a (centers i) (centers j) =
      blend b (centers k) (centers l)) : False := by
  exact Geometry.UnitDiskVoronoi.no_crossing_pair_voronoi_adjacencies
     (m := m) (centers := centers) (hnoFour := hnoFour) (i := i) (j := j) (k := k) (l := l)
     (hij := hij) (hik := hik) (hil := hil) (hjk := hjk) (hjl := hjl) (hkl := hkl) (p := p)
     (q := q) (a := a) (b := b) (ha := ha) (ha1 := ha1) (hb := hb) (hb1 := hb1) (hip := hip)
     (hjp := hjp) (hkq := hkq) (hlq := hlq) (hcross := hcross)

/-- A boundary tie of exactly two Voronoi cells always extends a short way
along their shared bisector into the disk. Transversality and strict distance
margins exclude a point-only shared cell at the outer boundary. -/
theorem boundary_pair_tie_has_interior_shared_point {m : ℕ}
    (centers : Fin m → Point) (hinj : Function.Injective centers)
    (hcenters : ∀ i, inUnitDisk (centers i))
    {i j : Fin m} (hij : i ≠ j) {p : Point}
    (hpunit : sqNorm p=1)
    (hip : VoronoiCell centers i p) (hjp : VoronoiCell centers j p)
    (howners : ∀ k, VoronoiCell centers k p → k=i ∨ k=j) :
    ∃ q, sqNorm q<1 ∧ VoronoiCell centers i q ∧ VoronoiCell centers j q ∧
      ∀ k, VoronoiCell centers k q → k=i ∨ k=j := by
  exact Geometry.UnitDiskVoronoi.boundary_pair_tie_has_interior_shared_point
     (m := m) (centers := centers) (hinj := hinj) (hcenters := hcenters) (i := i) (j := j)
     (hij := hij) (p := p) (hpunit := hpunit) (hip := hip) (hjp := hjp) (howners := howners)

/-- The common Voronoi cell of a fixed site pair is compact, so its
perpendicular-bisector projection has both a minimum and a maximum. -/
theorem shared_pair_cell_projection_extrema
    {m : ℕ} (centers : Fin m → Point) {i j : Fin m}
    (hne : ∃ p, VoronoiCell centers i p ∧ VoronoiCell centers j p) :
    ∃ pmin pmax, VoronoiCell centers i pmin ∧ VoronoiCell centers j pmin ∧
      VoronoiCell centers i pmax ∧ VoronoiCell centers j pmax ∧
      ∀ q, VoronoiCell centers i q → VoronoiCell centers j q →
        dot (pairNormal (centers i) (centers j)) pmin ≤
          dot (pairNormal (centers i) (centers j)) q ∧
        dot (pairNormal (centers i) (centers j)) q ≤
          dot (pairNormal (centers i) (centers j)) pmax := by
  exact Geometry.UnitDiskVoronoi.shared_pair_cell_projection_extrema
     (m := m) (centers := centers) (i := i) (j := j) (hne := hne)

/-- A two-owner point strictly inside the covering disk can be moved a small
positive distance along the pair bisector while preserving both owners and
the strict nearest-site margins. -/
theorem shared_pair_two_owner_interior_point_extends_with_projection
    {m : ℕ} (centers : Fin m → Point)
    (hcenters : Function.Injective centers)
    {i j : Fin m} (hij : i ≠ j) {p : Point}
    (hpInterior : sqNorm p < 1)
    (hip : VoronoiCell centers i p) (hjp : VoronoiCell centers j p)
    (howners : ∀ k, VoronoiCell centers k p → k = i ∨ k = j) :
    ∃ q, q ≠ p ∧
      dot (pairNormal (centers i) (centers j)) p <
        dot (pairNormal (centers i) (centers j)) q ∧
      VoronoiCell centers i q ∧ VoronoiCell centers j q := by
  exact Geometry.UnitDiskVoronoi.shared_pair_two_owner_interior_point_extends_with_projection
     (m := m) (centers := centers) (hcenters := hcenters) (i := i) (j := j) (hij := hij)
     (p := p) (hpInterior := hpInterior) (hip := hip) (hjp := hjp) (howners := howners)

theorem shared_pair_two_owner_interior_point_extends
    {m : ℕ} (centers : Fin m → Point)
    (hcenters : Function.Injective centers)
    {i j : Fin m} (hij : i ≠ j) {p : Point}
    (hpInterior : sqNorm p < 1)
    (hip : VoronoiCell centers i p) (hjp : VoronoiCell centers j p)
    (howners : ∀ k, VoronoiCell centers k p → k = i ∨ k = j) :
    ∃ q, q ≠ p ∧ VoronoiCell centers i q ∧ VoronoiCell centers j q := by
  exact Geometry.UnitDiskVoronoi.shared_pair_two_owner_interior_point_extends
     (m := m) (centers := centers) (hcenters := hcenters) (i := i) (j := j) (hij := hij)
     (p := p) (hpInterior := hpInterior) (hip := hip) (hjp := hjp) (howners := howners)

/-- On the perpendicular bisector of two distinct centers, the coordinate
along its normal is injective. -/
theorem pair_tie_normal_projection_injective
    {m : ℕ} {centers : Fin m → Point} {i j : Fin m}
    (hij : i ≠ j) (hcenters : Function.Injective centers)
    {p q : Point}
    (hip : VoronoiCell centers i p) (hjp : VoronoiCell centers j p)
    (hiq : VoronoiCell centers i q) (hjq : VoronoiCell centers j q)
    (hprojection : dot (pairNormal (centers i) (centers j)) p =
      dot (pairNormal (centers i) (centers j)) q) :
    p = q := by
  exact Geometry.UnitDiskVoronoi.pair_tie_normal_projection_injective
     (m := m) (centers := centers) (i := i) (j := j) (hij := hij) (hcenters := hcenters)
     (p := p) (q := q) (hip := hip) (hjp := hjp) (hiq := hiq) (hjq := hjq)
     (hprojection := hprojection)

/-- If a point on the same pair bisector has the interpolated normal
coordinate, it is exactly the corresponding convex blend. -/
theorem pair_tie_is_blend_of_normal_projection
    {m : ℕ} {centers : Fin m → Point} {i j : Fin m} {p q r : Point}
    (hij : i ≠ j) (hcenters : Function.Injective centers)
    (hip : VoronoiCell centers i p) (hjp : VoronoiCell centers j p)
    (hiq : VoronoiCell centers i q) (hjq : VoronoiCell centers j q)
    (hir : VoronoiCell centers i r) (hjr : VoronoiCell centers j r)
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hprojection : dot (pairNormal (centers i) (centers j)) r =
      a * dot (pairNormal (centers i) (centers j)) p +
        (1-a) * dot (pairNormal (centers i) (centers j)) q) :
    r = blend a p q := by
  exact Geometry.UnitDiskVoronoi.pair_tie_is_blend_of_normal_projection
     (m := m) (centers := centers) (i := i) (j := j) (p := p) (q := q) (r := r) (hij := hij)
     (hcenters := hcenters) (hip := hip) (hjp := hjp) (hiq := hiq) (hjq := hjq) (hir := hir)
     (hjr := hjr) (a := a) (ha := ha) (ha1 := ha1) (hprojection := hprojection)

theorem strict_between_real_convex {lo mid hi : ℝ}
    (hlo : lo < mid) (hhi : mid < hi) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ mid = a*lo+(1-a)*hi := by
  exact Geometry.UnitDiskVoronoi.strict_between_real_convex
     (lo := lo) (mid := mid) (hi := hi) (hlo := hlo) (hhi := hhi)

/-- Every strictly interior two-owner point lies in the relative interior of
a nontrivial segment of the shared Voronoi edge. The two directions use the
same pair bisector, and the finite strict-nearest margins provide both ends. -/
theorem shared_pair_two_owner_interior_point_is_segment_interior
    {m : ℕ} (centers : Fin m → Point)
    (hcenters : Function.Injective centers)
    {i j : Fin m} (hij : i ≠ j) {p : Point}
    (hpInterior : sqNorm p < 1)
    (hip : VoronoiCell centers i p) (hjp : VoronoiCell centers j p)
    (howners : ∀ k, VoronoiCell centers k p → k = i ∨ k = j) :
    ∃ qMinus qPlus a,
      qMinus ≠ p ∧ qPlus ≠ p ∧ qMinus ≠ qPlus ∧
      dot (pairNormal (centers i) (centers j)) qMinus <
        dot (pairNormal (centers i) (centers j)) p ∧
      dot (pairNormal (centers i) (centers j)) p <
        dot (pairNormal (centers i) (centers j)) qPlus ∧
      VoronoiCell centers i qMinus ∧ VoronoiCell centers j qMinus ∧
      VoronoiCell centers i qPlus ∧ VoronoiCell centers j qPlus ∧
      0 < a ∧ a < 1 ∧ p = blend a qMinus qPlus := by
  exact Geometry.UnitDiskVoronoi.shared_pair_two_owner_interior_point_is_segment_interior
     (m := m) (centers := centers) (hcenters := hcenters) (i := i) (j := j) (hij := hij)
     (p := p) (hpInterior := hpInterior) (hip := hip) (hjp := hjp) (howners := howners)

/-- Every exactly two-owner boundary tie lies on a nontrivial shared Voronoi
edge: it extends to a strict two-owner point in the disk, and that point is
interior to a shared-cell segment. -/
theorem boundary_pair_tie_lies_on_nontrivial_shared_edge {m : ℕ}
    (centers : Fin m → Point) (hinj : Function.Injective centers)
    (hcenters : ∀ i, inUnitDisk (centers i))
    {i j : Fin m} (hij : i ≠ j) {p : Point}
    (hpunit : sqNorm p=1)
    (hip : VoronoiCell centers i p) (hjp : VoronoiCell centers j p)
    (howners : ∀ k, VoronoiCell centers k p → k=i ∨ k=j) :
    ∃ q, sqNorm q<1 ∧ VoronoiCell centers i q ∧ VoronoiCell centers j q ∧
      ∃ qMinus qPlus a,
        qMinus≠q ∧ qPlus≠q ∧ qMinus≠qPlus ∧
        dot (pairNormal (centers i) (centers j)) qMinus <
          dot (pairNormal (centers i) (centers j)) q ∧
        dot (pairNormal (centers i) (centers j)) q <
          dot (pairNormal (centers i) (centers j)) qPlus ∧
        VoronoiCell centers i qMinus ∧ VoronoiCell centers j qMinus ∧
        VoronoiCell centers i qPlus ∧ VoronoiCell centers j qPlus ∧
        0<a ∧ a<1 ∧ q=blend a qMinus qPlus := by
  exact Geometry.UnitDiskVoronoi.boundary_pair_tie_lies_on_nontrivial_shared_edge
     (m := m) (centers := centers) (hinj := hinj) (hcenters := hcenters) (i := i) (j := j)
     (hij := hij) (p := p) (hpunit := hpunit) (hip := hip) (hjp := hjp) (howners := howners)

/-- At a minimum of the normal projection on the common Voronoi cell, an
interior point must have a third owner. Otherwise the strict-margin argument
extends the shared cell to a point with a smaller projection. -/
theorem shared_pair_min_projection_has_boundary_or_third_owner
    {m : ℕ} (centers : Fin m → Point)
    (hcenters : Function.Injective centers)
    {i j : Fin m} (hij : i ≠ j) {p : Point}
    (hip : VoronoiCell centers i p) (hjp : VoronoiCell centers j p)
    (hmin : ∀ q, VoronoiCell centers i q → VoronoiCell centers j q →
      dot (pairNormal (centers i) (centers j)) p ≤
        dot (pairNormal (centers i) (centers j)) q) :
    sqNorm p = 1 ∨ ∃ k, k ≠ i ∧ k ≠ j ∧ VoronoiCell centers k p := by
  exact Geometry.UnitDiskVoronoi.shared_pair_min_projection_has_boundary_or_third_owner
     (m := m) (centers := centers) (hcenters := hcenters) (i := i) (j := j) (hij := hij)
     (p := p) (hip := hip) (hjp := hjp) (hmin := hmin)

/-- The corresponding maximum-projection endpoint has the same alternative. -/
theorem shared_pair_max_projection_has_boundary_or_third_owner
    {m : ℕ} (centers : Fin m → Point)
    (hcenters : Function.Injective centers)
    {i j : Fin m} (hij : i ≠ j) {p : Point}
    (hip : VoronoiCell centers i p) (hjp : VoronoiCell centers j p)
    (hmax : ∀ q, VoronoiCell centers i q → VoronoiCell centers j q →
      dot (pairNormal (centers i) (centers j)) q ≤
        dot (pairNormal (centers i) (centers j)) p) :
    sqNorm p = 1 ∨ ∃ k, k ≠ i ∧ k ≠ j ∧ VoronoiCell centers k p := by
  exact Geometry.UnitDiskVoronoi.shared_pair_max_projection_has_boundary_or_third_owner
     (m := m) (centers := centers) (hcenters := hcenters) (i := i) (j := j) (hij := hij)
     (p := p) (hip := hip) (hjp := hjp) (hmax := hmax)

/-- Every nonempty common pair cell has extremal projection points. If either
extremum is strictly inside the unit disk, it is a three-site tie rather than
a two-site endpoint. -/
theorem shared_pair_cell_extrema_are_boundary_or_triple
    {m : ℕ} (centers : Fin m → Point)
    (hcenters : Function.Injective centers)
    {i j : Fin m} (hij : i ≠ j)
    (hne : ∃ p, VoronoiCell centers i p ∧ VoronoiCell centers j p) :
    ∃ pmin pmax,
      VoronoiCell centers i pmin ∧ VoronoiCell centers j pmin ∧
      (sqNorm pmin = 1 ∨ ∃ k, k ≠ i ∧ k ≠ j ∧ VoronoiCell centers k pmin) ∧
      VoronoiCell centers i pmax ∧ VoronoiCell centers j pmax ∧
      (sqNorm pmax = 1 ∨ ∃ k, k ≠ i ∧ k ≠ j ∧ VoronoiCell centers k pmax) := by
  exact Geometry.UnitDiskVoronoi.shared_pair_cell_extrema_are_boundary_or_triple
     (m := m) (centers := centers) (hcenters := hcenters) (i := i) (j := j) (hij := hij)
     (hne := hne)

/-- Each extremal endpoint of a nonempty shared pair cell is either on the
outer circle or is one of the actual extracted triple-tie face witnesses. -/
theorem shared_pair_cell_extrema_are_boundary_or_face
    {m : ℕ} (centers : Fin m → Point)
    (hcenters : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    {i j : Fin m} (hij : i ≠ j)
    (hne : ∃ p, VoronoiCell centers i p ∧ VoronoiCell centers j p) :
    ∃ pmin pmax,
      VoronoiCell centers i pmin ∧ VoronoiCell centers j pmin ∧
      (sqNorm pmin = 1 ∨ ∃ f : VoronoiFace centers,
        i ∈ f.val ∧ j ∈ f.val ∧ f.witness = pmin) ∧
      VoronoiCell centers i pmax ∧ VoronoiCell centers j pmax ∧
      (sqNorm pmax = 1 ∨ ∃ f : VoronoiFace centers,
        i ∈ f.val ∧ j ∈ f.val ∧ f.witness = pmax) := by
  exact Geometry.UnitDiskVoronoi.shared_pair_cell_extrema_are_boundary_or_face
     (m := m) (centers := centers) (hcenters := hcenters) (hnoThree := hnoThree) (i := i)
     (j := j) (hij := hij) (hne := hne)

/-- The complete intersection of two Voronoi cells is exactly the line
segment between its two projection extrema. Convexity gives every blend;
injectivity of the pair-bisector projection gives the converse. -/
theorem shared_pair_cell_is_segment
    {m : ℕ} (centers : Fin m → Point)
    (hcenters : Function.Injective centers)
    {i j : Fin m} (hij : i ≠ j)
    (hne : ∃ p, VoronoiCell centers i p ∧ VoronoiCell centers j p) :
    ∃ pmin pmax,
      VoronoiCell centers i pmin ∧ VoronoiCell centers j pmin ∧
      VoronoiCell centers i pmax ∧ VoronoiCell centers j pmax ∧
      ∀ q, (VoronoiCell centers i q ∧ VoronoiCell centers j q) ↔
        ∃ a, 0 ≤ a ∧ a ≤ 1 ∧ q = blend a pmin pmax := by
  exact Geometry.UnitDiskVoronoi.shared_pair_cell_is_segment
     (m := m) (centers := centers) (hcenters := hcenters) (i := i) (j := j) (hij := hij)
     (hne := hne)

/-- If exactly two cells own a point on the unit circle, it is an endpoint of
their compact shared Voronoi segment. The shared edge enters the disk, while
strict convexity forbids a boundary point in its relative interior. -/
theorem boundary_pair_tie_is_shared_segment_endpoint
    {m : ℕ} (centers : Fin m → Point)
    (hinj : Function.Injective centers)
    (hcenters : ∀ i, inUnitDisk (centers i))
    {i j : Fin m} (hij : i ≠ j) {p : Point}
    (hpunit : sqNorm p=1)
    (hip : VoronoiCell centers i p) (hjp : VoronoiCell centers j p)
    (howners : ∀ k, VoronoiCell centers k p → k=i ∨ k=j) :
    ∃ pmin pmax,
      VoronoiCell centers i pmin ∧ VoronoiCell centers j pmin ∧
      VoronoiCell centers i pmax ∧ VoronoiCell centers j pmax ∧
      (p=pmin ∨ p=pmax) := by
  exact Geometry.UnitDiskVoronoi.boundary_pair_tie_is_shared_segment_endpoint
     (m := m) (centers := centers) (hinj := hinj) (hcenters := hcenters) (i := i) (j := j)
     (hij := hij) (p := p) (hpunit := hpunit) (hip := hip) (hjp := hjp) (howners := howners)

theorem face_exists_third_label
    {m : ℕ} {centers : Fin m → Point} (f : VoronoiFace centers)
    (i j : Fin m) :
    ∃ k, k ∈ f.val ∧ k ≠ i ∧ k ≠ j := by
  exact Geometry.UnitDiskVoronoi.face_exists_third_label
     (m := m) (centers := centers) (f := f) (i := i) (j := j)

/-- The strict interior of a nontrivial shared Voronoi edge has exactly its
two endpoint sites as owners. A third owner there would persist to both edge
endpoints, giving two circumcenters for the same noncollinear triple. -/
theorem pair_shared_edge_strict_interior_has_exactly_two_owners
    {m : ℕ} (centers : Fin m → Point)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    {i j : Fin m} (hij : i ≠ j) {p q : Point} (hpq : p ≠ q)
    (hip : VoronoiCell centers i p) (hjp : VoronoiCell centers j p)
    (hiq : VoronoiCell centers i q) (hjq : VoronoiCell centers j q)
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    VoronoiCell centers i (blend a p q) ∧
      VoronoiCell centers j (blend a p q) ∧
      ∀ k, VoronoiCell centers k (blend a p q) → k = i ∨ k = j := by
  exact Geometry.UnitDiskVoronoi.pair_shared_edge_strict_interior_has_exactly_two_owners
     (m := m) (centers := centers) (hnoThree := hnoThree) (i := i) (j := j) (hij := hij)
     (p := p) (q := q) (hpq := hpq) (hip := hip) (hjp := hjp) (hiq := hiq) (hjq := hjq) (a := a)
     (ha := ha) (ha1 := ha1)

/-- Three distinct extracted faces cannot all contain the same pair of sites.
Their circumcenters lie on the pair bisector. The middle one is a strict
blend of the other two; a third owner there would then persist to both
endpoints, contradicting either four-way general position or uniqueness of a
noncollinear circumcenter. -/
theorem no_three_pair_voronoi_faces
    {m : ℕ} (centers : Fin m → Point)
    (hcenters : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    {i j : Fin m} (hij : i ≠ j)
    (f g h : VoronoiFace centers)
    (hif : i ∈ f.val) (hjf : j ∈ f.val)
    (hig : i ∈ g.val) (hjg : j ∈ g.val)
    (hih : i ∈ h.val) (hjh : j ∈ h.val)
    (hfg : f ≠ g) (hfh : f ≠ h) (hgh : g ≠ h) : False := by
  exact Geometry.UnitDiskVoronoi.no_three_pair_voronoi_faces
     (m := m) (centers := centers) (hcenters := hcenters) (hnoThree := hnoThree)
     (hnoFour := hnoFour) (hnoBoundary := hnoBoundary) (i := i) (j := j) (hij := hij) (f := f)
     (g := g) (h := h) (hif := hif) (hjf := hjf) (hig := hig) (hjg := hjg) (hih := hih)
     (hjh := hjh) (hfg := hfg) (hfh := hfh) (hgh := hgh)

/-- The finite set of extracted triangular faces incident to a fixed
unordered pair of center labels. -/
noncomputable abbrev voronoiPairFaces {m : ℕ} (centers : Fin m → Point)
    (i j : Fin m) : Finset (Finset (Fin m)) :=
  Geometry.UnitDiskVoronoi.voronoiPairFaces (m := m) (centers := centers) (i := i) (j := j)

/-- Every Voronoi edge has at most two distinct incident triangular faces.
This is the finite incidence bound needed for the later planar dual count. -/
theorem voronoiPairFaces_card_le_two
    {m : ℕ} (centers : Fin m → Point)
    (hcenters : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    {i j : Fin m} (hij : i ≠ j) :
    (voronoiPairFaces centers i j).card ≤ 2 := by
  exact Geometry.UnitDiskVoronoi.voronoiPairFaces_card_le_two
     (m := m) (centers := centers) (hcenters := hcenters) (hnoThree := hnoThree)
     (hnoFour := hnoFour) (hnoBoundary := hnoBoundary) (i := i) (j := j) (hij := hij)


end DiskCovering.N16.Lower.Classification
