module

public import DiskCovering.Geometry.Radial.RadialBoundaryRegularity
public import DiskCovering.Geometry.UnitDiskVoronoi.Edges

@[expose] public section

/-!
actual interior vertices behind boundary switches.

The shared Voronoi segment and its extrema are extracted by the existing
common UnitDiskVoronoi/Edges theorems.  The new argument uses the single
boundary-contact theorem to force an interior triple at one extremum.
In the physical no-outer-triple branch this is the central Voronoi vertex.
Thus no supplied table of vertices, circumcenter witnesses, or wheel
realization is used to obtain these points.

This does not yet prove the cyclic ordering or angle sums required by
FiniteWheelArea.WheelGeometry.  Those are separate remaining obligations.
-/

namespace DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
open DiskCovering.Geometry.UnitDiskVoronoi (boundary_pair_tie_lies_on_nontrivial_shared_edge pairNormal shared_pair_cell_projection_extrema shared_pair_max_projection_has_boundary_or_third_owner shared_pair_min_projection_has_boundary_or_third_owner triple_voronoi_tie_is_trivalent_interior)
open DiskCovering.Geometry.Basic (PerturbationCurve circumcenter cross dot sqNorm unitDisk_iff vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)

open DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryRegularity

noncomputable section

/-- Exactly the known two cells own a boundary switch in general position. -/
theorem boundary_switch_owners
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (h : NormalizedCover centers R) {i j : Fin n} (hij : i ≠ j)
    {p : Point} (hp : sqNorm p = 1)
    (hi : VoronoiCell centers i p) (hj : VoronoiCell centers j p) :
    ∀ k, VoronoiCell centers k p → k = i ∨ k = j := by
  intro k hk
  by_cases hki : k = i
  · exact Or.inl hki
  by_cases hkj : k = j
  · exact Or.inr hkj
  exact False.elim (h.no_boundary_circumcenter i j k hij
    (Ne.symm hkj) (Ne.symm hki)
    ⟨p, hp, le_antisymm (hi.2 j) (hj.2 i),
      le_antisymm (hi.2 k) (hk.2 i)⟩)

/-- A boundary switch in an actual normalized cover below radius 1/2
has an interior three-owner vertex on its shared Voronoi segment. -/
theorem boundary_switch_has_inner_triple
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (h : NormalizedCover centers R) (hR : R < 1/2)
    {i j : Fin n} (hij : i ≠ j) {p : Point}
    (hp : sqNorm p = 1)
    (hi : VoronoiCell centers i p) (hj : VoronoiCell centers j p) :
    ∃ q k, sqNorm q < 1 ∧ k ≠ i ∧ k ≠ j ∧
      VoronoiCell centers i q ∧ VoronoiCell centers j q ∧
      VoronoiCell centers k q := by
  have hcentersUnit : ∀ k, inUnitDisk (centers k) := by
    intro k
    apply (unitDisk_iff (centers k)).mpr
    nlinarith [h.radial_wall k, sq_nonneg R]
  have howners := boundary_switch_owners h hij hp hi hj
  obtain ⟨q, _, _, _, qMinus, qPlus, a, _, _, _, hminus, hplus,
    hminusI, hminusJ, hplusI, hplusJ, _, _, _⟩ :=
    boundary_pair_tie_lies_on_nontrivial_shared_edge centers h.distinct
      hcentersUnit hij hp hi hj howners
  obtain ⟨pmin, pmax, hminI, hminJ, hmaxI, hmaxJ, hext⟩ :=
    shared_pair_cell_projection_extrema centers ⟨p, hi, hj⟩
  have hstrict : dot (pairNormal (centers i) (centers j)) pmin <
      dot (pairNormal (centers i) (centers j)) pmax := by
    have hlow := (hext qMinus hminusI hminusJ).1
    have hhigh := (hext qPlus hplusI hplusJ).2
    linarith
  have hne : pmin ≠ pmax := by
    intro heq
    rw [heq] at hstrict
    exact (lt_irrefl _ hstrict)
  have hminCase := shared_pair_min_projection_has_boundary_or_third_owner
    centers h.distinct hij hminI hminJ (fun x hxi hxj => (hext x hxi hxj).1)
  have hmaxCase := shared_pair_max_projection_has_boundary_or_third_owner
    centers h.distinct hij hmaxI hmaxJ (fun x hxi hxj => (hext x hxi hxj).2)
  have make {z : Point} {k : Fin n}
      (hzi : VoronoiCell centers i z) (hzj : VoronoiCell centers j z)
      (hki : k ≠ i) (hkj : k ≠ j) (hzk : VoronoiCell centers k z) :
      ∃ q k, sqNorm q < 1 ∧ k ≠ i ∧ k ≠ j ∧
        VoronoiCell centers i q ∧ VoronoiCell centers j q ∧
        VoronoiCell centers k q := by
    have hinterior := triple_voronoi_tie_is_trivalent_interior centers
      h.no_three_collinear h.no_four_cocircular h.no_boundary_circumcenter
      hij (Ne.symm hkj) (Ne.symm hki) hzi hzj hzk
    exact ⟨z, k, hinterior.1, hki, hkj, hzi, hzj, hzk⟩
  rcases hminCase with hminBoundary | ⟨k, hki, hkj, hk⟩
  · rcases hmaxCase with hmaxBoundary | ⟨k, hki, hkj, hk⟩
    · exact False.elim (hne (boundary_pair_contact_unique h hR hij
        hminBoundary hmaxBoundary hminI hminJ hmaxI hmaxJ))
    · exact make hmaxI hmaxJ hki hkj hk
  · exact make hminI hminJ hki hkj hk

/-- A geometric condition on the input disks for the wheel argument. No point
lies in three distinct disks whose indices all differ from the selected
central index. -/
def NoTripleAwayFrom {n : ℕ} (centers : Fin n → Point) (R : ℝ)
    (central : Fin n) : Prop :=
  ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    i ≠ central → j ≠ central → k ≠ central → ∀ p : Point,
      ¬ (sqDist p (centers i) ≤ R^2 ∧ sqDist p (centers j) ≤ R^2 ∧
        sqDist p (centers k) ≤ R^2)

/-- The weaker and sufficient wheel condition: three distinct noncentral
clipped Voronoi cells have no common point. Physical disk intersections
that are hidden by a closer central site are irrelevant to this predicate. -/
def NoVoronoiTripleAwayFrom {n : ℕ} (centers : Fin n → Point)
    (central : Fin n) : Prop :=
  ∀ i j k, i≠j → j≠k → i≠k →
    i≠central → j≠central → k≠central → ∀ p : Point,
      ¬ (VoronoiCell centers i p ∧ VoronoiCell centers j p ∧ VoronoiCell centers k p)

/-- The unique bridge from the stronger physical capacity obstruction to
the actual-cell condition used throughout the wheel geometry. -/
theorem no_voronoi_triple_of_no_physical
    {n : ℕ} {centers : Fin n → Point} {R : ℝ} {central : Fin n}
    (hcover : covers n centers R) (hphysical : NoTripleAwayFrom centers R central) :
    NoVoronoiTripleAwayFrom centers central := by
  intro i j k hij hjk hik hic hjc hkc p hp
  exact hphysical i j k hij hjk hik hic hjc hkc p
    ⟨cell_distance_le hcover hp.1,cell_distance_le hcover hp.2.1,
      cell_distance_le hcover hp.2.2⟩

/-- A genuine outer boundary switch in the no-outer-triple branch has one
and only one common Voronoi point with the central cell.  Existence is the
preceding segment-extremum extraction; uniqueness is the noncollinear
three-center circumcenter theorem. -/
theorem boundary_switch_has_unique_central_vertex
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (h : NormalizedCover centers R) (hR : R < 1/2)
    (central : Fin n) (hnoTriple : NoVoronoiTripleAwayFrom centers central)
    {i j : Fin n} (hij : i ≠ j) (hiCentral : i ≠ central) (hjCentral : j ≠ central)
    {p : Point} (hp : sqNorm p = 1)
    (hi : VoronoiCell centers i p) (hj : VoronoiCell centers j p) :
    ∃! q, VoronoiCell centers central q ∧
      VoronoiCell centers i q ∧ VoronoiCell centers j q := by
  obtain ⟨q, k, _, hki, hkj, hqi, hqj, hqk⟩ :=
    boundary_switch_has_inner_triple h hR hij hp hi hj
  have hkCentral : k = central := by
    by_contra hk
    exact hnoTriple i j k hij (Ne.symm hkj) (Ne.symm hki)
      hiCentral hjCentral hk q ⟨hqi,hqj,hqk⟩
  have hqc : VoronoiCell centers central q := by simpa [hkCentral] using hqk
  have harea : cross (vsub (centers i) (centers central))
      (vsub (centers j) (centers central)) ≠ 0 :=
    h.no_three_collinear central i j (Ne.symm hiCentral) hij (Ne.symm hjCentral)
  have hqEquidistant : sqDist q (centers central) = sqDist q (centers i) ∧
      sqDist q (centers central) = sqDist q (centers j) :=
    ⟨le_antisymm (hqc.2 i) (hqi.2 central),
      le_antisymm (hqc.2 j) (hqj.2 central)⟩
  refine ⟨q, ⟨hqc, hqi, hqj⟩, ?_⟩
  intro x hx
  exact Basic.PerturbationCurve.equidistant_center_unique harea
    ⟨le_antisymm (hx.1.2 i) (hx.2.1.2 central),
      le_antisymm (hx.1.2 j) (hx.2.2.2 central)⟩ hqEquidistant

/-- An actual smaller-radius cover gives strict target-radius rods at
every Voronoi point, including all extracted central vertices. -/
theorem cell_distance_lt_of_smaller_cover
    {n : ℕ} {centers : Fin n → Point} {σ R : ℝ}
    (hcover : covers n centers σ) (hσR : σ < R)
    {i : Fin n} {p : Point} (hp : VoronoiCell centers i p) :
    sqDist p (centers i) < R^2 := by
  have hprod : 0 < (R-σ) * (R+σ) :=
    mul_pos (sub_pos.mpr hσR) (by linarith [hcover.1])
  have hdist := cell_distance_le hcover hp
  nlinarith

/-- Coordinate binding for the newly extracted central vertex.  The point
is the circumcenter of the same three actual center labels. -/
theorem central_vertex_eq_circumcenter
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (h : NormalizedCover centers R)
    {central i j : Fin n} (hci : central ≠ i) (hij : i ≠ j) (hcj : central ≠ j)
    {q : Point} (hqc : VoronoiCell centers central q)
    (hqi : VoronoiCell centers i q) (hqj : VoronoiCell centers j q) :
    q = circumcenter (centers central) (centers i) (centers j) := by
  have harea : cross (vsub (centers i) (centers central))
      (vsub (centers j) (centers central)) ≠ 0 :=
    h.no_three_collinear central i j hci hij hcj
  exact Basic.PerturbationCurve.equidistant_center_unique harea
    ⟨le_antisymm (hqc.2 i) (hqi.2 central),
      le_antisymm (hqc.2 j) (hqj.2 central)⟩
    (Basic.PerturbationCurve.circum_equidistant _ _ _ harea)

end
end DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
