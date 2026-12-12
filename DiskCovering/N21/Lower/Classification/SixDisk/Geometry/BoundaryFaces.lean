module

public import DiskCovering.N21.Lower.Classification.SixDisk.Geometry.Preparation
public import DiskCovering.Geometry.Radial.RadialBoundaryVertices
public import DiskCovering.Geometry.Radial.RadialCycleNeighbors
public import DiskCovering.Geometry.Radial.BoundaryFaceIncidence

@[expose] public section

/-!
Actual boundary-to-face transport for six disks.  The target threshold is above
one half, so the sub-half boundary-switch theorem is not applicable.  The
same geometric argument only needs the already proved one-fifth-turn bound.
No cyclic order or face classification is assumed in the first theorem.
-/

namespace DiskCovering.N21.Lower.Classification.SixDisk.Geometry
open DiskCovering.Geometry.Basic (dot sqNorm unitDisk_iff)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell unitBoundaryCells)
open DiskCovering.Geometry.Circle (CircularCap)

open DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryArc
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryRegularity
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.BoundaryFaceIncidence

noncomputable section

private theorem two_cells_not_same_short_arc
    {centers : Fin 6 → Point}
    (h : NormalizedCover centers threshold) {i j : Fin 6} (hij : i ≠ j)
    {u v : ℝ} (huv : u < v) (hspan : v-u ≤ 1/2)
    (hiu : VoronoiCell centers i (boundaryPoint u))
    (hju : VoronoiCell centers j (boundaryPoint u))
    (hiv : VoronoiCell centers i (boundaryPoint v))
    (hjv : VoronoiCell centers j (boundaryPoint v)) : False := by
  let w := (u+v)/2
  have huw : u < w := by dsimp [w]; linarith
  have hwv : w < v := by dsimp [w]; linarith
  have hcap : CircularCap (boundaryPoint u) (boundaryPoint v) (boundaryPoint w) :=
    boundaryPoint_short_arc_cap huw.le hwv.le hspan
  have hiw := h.no_return i (boundaryPoint_sqNorm u) (boundaryPoint_sqNorm v)
    hiu hiv hcap
  have hjw := h.no_return j (boundaryPoint_sqNorm u) (boundaryPoint_sqNorm v)
    hju hjv hcap
  exact boundary_contact_pair_at_most_two centers (h.distinct.ne hij)
    (boundaryPoint_sqNorm u) (boundaryPoint_sqNorm v) (boundaryPoint_sqNorm w)
    (boundaryPoint_ne_of_lt_of_lt_one huv (by linarith))
    (boundaryPoint_ne_of_lt_of_lt_one huw (by dsimp [w]; linarith))
    (Ne.symm (boundaryPoint_ne_of_lt_of_lt_one hwv (by dsimp [w]; linarith)))
    hiu hju hiv hjv hiw hjw

/-- Distinct actual cells have at most one common unit-boundary point at the
six-disk target threshold; no `threshold < 1/2` premise is used. -/
theorem boundary_pair_contact_unique
    {centers : Fin 6 → Point}
    (h : NormalizedCover centers threshold) {i j : Fin 6} (hij : i ≠ j)
    {p q : Point} (hp : sqNorm p = 1) (hq : sqNorm q = 1)
    (hip : VoronoiCell centers i p) (hjp : VoronoiCell centers j p)
    (hiq : VoronoiCell centers i q) (hjq : VoronoiCell centers j q) : p = q := by
  classical
  have hi : i ∈ unitBoundaryCells centers := by
    simp only [unitBoundaryCells, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨p, hp, hip⟩
  obtain ⟨anchor, lo, upper, _, _, _, hspan, _, hrep⟩ :=
    single_positive_boundary_arc h (by norm_num) (by norm_num)
      radius_lt_sin_pi_div_five i hi
  obtain ⟨u, hu, hup⟩ := hrep p hp hip
  obtain ⟨v, hv, hvq⟩ := hrep q hq hiq
  have hiu : VoronoiCell centers i (boundaryPoint u) := by rw [hup]; exact hip
  have hju : VoronoiCell centers j (boundaryPoint u) := by rw [hup]; exact hjp
  have hiv : VoronoiCell centers i (boundaryPoint v) := by rw [hvq]; exact hiq
  have hjv : VoronoiCell centers j (boundaryPoint v) := by rw [hvq]; exact hjq
  by_cases huv : u < v
  · exact False.elim (two_cells_not_same_short_arc h hij huv
      (by linarith [hu.1, hv.2]) hiu hju hiv hjv)
  by_cases hvu : v < u
  · exact False.elim (two_cells_not_same_short_arc h hij hvu
      (by linarith [hv.1, hu.2]) hiv hjv hiu hju)
  have heq : u = v := le_antisymm (le_of_not_gt hvu) (le_of_not_gt huv)
  exact hup.symm.trans ((congrArg boundaryPoint heq).trans hvq)

/-- Every genuine two-cell boundary switch has an interior point belonging
to the same two cells and a third distinct cell. -/
theorem boundary_switch_has_inner_triple
    {centers : Fin 6 → Point}
    (h : NormalizedCover centers threshold)
    {i j : Fin 6} (hij : i ≠ j) {p : Point} (hp : sqNorm p = 1)
    (hi : VoronoiCell centers i p) (hj : VoronoiCell centers j p) :
    ∃ q k, sqNorm q < 1 ∧ k ≠ i ∧ k ≠ j ∧
      VoronoiCell centers i q ∧ VoronoiCell centers j q ∧
      VoronoiCell centers k q := by
  have hcentersUnit : ∀ k, inUnitDisk (centers k) := by
    intro k
    apply (unitDisk_iff (centers k)).mpr
    nlinarith [h.radial_wall k, sq_nonneg threshold]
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
  have make {z : Point} {k : Fin 6}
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
    · exact False.elim (hne (boundary_pair_contact_unique h hij
        hminBoundary hmaxBoundary hminI hminJ hmaxI hmaxJ))
    · exact make hmaxI hmaxJ hki hkj hk
  · exact make hminI hminJ hki hkj hk

/-- Conditional only on an actual boundary cycle and a strict cover, each
cyclic adjacent pair has a real interior three-cell witness; its distances
to all three actual centers are strictly below the target threshold. -/
theorem cycle_edge_has_strict_face
    {centers : Fin 6 → Point} {σ : ℝ}
    (h : NormalizedCover centers threshold) (hcover : covers 6 centers σ)
    (hσ : σ < threshold) (C : BoundaryCycle centers) (hcount : 2 ≤ C.count)
    (i : Fin C.count) :
    ∃ q k, sqNorm q < 1 ∧ k ≠ C.owner i ∧ k ≠ C.owner (C.next i) ∧
      VoronoiCell centers (C.owner i) q ∧
      VoronoiCell centers (C.owner (C.next i)) q ∧ VoronoiCell centers k q ∧
      sqDist q (centers (C.owner i)) < threshold ^ 2 ∧
      sqDist q (centers (C.owner (C.next i))) < threshold ^ 2 ∧
      sqDist q (centers k) < threshold ^ 2 := by
  obtain ⟨q, k, hq, hki, hkj, hqi, hqj, hqk⟩ :=
    boundary_switch_has_inner_triple h (C.neighbor_labels_ne hcount i)
      (C.switch_unit i) (C.switch_cells i).1 (C.switch_cells i).2
  exact ⟨q, k, hq, hki, hkj, hqi, hqj, hqk,
    cell_distance_lt_of_smaller_cover hcover hσ hqi,
    cell_distance_lt_of_smaller_cover hcover hσ hqj,
    cell_distance_lt_of_smaller_cover hcover hσ hqk⟩

/-- Every actual cyclic boundary edge belongs to exactly one member of the
complete family of actual three-cell faces.  In particular, an abstract
triangulation or a chosen face list is not used as a premise. -/
theorem cycle_edge_has_unique_actual_face
    {centers : Fin 6 → Point}
    (h : NormalizedCover centers threshold) (C : BoundaryCycle centers)
    (hcount : 2 ≤ C.count) (i : Fin C.count) :
    ∃! f : VoronoiFace centers,
      C.owner i ∈ f.val ∧ C.owner (C.next i) ∈ f.val := by
  have hij := C.neighbor_labels_ne hcount i
  obtain ⟨q, k, hq, hki, hkj, hqi, hqj, hqk⟩ :=
    boundary_switch_has_inner_triple h hij (C.switch_unit i)
      (C.switch_cells i).1 (C.switch_cells i).2
  obtain ⟨f, hf, _⟩ := triple_voronoi_tie_mem_faces centers h.no_three_collinear
    hij (Ne.symm hkj) (Ne.symm hki) hqi hqj hqk
  have hfi : C.owner i ∈ f.val := by rw [hf]; simp
  have hfj : C.owner (C.next i) ∈ f.val := by rw [hf]; simp
  refine ⟨f, ⟨hfi, hfj⟩, ?_⟩
  intro g hg
  exact boundary_pair_face_unique h hij (C.switch_unit i)
    (C.switch_cells i).1 (C.switch_cells i).2 g f hg.1 hg.2 hfi hfj

end
end DiskCovering.N21.Lower.Classification.SixDisk.Geometry
