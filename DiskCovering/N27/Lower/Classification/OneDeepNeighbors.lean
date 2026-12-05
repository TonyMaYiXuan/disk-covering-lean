module

public import DiskCovering.N27.Lower.Classification.OneDeepMass
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNeighborCircle
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink

@[expose] public section

/-! The complete actual neighbor set of the unique deep label.  Its
enlarged disks already cover the deep test circle.  All incident faces
and their single physical labels are retained in the genuine cyclic link.
This module is independent of the owner count, shell length, attachments,
and of any proposed finite central graph. -/
namespace DiskCovering.N27.Classification.ActualCompetitor
open UnitDiskVoronoi TwoLayerBoundaryCount CentralBarrier
open OneDeepMass HarmonicCircleMass RelativeBoundaryAngle PolarChordDistance
open VoronoiInteriorLink
open scoped BigOperators Classical
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

def deepNeighbors : Finset (Fin C.siteCount) :=
  InteriorVoronoiDegree.neighbors C.centers C.originLabel

theorem mem_deepNeighbors (j : Fin C.siteCount) :
    j ∈ C.deepNeighbors ↔ VoronoiAdjacent C.centers C.originLabel j :=
  InteriorVoronoiDegree.mem_neighbors

theorem originLabel_nonowner : C.originLabel ∉ C.owners :=
  mem_interiorSites.mp ((Finset.mem_sdiff.mp C.originLabel_deep).1)

theorem oneDeep_neighbor_mem_shell (hdeep : C.blockDeep.card = 1)
    {j : Fin C.siteCount} (hj : j ∈ C.deepNeighbors) : j ∈ C.interfaceShell := by
  have hadj := (C.mem_deepNeighbors j).mp hj
  have hblock : j ∈ C.block := C.cutData.deep_neighbors C.originLabel
    C.originLabel_mem_block (Finset.mem_sdiff.mp C.originLabel_deep).2 j hadj
  rcases C.oneDeep_block_member hdeep hblock with hs | he
  · exact hs
  · exact False.elim (hadj.1 he.symm)

theorem oneDeep_neighbors_subset_shell (hdeep : C.blockDeep.card = 1) :
    C.deepNeighbors ⊆ C.interfaceShell := fun _ hj => C.oneDeep_neighbor_mem_shell hdeep hj

theorem deepNeighbors_card_ge_four : 4 ≤ C.deepNeighbors.card :=
  InteriorVoronoiDegree.interior_degree_at_least_four C.prepared.normalizedCover
    C.prepared.private_points C.originLabel C.originLabel_nonowner

theorem oneDeep_neighborCircle_covered (_hdeep : C.blockDeep.card = 1)
    {p : Point} (hp : sqDist p (C.centers C.originLabel) = upperRadius ^ 2) :
    ∃ j ∈ C.deepNeighbors, sqDist p (C.centers j) ≤ upperRadius ^ 2 := by
  obtain ⟨j, hj, hd⟩ := VoronoiNeighborCircle.circle_covered_by_neighbors
    C.prepared.cover C.radius_nonneg C.below_upper C.prepared.general_position.injective
    (i := C.originLabel) (by
      apply (unitDisk_iff _).mpr
      have h := C.prepared.radial_wall C.originLabel
      nlinarith [sq_nonneg C.coveringRadius]) C.originLabel_nonowner hp
  exact ⟨j, (C.mem_deepNeighbors j).mpr hj, hd⟩

theorem scaledNeighborCircle_covered (hdeep : C.blockDeep.card = 1) (θ : ℝ) :
    ∃ j ∈ C.deepNeighbors,
      sqDist (unitPoint θ) (vsub (C.scaledSite j) C.scaledDeep) ≤ 1 := by
  let p := vadd (C.centers C.originLabel) (vsmul upperRadius (unitPoint θ))
  have hp : sqDist p (C.centers C.originLabel) = upperRadius ^ 2 := by
    have hn := unitPoint_sqNorm θ
    dsimp [p, sqDist, vadd, vsmul, sqNorm] at *
    nlinarith only [congrArg (fun a : ℝ => upperRadius ^ 2 * a) hn]
  obtain ⟨j, hj, hd⟩ := C.oneDeep_neighborCircle_covered hdeep hp
  have he : sqDist (unitPoint θ) (vsub (C.scaledSite j) C.scaledDeep) =
      sqDist p (C.centers j) / upperRadius ^ 2 := by
    dsimp [scaledSite, scaledDeep, scaled, p, sqDist, vsub, vadd, vsmul]
    field_simp [upperRadius_pos.ne']
    ring
  refine ⟨j, hj, ?_⟩
  rw [he]
  exact (div_le_one (sq_pos_of_pos upperRadius_pos)).2 hd

/-- The actual neighbors alone pay the complete positive-density circle.
Every nonneighbor shell retains all its other responsibilities. -/
theorem oneDeep_neighborMass_budget (hdeep : C.blockDeep.card = 1)
    (b c h : ℝ) (hc : 0 < c) (hh : 0 ≤ h)
    (hX : sqNorm C.scaledDeep ≤ h ^ 2) (hpositive : 0 ≤ densityMinimum b c h) :
    Real.pi ≤ ∑ j ∈ C.deepNeighbors, C.starMass b c j := by
  have hbudget := WeightedCircularCaps.pi_le_sum_halfMass C.deepNeighbors
    C.starPhase C.starHalfAngle (primitive b c C.scaledDeep)
    (primitive_monotone hc hh hX hpositive) (primitive_period b c C.scaledDeep)
    (by
      intro j hj
      exact ⟨(DiskRayCone.phase_mem _).1, (DiskRayCone.phase_mem _).2.le⟩)
    (by
      intro j hj
      exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩)
    (by
      intro θ hθ0 hθ1
      obtain ⟨j, hj, hcover⟩ := C.scaledNeighborCircle_covered hdeep θ
      have hfar := C.scaledShell_deep_distance_pos hdeep (C.oneDeep_neighbor_mem_shell hdeep hj)
      have hangle := covered_unit_angle hfar hcover
      obtain ⟨z, hz⟩ := SupportPrices.integer_cap_of_ray hfar
        (DiskRayCone.phase_rep _ hfar) (show (0 : ℝ) < 1 by norm_num)
        (show unitPoint θ = vsmul 1 (unitPoint θ) by apply Prod.ext <;> simp [vsmul])
        hangle
      exact ⟨j, hj, z, hz⟩)
  calc
    Real.pi ≤ _ := hbudget
    _ = _ := Finset.sum_congr rfl (fun j hj =>
      (C.starMass_eq_halfMass hdeep b c (C.oneDeep_neighbor_mem_shell hdeep hj)).symm)

/-- The complete actual cyclic star, with no proposed order or selected
triangulation supplied as an input.  The extra assertion puts every one
of its original neighbors on the autonomous shell. -/
theorem oneDeep_ordered_link (hdeep : C.blockDeep.card = 1) :
    ∃ xs : List (Neighbor C.centers C.originLabel), xs.Nodup ∧ 4 ≤ xs.length ∧
      (∀ x, x ∈ xs) ∧
      (∀ x ∈ xs, x.val ∈ C.interfaceShell) ∧
      (∀ x y, (activeLink C.centers C.originLabel).Adj x y ↔
        s(x,y) ∈ (FiniteLinkOrder.cyclePairs xs).map (fun ab => s(ab.1,ab.2))) ∧
      (Finset.univ.filter (fun f : C.Face => C.originLabel ∈ f.val)).image Subtype.val =
        ((FiniteLinkOrder.cyclePairs xs).map
          (fun ab => ({C.originLabel,ab.1.val,ab.2.val} : Finset (Fin C.siteCount)))).toFinset := by
  obtain ⟨xs, hnodup, hthree, hcomplete, hedges, hfaces⟩ :=
    exists_ordered_internal_link C.prepared.normalizedCover C.originLabel_nonowner
  have himage : xs.toFinset.image Subtype.val = C.deepNeighbors := by
    ext j
    constructor
    · intro hj
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
      exact (C.mem_deepNeighbors x.val).mpr x.property
    · intro hj
      let x : Neighbor C.centers C.originLabel := ⟨j, (C.mem_deepNeighbors j).mp hj⟩
      exact Finset.mem_image.mpr ⟨x, List.mem_toFinset.mpr (hcomplete x), rfl⟩
  have hlength : xs.length = C.deepNeighbors.card := by
    rw [← himage, Finset.card_image_of_injective _ Subtype.val_injective,
      List.toFinset_card_of_nodup hnodup]
  refine ⟨xs, hnodup, ?_, hcomplete, ?_, hedges, hfaces⟩
  · rw [hlength]
    exact C.deepNeighbors_card_ge_four
  · intro x hx
    exact C.oneDeep_neighbor_mem_shell hdeep ((C.mem_deepNeighbors x.val).mpr x.property)


end
end DiskCovering.N27.Classification.ActualCompetitor
