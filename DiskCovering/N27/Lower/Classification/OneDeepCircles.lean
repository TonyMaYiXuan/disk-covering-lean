module

public import DiskCovering.N27.Lower.Classification.EighteenSupportDomain

@[expose] public section

/-! Concentric test-circle budgets on the original covering disks. -/
namespace DiskCovering.N27.Classification.OneDeepMass
open OneDeepTail
noncomputable section

def beta (radius centerRadius : ℝ) : ℝ :=
  Real.arccos ((radius ^ 2 + centerRadius ^ 2 - 1) / (2 * radius * centerRadius))

theorem beta_scale (radius centerRadius : ℝ) :
    beta radius (centerRadius / upperRadius) =
      circleHalfCapacity (upperRadius * radius) centerRadius := by
  unfold beta circleHalfCapacity circleCos
  by_cases hr : radius = 0
  · simp [hr]
  by_cases ht : centerRadius = 0
  · simp [ht]
  congr 1
  field_simp [upperRadius_pos.ne', hr, ht]

theorem footprint_eq_beta (d : ℝ) :
    SupportPrices.footprint d = beta outerRadius (d / upperRadius) := by
  rw [beta_scale]
  have he : upperRadius * outerRadius = 1 := by
    unfold outerRadius
    field_simp [upperRadius_pos.ne']
  rw [he]
  unfold SupportPrices.footprint SupportPrices.footprintCos circleHalfCapacity circleCos
  congr 1
  simp only [one_pow, mul_one, mul_one]
  congr 1
  ring

end
end DiskCovering.N27.Classification.OneDeepMass

namespace DiskCovering.N27.Classification.ActualCompetitor
open UnitDiskVoronoi TwoLayerBoundaryCount RelativeBoundaryAngle PolarChordDistance
open OneDeepMass OneDeepGeometry OneDeepTail
open scoped BigOperators
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

theorem eighteen_site_partition (hB : C.owners.card = 18) (j : Fin C.siteCount) :
    j ∈ C.owners ∨ j ∈ C.interfaceShell ∨ j = C.originLabel := by
  classical
  by_cases ho : j ∈ C.owners
  · exact Or.inl ho
  · have hn : j ∈ C.nonowners := mem_interiorSites.mpr ho
    have hout : C.outsideBlock = ∅ := Finset.card_eq_zero.mp (C.eighteen_no_auxiliary hB)
    have hblock : j ∈ C.block := by
      by_contra hnot
      have hmem : j ∈ C.outsideBlock := Finset.mem_sdiff.mpr ⟨hn, hnot⟩
      rw [hout] at hmem
      exact Finset.notMem_empty j hmem
    exact Or.inr (C.oneDeep_block_member (C.eighteen_oneDeep hB) hblock)

theorem owners_shell_disjoint : Disjoint C.owners C.interfaceShell := by
  classical
  apply Finset.disjoint_left.mpr
  intro j ho hs
  have hn := C.block_subset_nonowners (Finset.mem_inter.mp hs).1
  exact mem_interiorSites.mp hn ho

theorem owner_or_shell_length_pos {j : Fin C.siteCount}
    (hj : j ∈ C.owners ∪ C.interfaceShell) : 0 < length (C.centers j) := by
  rcases Finset.mem_union.mp hj with ho | hs
  · have h := C.owner_far ho
    linarith [C.below_upper, upperRadius_lt_quarter]
  · have h := C.interfaceShell_radial_lower hs
    linarith [C.below_upper, upperRadius_lt_quarter]

theorem eighteen_circle_covered_by_owner_shell (hB : C.owners.card = 18)
    {r : ℝ} (hr : upperRadius + OneDeepGeometry.eccentricityBound < r) (hr1 : r ≤ 1)
    (θ : ℝ) : ∃ j ∈ C.owners ∪ C.interfaceShell,
      sqDist (vsmul r (unitPoint θ)) (C.centers j) ≤ upperRadius ^ 2 := by
  have hr0 : 0 < r := by linarith [upperRadius_pos, OneDeepGeometry.eccentricityBound_pos]
  have hnorm : sqNorm (vsmul r (unitPoint θ)) = r ^ 2 := by
    rw [sqNorm_scale, unitPoint_sqNorm, mul_one]
  have hunit : inUnitDisk (vsmul r (unitPoint θ)) := by
    dsimp [inUnitDisk]
    rw [show sqDist (vsmul r (unitPoint θ)) (0, 0) = sqNorm (vsmul r (unitPoint θ)) by
      simp [sqDist, sqNorm], hnorm]
    nlinarith
  obtain ⟨j, hj⟩ := C.covers_actual.2 _ hunit
  have hrad : C.coveringRadius ^ 2 ≤ upperRadius ^ 2 := by
    nlinarith [C.radius_nonneg, C.below_upper, upperRadius_pos]
  rcases C.eighteen_site_partition hB j with ho | hs | hroot
  · exact ⟨j, Finset.mem_union_left _ ho, hj.trans hrad⟩
  · exact ⟨j, Finset.mem_union_right _ hs, hj.trans hrad⟩
  · rw [hroot] at hj
    have hnear := length_le_radius_of_sqDist_le C.radius_nonneg hj
    have ht := length_vsub_triangle (vsmul r (unitPoint θ)) (C.centers C.originLabel) (0, 0)
    rw [length_vsub_zero, length_vsub_zero] at ht
    have hlen : length (vsmul r (unitPoint θ)) = r := by
      nlinarith [length_sq (vsmul r (unitPoint θ)), length_nonneg (vsmul r (unitPoint θ))]
    rw [hlen] at ht
    exfalso
    linarith [C.oneDeep_eccentricity (C.eighteen_oneDeep hB), C.below_upper]

/-- Every original test circle is paid by all the actual owners and all
the actual shell labels, each once. -/
theorem eighteen_circle_budget (hB : C.owners.card = 18)
    {r : ℝ} (hr : 1 + OneDeepMass.eccentricity < r) (hr1 : r ≤ 17 / 5) :
    Real.pi ≤ (∑ j ∈ C.owners, beta r (length (C.scaledSite j))) +
      ∑ j ∈ C.interfaceShell, beta r (length (C.scaledSite j)) := by
  classical
  have hr0 : 0 < r := by linarith [OneDeepMass.eccentricity_pos]
  have hU0 : 0 < upperRadius * r := mul_pos upperRadius_pos hr0
  have hUr : upperRadius + OneDeepGeometry.eccentricityBound < upperRadius * r := by
    have h := mul_lt_mul_of_pos_left hr upperRadius_pos
    have he : upperRadius * (1 + OneDeepMass.eccentricity) =
        upperRadius + OneDeepGeometry.eccentricityBound := by
      unfold OneDeepMass.eccentricity OneDeepMass.outerRadius OneDeepGeometry.eccentricityBound
      field_simp [upperRadius_pos.ne']
    rwa [he] at h
  have hU1 : upperRadius * r ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hr1 upperRadius_pos.le
    have hsmall : upperRadius * (17 / 5) ≤ 1 := by norm_num [upperRadius, upperRadiusQ]
    exact h.trans hsmall
  have hbudget := FiniteIntervalCover.pi_le_sum_of_circle_cover
    (C.owners ∪ C.interfaceShell) (fun j => DiskRayCone.phase (C.centers j))
    (fun j => circleHalfCapacity (upperRadius * r) (length (C.centers j)))
    (fun j hj => ⟨(DiskRayCone.phase_mem _).1, (DiskRayCone.phase_mem _).2.le⟩)
    (fun j hj => ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩)
    (by
      intro θ hθ0 hθ1
      obtain ⟨j, hj, hd⟩ := C.eighteen_circle_covered_by_owner_shell hB hUr hU1 θ
      have hpositive := C.owner_or_shell_length_pos hj
      have hnorm : sqNorm (vsmul (upperRadius * r) (unitPoint θ)) = (upperRadius * r) ^ 2 := by
        rw [sqNorm_scale, unitPoint_sqNorm, mul_one]
      have ha := circleHalfCapacity_of_disk hU0 hpositive hnorm hd
      obtain ⟨z, hz⟩ := SupportPrices.integer_cap_of_ray hpositive
        (DiskRayCone.phase_rep _ hpositive) hU0 rfl ha
      exact ⟨j, hj, z, hz⟩)
  rw [Finset.sum_union C.owners_shell_disjoint] at hbudget
  simpa only [scaledSite, length_scaled, beta_scale] using hbudget

theorem owner_sum_enumeration (f : Fin C.siteCount → ℝ) :
    (∑ o : Fin C.owners.card, f (C.ownerEnumeration o)) = ∑ j ∈ C.owners, f j := by
  calc
    _ = ∑ j : C.owners, f j.val := Equiv.sum_comp C.owners.equivFin.symm (fun j => f j.val)
    _ = _ := Finset.sum_attach C.owners f

theorem eighteen_circle_budget_enumerated (hB : C.owners.card = 18)
    {r : ℝ} (hr : 1 + OneDeepMass.eccentricity < r) (hr1 : r ≤ 17 / 5) :
    Real.pi ≤ (∑ o : Fin C.owners.card, beta r (C.ownerRadial o / upperRadius)) +
      ∑ i : Fin C.boundaryCycleOfBlock.length,
        beta r (length (C.scaledSite (C.boundaryCycleOfBlock.vertex i))) := by
  have h := C.eighteen_circle_budget hB hr hr1
  have howners := C.owner_sum_enumeration (fun j => beta r (length (C.scaledSite j)))
  have hshell : (∑ i : Fin C.boundaryCycleOfBlock.length,
      beta r (length (C.scaledSite (C.boundaryCycleOfBlock.vertex i)))) =
        ∑ j ∈ C.interfaceShell, beta r (length (C.scaledSite j)) := by
    rw [C.interfaceShell_eq_cycle_vertices, blockCycleVertices,
      Finset.sum_image (fun i _ j _ he => C.boundaryCycleOfBlock.vertex_injective he)]
  rw [← howners, ← hshell] at h
  simpa only [scaledSite, length_scaled, ownerRadial] using h

theorem outer_beta_budget : Real.pi ≤
    ∑ o : Fin C.owners.card, beta outerRadius (C.ownerRadial o / upperRadius) := by
  rw [← C.ownerHalfAngle_sum]
  apply Finset.sum_le_sum
  intro o ho
  rw [← footprint_eq_beta]
  exact C.ownerHalfAngle_le_footprint o

end
end DiskCovering.N27.Classification.ActualCompetitor
