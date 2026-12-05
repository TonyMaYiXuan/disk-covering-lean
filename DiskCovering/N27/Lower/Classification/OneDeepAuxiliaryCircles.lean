module

public import DiskCovering.N27.Lower.Classification.OneDeepAuxiliaryData
public import DiskCovering.N27.Lower.Classification.OneDeepActualPrices

@[expose] public section

/-! Actual one-deep circle budgets including every auxiliary physical
label, with no restriction on the owner count or shell count. -/
namespace DiskCovering.N27.Classification.ActualCompetitor
open UnitDiskVoronoi TwoLayerBoundaryCount CentralBarrier
open RelativeBoundaryAngle PolarChordDistance OneDeepMass OneDeepGeometry OneDeepTail
open scoped BigOperators
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

theorem oneDeep_site_partition (hdeep : C.blockDeep.card = 1) (j : Fin C.siteCount) :
    j ∈ C.owners ∨ j ∈ C.interfaceShell ∨ j ∈ C.outsideBlock ∨ j = C.originLabel := by
  classical
  by_cases ho : j ∈ C.owners
  · exact Or.inl ho
  have hn : j ∈ C.nonowners := mem_interiorSites.mpr ho
  by_cases hb : j ∈ C.block
  · rcases C.oneDeep_block_member hdeep hb with hs | hd
    · exact Or.inr (Or.inl hs)
    · exact Or.inr (Or.inr (Or.inr hd))
  · exact Or.inr (Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hn, hb⟩)))

theorem owner_shell_auxiliary_disjoint :
    Disjoint (C.owners ∪ C.interfaceShell) C.outsideBlock := by
  classical
  apply Finset.disjoint_left.mpr
  intro j hj ha
  have ha' := Finset.mem_sdiff.mp ha
  rcases Finset.mem_union.mp hj with ho | hs
  · exact mem_interiorSites.mp ha'.1 ho
  · exact ha'.2 (Finset.mem_inter.mp hs).1

theorem auxiliary_length_pos {j : Fin C.siteCount} (hj : j ∈ C.outsideBlock) :
    0 < length (C.centers j) :=
  lt_of_le_of_lt C.radius_nonneg (C.shell_farther_than_radius j (C.outsideBlock_is_shell hj))

theorem oneDeep_circle_covered (hdeep : C.blockDeep.card = 1)
    {r : ℝ} (hr : upperRadius + OneDeepGeometry.eccentricityBound < r) (hr1 : r ≤ 1)
    (θ : ℝ) : ∃ j ∈ C.owners ∪ C.interfaceShell ∪ C.outsideBlock,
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
  rcases C.oneDeep_site_partition hdeep j with ho | hs | ha | hd
  · exact ⟨j, Finset.mem_union_left _ (Finset.mem_union_left _ ho), hj.trans hrad⟩
  · exact ⟨j, Finset.mem_union_left _ (Finset.mem_union_right _ hs), hj.trans hrad⟩
  · exact ⟨j, Finset.mem_union_right _ ha, hj.trans hrad⟩
  · rw [hd] at hj
    have hnear := length_le_radius_of_sqDist_le C.radius_nonneg hj
    have ht := length_vsub_triangle (vsmul r (unitPoint θ)) (C.centers C.originLabel) (0, 0)
    rw [length_vsub_zero, length_vsub_zero] at ht
    have hlen : length (vsmul r (unitPoint θ)) = r := by
      nlinarith [length_sq (vsmul r (unitPoint θ)), length_nonneg (vsmul r (unitPoint θ))]
    rw [hlen] at ht
    exfalso
    linarith [C.oneDeep_eccentricity hdeep, C.below_upper]

theorem oneDeep_circle_budget_auxiliary (hdeep : C.blockDeep.card = 1)
    {r : ℝ} (hr : 1 + OneDeepMass.eccentricity < r) (hr1 : r ≤ 17 / 5) :
    Real.pi ≤ (∑ o : Fin C.owners.card, beta r (C.priceOwnerRadius o)) +
      (∑ i : Fin C.boundaryCycleOfBlock.length, beta r (C.priceShellRadius i)) +
        ∑ j ∈ C.outsideBlock, beta r (length (C.scaledSite j)) := by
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
  have hpositive (j : Fin C.siteCount) (hj : j ∈ C.owners ∪ C.interfaceShell ∪ C.outsideBlock) :
      0 < length (C.centers j) := by
    rcases Finset.mem_union.mp hj with hos | ha
    · exact C.owner_or_shell_length_pos hos
    · exact C.auxiliary_length_pos ha
  have hbudget := FiniteIntervalCover.pi_le_sum_of_circle_cover
    (C.owners ∪ C.interfaceShell ∪ C.outsideBlock) (fun j => DiskRayCone.phase (C.centers j))
    (fun j => circleHalfCapacity (upperRadius * r) (length (C.centers j)))
    (fun j hj => ⟨(DiskRayCone.phase_mem _).1, (DiskRayCone.phase_mem _).2.le⟩)
    (fun j hj => ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩)
    (by
      intro θ hθ0 hθ1
      obtain ⟨j, hj, hd⟩ := C.oneDeep_circle_covered hdeep hUr hU1 θ
      have hp := hpositive j hj
      have hnorm : sqNorm (vsmul (upperRadius * r) (unitPoint θ)) = (upperRadius * r) ^ 2 := by
        rw [sqNorm_scale, unitPoint_sqNorm, mul_one]
      have ha := circleHalfCapacity_of_disk hU0 hp hnorm hd
      obtain ⟨z, hz⟩ := SupportPrices.integer_cap_of_ray hp
        (DiskRayCone.phase_rep _ hp) hU0 rfl ha
      exact ⟨j, hj, z, hz⟩)
  rw [Finset.sum_union C.owner_shell_auxiliary_disjoint,
    Finset.sum_union C.owners_shell_disjoint] at hbudget
  have howners := C.owner_sum_enumeration (fun j => beta r (length (C.scaledSite j)))
  have hshell := C.cycle_shell_sum (fun j => beta r (length (C.scaledSite j)))
  have hbudget' : Real.pi ≤
      (∑ j ∈ C.owners, beta r (length (C.scaledSite j))) +
      (∑ j ∈ C.interfaceShell, beta r (length (C.scaledSite j))) +
        ∑ j ∈ C.outsideBlock, beta r (length (C.scaledSite j)) := by
    simpa only [scaledSite, length_scaled, beta_scale] using hbudget
  rw [← howners, ← hshell] at hbudget'
  simpa only [scaledSite, length_scaled, ownerRadial, priceOwnerRadius,
    priceShellRadius] using hbudget'

theorem auxiliary_price_bound (row : Fin 10) :
    (∑ j ∈ C.outsideBlock, OneDeepPriceChecker.radialValue (OneDeepRows.rows row).radial
      (length (C.scaledSite j))) ≤
      (C.outsideBlock.card : ℝ) * (OneDeepRows.rows row).outerLimit := by
  calc
    _ ≤ ∑ _j ∈ C.outsideBlock, ((OneDeepRows.rows row).outerLimit : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      apply OneDeepAuxiliaryData.price row
      rw [scaledSite, length_scaled]
      exact div_pos (C.auxiliary_length_pos hj) upperRadius_pos
    _ = _ := by simp

end
end DiskCovering.N27.Classification.ActualCompetitor
