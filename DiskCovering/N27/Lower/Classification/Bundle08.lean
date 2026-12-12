module

public import DiskCovering.N27.Lower.Classification.OneDeepData.Part00
public import DiskCovering.N27.Lower.Classification.OneDeepData.Part01
public import DiskCovering.N27.Lower.Classification.OneDeepData.Part02
public import DiskCovering.N27.Lower.Classification.OneDeepData.Part03
public import DiskCovering.N27.Lower.Classification.OneDeepPriceTail
public import DiskCovering.N27.Lower.Classification.Bundle07
public import DiskCovering.N27.Lower.Classification.OneDeepAuxiliaryData

@[expose] public section

section
/-! All ten actual complete price forests.  The finite cover and its
same-parameter pointwise theorem are both discharged by actual data. -/
namespace DiskCovering.N27.Lower.Classification.OneDeepForests
open DiskCovering.N27.Root (upperRadiusQ upperRadius_pos upperRadius_lt_quarter upperRadius)
open DiskCovering.N27.Lower.Classification.OneDeepPriceChecker DiskCovering.N27.Lower.Classification.OneDeepRows DiskCovering.Exact.Interval

theorem exists_certificate (i : Fin 10) :
    ∃ c : Certificate, c.check (rows i) = true := by
  fin_cases i
  · exact OneDeepData.Row00.exists_certificate
  · exact OneDeepData.Row01.exists_certificate
  · exact OneDeepData.Row02.exists_certificate
  · exact OneDeepData.Row03.exists_certificate
  · exact OneDeepData.Row04.exists_certificate
  · exact OneDeepData.Row05.exists_certificate
  · exact OneDeepData.Row06.exists_certificate
  · exact OneDeepData.Row07.exists_certificate
  · exact OneDeepData.Row08.exists_certificate
  · exact OneDeepData.Row09.exists_certificate

theorem joint (i : Fin 10) {m : ℕ}
    (hm : m = 1 ∨ (m = 2 ∧ (rows i).doubles ≠ 0))
    {o t s v : ℝ} (ho : Contains ownerBox o) (ht : (shellLower : ℝ) ≤ t)
    (hv : ((rows i).low : ℝ) ≤ v ∧ v ≤ ((rows i).high : ℝ)) (hs : 0 < s)
    (htriangle : |t - s| ≤ v) (hrods : o ≤ t + 2) :
    jointValue (rows i) m o t s v < (limit (rows i) m : ℝ) := by
  obtain ⟨c, hc⟩ := exists_certificate i
  exact c.joint_full hc hm ho ht hv hs htriangle hrods

theorem outer (i : Fin 10) {o : ℝ} (ho : Contains ownerBox o) :
    ownerValue (rows i) o < ((rows i).outerLimit : ℝ) := by
  obtain ⟨c, hc⟩ := exists_certificate i
  exact c.outer_sound hc ho

end DiskCovering.N27.Lower.Classification.OneDeepForests
end

section
/-! The closed price forests applied to the original physical labels.
Every shell endpoint, every common face witness and every owner radius in
this file belongs to the one given actual competitor. -/
namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open DiskCovering.Geometry.Basic (length length_sq length_vsub_swap length_vsub_triangle vsub)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N27.Lower.Classification.OneDeepRows DiskCovering.N27.Lower.Classification.OneDeepPriceData DiskCovering.N27.Lower.Classification.OneDeepPriceChecker DiskCovering.N27.Lower.Classification.OneDeepMass
open DiskCovering.N27.Lower.Classification.SupportAccounting DiskCovering.Geometry.Circle.HarmonicCircleMass DiskCovering.Exact.Interval
open scoped BigOperators
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

def priceOwnerRadius (o : Fin C.owners.card) : ℝ := C.ownerRadial o / DiskCovering.N27.Root.upperRadius
def priceShellRadius (i : Fin C.boundaryCycleOfBlock.length) : ℝ :=
  length (C.scaledSite (C.boundaryCycleOfBlock.vertex i))
def priceStarDistance (j : Fin C.siteCount) : ℝ := length (vsub (C.scaledSite j) C.scaledDeep)
def priceMix (r : Row) (o : Fin C.owners.card) : ℝ :=
  mix r (multiplicity C.cycleSupportOwner o)
def priceOwner (r : Row) (o : Fin C.owners.card) : ℝ := ownerValue r (C.priceOwnerRadius o)
def priceVertex (r : Row) (i : Fin C.boundaryCycleOfBlock.length) : ℝ :=
  radialValue r.radial (C.priceShellRadius i) +
    (r.star : ℝ) * C.starMass r.linear r.quadratic (C.boundaryCycleOfBlock.vertex i)

theorem priceOwnerRadius_mem (o : Fin C.owners.card) :
    Contains ownerBox (C.priceOwnerRadius o) := by
  have ho := C.ownerRadial_mem o
  constructor
  · apply (le_div_iff₀ DiskCovering.N27.Root.upperRadius_pos).2
    have he : (ownerLower : ℝ) * DiskCovering.N27.Root.upperRadius = 1 - DiskCovering.N27.Root.upperRadius := by
      norm_num [ownerLower, DiskCovering.N27.Lower.Classification.OneDeepPriceChecker.outerRadius, DiskCovering.N27.Lower.Classification.OneDeepPriceData.upper,
        DiskCovering.N27.Root.upperRadius, DiskCovering.N27.Root.upperRadiusQ]
    change (ownerLower : ℝ) * DiskCovering.N27.Root.upperRadius ≤ C.ownerRadial o
    simpa only [he] using ho.1
  · apply (div_le_iff₀ DiskCovering.N27.Root.upperRadius_pos).2
    have he : (DiskCovering.N27.Lower.Classification.OneDeepPriceChecker.outerRadius : ℝ) * DiskCovering.N27.Root.upperRadius = 1 := by
      norm_num [DiskCovering.N27.Lower.Classification.OneDeepPriceChecker.outerRadius, DiskCovering.N27.Lower.Classification.OneDeepPriceData.upper,
        DiskCovering.N27.Root.upperRadius, DiskCovering.N27.Root.upperRadiusQ]
    change C.ownerRadial o ≤ (DiskCovering.N27.Lower.Classification.OneDeepPriceChecker.outerRadius : ℝ) * DiskCovering.N27.Root.upperRadius
    simpa only [he] using ho.2

theorem price_common_identity (o : Fin C.owners.card) :
    common (multiplicity C.cycleSupportOwner o) (C.priceOwnerRadius o) =
      C.physicalSupportCharge o := by
  unfold common physicalSupportCharge
  split_ifs with hm
  · unfold priceOwnerRadius singleSupportCapacity DiskCovering.N27.Lower.Classification.SupportPrices.singleCapacity
    congr 1
    have hd := (C.ownerRadial_mem o).1
    have hd0 : C.ownerRadial o - DiskCovering.N27.Root.upperRadius ≠ 0 := by
      have := DiskCovering.N27.Root.upperRadius_lt_quarter
      linarith
    field_simp [DiskCovering.N27.Root.upperRadius_pos.ne', hd0]
  · unfold priceOwnerRadius multipleSupportCapacity DiskCovering.N27.Lower.Classification.SupportPrices.multipleCapacity
    congr 1
    field_simp [DiskCovering.N27.Root.upperRadius_pos.ne']

theorem price_endpoint_identity (o : Fin C.owners.card) (j : Fin C.siteCount) :
    endpoint (C.priceOwnerRadius o) (length (C.scaledSite j)) =
      DiskCovering.N27.Lower.Classification.OneDeepTail.endpointCapacity (C.ownerRadial o - DiskCovering.N27.Root.upperRadius) (length (C.centers j)) := by
  rw [endpoint_scale]
  simp only [priceOwnerRadius, scaledSite, length_scaled]
  have ho : DiskCovering.N27.Root.upperRadius * (C.ownerRadial o / DiskCovering.N27.Root.upperRadius - 1) =
      C.ownerRadial o - DiskCovering.N27.Root.upperRadius := by field_simp [DiskCovering.N27.Root.upperRadius_pos.ne']
  rw [ho]
  congr 1
  field_simp [DiskCovering.N27.Root.upperRadius_pos.ne']

theorem price_star_triangle (j : Fin C.siteCount) :
    |length (C.scaledSite j) - C.priceStarDistance j| ≤ length C.scaledDeep := by
  have h1 := length_vsub_triangle (C.scaledSite j) C.scaledDeep (0, 0)
  have h2 := length_vsub_triangle (C.scaledSite j) (0, 0) C.scaledDeep
  rw [length_vsub_zero, length_vsub_zero] at h1
  rw [length_vsub_zero, length_vsub_swap (0, 0) C.scaledDeep, length_vsub_zero] at h2
  exact abs_le.mpr ⟨by dsimp [priceStarDistance]; linarith,
    by dsimp [priceStarDistance]; linarith⟩

theorem price_two_rods (i : Fin C.boundaryCycleOfBlock.length) (j : Fin C.siteCount)
    (hj : sqDist (C.cycleSupportWitness i) (C.centers j) ≤ C.coveringRadius ^ 2) :
    C.priceOwnerRadius (C.cycleSupportOwner i) ≤ length (C.scaledSite j) + 2 := by
  have hr : C.coveringRadius ^ 2 ≤ DiskCovering.N27.Root.upperRadius ^ 2 := by
    nlinarith [C.radius_nonneg, C.below_upper, DiskCovering.N27.Root.upperRadius_pos]
  have howner := length_le_radius_of_sqDist_le DiskCovering.N27.Root.upperRadius_pos.le
    ((C.cycleSupport_three_rods i).2.2.trans hr)
  have hshell := length_le_radius_of_sqDist_le DiskCovering.N27.Root.upperRadius_pos.le (hj.trans hr)
  have ht1 := length_vsub_triangle
    (C.centers (C.ownerEnumeration (C.cycleSupportOwner i)))
    (C.cycleSupportWitness i) (C.centers j)
  rw [length_vsub_swap (C.centers (C.ownerEnumeration (C.cycleSupportOwner i)))
    (C.cycleSupportWitness i)] at ht1
  have ht2 := length_vsub_triangle
    (C.centers (C.ownerEnumeration (C.cycleSupportOwner i))) (C.centers j) (0, 0)
  rw [length_vsub_zero, length_vsub_zero] at ht2
  unfold priceOwnerRadius
  rw [scaledSite, length_scaled]
  apply (div_le_iff₀ DiskCovering.N27.Root.upperRadius_pos).2
  have he : (length (C.centers j) / DiskCovering.N27.Root.upperRadius + 2) * DiskCovering.N27.Root.upperRadius =
      length (C.centers j) + 2 * DiskCovering.N27.Root.upperRadius := by field_simp [DiskCovering.N27.Root.upperRadius_pos.ne']
  rw [he]
  dsimp [ownerRadial]
  linarith

theorem price_actual_endpoint (hdeep : C.blockDeep.card = 1) (row : Fin 10)
    (hband : length C.scaledDeep ∈ Set.Icc ((rows row).low : ℝ) ((rows row).high : ℝ))
    (i : Fin C.boundaryCycleOfBlock.length) (j : Fin C.siteCount)
    (hj : j ∈ C.interfaceShell)
    (hrod : sqDist (C.cycleSupportWitness i) (C.centers j) ≤ C.coveringRadius ^ 2)
    (hm : multiplicity C.cycleSupportOwner (C.cycleSupportOwner i) = 1 ∨
      (multiplicity C.cycleSupportOwner (C.cycleSupportOwner i) = 2 ∧ (rows row).doubles ≠ 0)) :
    jointValue (rows row) (multiplicity C.cycleSupportOwner (C.cycleSupportOwner i))
      (C.priceOwnerRadius (C.cycleSupportOwner i)) (length (C.scaledSite j))
      (C.priceStarDistance j) (length C.scaledDeep) <
        (limit (rows row) (multiplicity C.cycleSupportOwner (C.cycleSupportOwner i)) : ℝ) := by
  apply DiskCovering.N27.Lower.Classification.OneDeepForests.joint row hm (C.priceOwnerRadius_mem _)
  · rw [shellLower_cast]
    exact C.scaledShell_lower hj
  · exact hband
  · exact C.scaledShell_deep_distance_pos hdeep hj
  · exact C.price_star_triangle j
  · exact C.price_two_rods i j hrod

theorem price_contribution_identity (r : Row) (i : Fin C.boundaryCycleOfBlock.length) :
    DiskCovering.N27.Lower.Classification.HalfIncidenceAccounting.contribution C.cycleSupportOwner
      (finRotate C.boundaryCycleOfBlock.length) (C.priceMix r)
      C.physicalSupportCharge (C.priceOwner r) C.endpointHalfCharge (C.priceVertex r) i =
    (jointValue r (multiplicity C.cycleSupportOwner (C.cycleSupportOwner i))
      (C.priceOwnerRadius (C.cycleSupportOwner i)) (C.priceShellRadius i)
      (C.priceStarDistance (C.boundaryCycleOfBlock.vertex i)) (length C.scaledDeep) +
      jointValue r (multiplicity C.cycleSupportOwner (C.cycleSupportOwner i))
        (C.priceOwnerRadius (C.cycleSupportOwner i))
        (C.priceShellRadius (finRotate C.boundaryCycleOfBlock.length i))
        (C.priceStarDistance (C.boundaryCycleOfBlock.vertex
          (finRotate C.boundaryCycleOfBlock.length i))) (length C.scaledDeep)) / 2 := by
  unfold jointValue
  rw [C.price_common_identity]
  simp only [priceShellRadius, C.price_endpoint_identity]
  simp only [DiskCovering.N27.Lower.Classification.HalfIncidenceAccounting.contribution, priceMix, priceOwner,
    priceVertex, endpointHalfCharge, starMass, priceShellRadius, priceStarDistance, length_sq]
  ring

theorem oneDeep_actual_contribution (hdeep : C.blockDeep.card = 1) (row : Fin 10)
    (hband : length C.scaledDeep ∈ Set.Icc ((rows row).low : ℝ) ((rows row).high : ℝ))
    (hm : ∀ o ∈ used C.cycleSupportOwner,
      multiplicity C.cycleSupportOwner o = 1 ∨
        (multiplicity C.cycleSupportOwner o = 2 ∧ (rows row).doubles ≠ 0))
    (i : Fin C.boundaryCycleOfBlock.length) :
    DiskCovering.N27.Lower.Classification.HalfIncidenceAccounting.contribution C.cycleSupportOwner
      (finRotate C.boundaryCycleOfBlock.length) (C.priceMix (rows row))
      C.physicalSupportCharge (C.priceOwner (rows row)) C.endpointHalfCharge
      (C.priceVertex (rows row)) i <
        if multiplicity C.cycleSupportOwner (C.cycleSupportOwner i) = 1 then
          ((rows row).singleLimit : ℝ) else ((rows row).doubleLimit : ℝ) := by
  have hm' := hm (C.cycleSupportOwner i)
    (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have hj := C.blockBoundary_interface (C.boundaryCycleOfBlock.edge_mem i)
  have h1 := C.price_actual_endpoint hdeep row hband i
    (C.boundaryCycleOfBlock.vertex i) hj.1 (C.cycleSupport_three_rods i).1 hm'
  have h2 := C.price_actual_endpoint hdeep row hband i
    (C.boundaryCycleOfBlock.vertex (finRotate C.boundaryCycleOfBlock.length i))
    hj.2 (C.cycleSupport_three_rods i).2.1 hm'
  rw [C.price_contribution_identity]
  have hlim : (limit (rows row) (multiplicity C.cycleSupportOwner (C.cycleSupportOwner i)) : ℝ) =
      if multiplicity C.cycleSupportOwner (C.cycleSupportOwner i) = 1 then
        ((rows row).singleLimit : ℝ) else ((rows row).doubleLimit : ℝ) := by
    unfold limit
    split_ifs <;> rfl
  rw [hlim] at h1 h2
  unfold priceShellRadius
  linarith only [h1, h2]

theorem price_actual_contribution (hB : C.owners.card = 18) (row : Fin 10)
    (hband : length C.scaledDeep ∈ Set.Icc ((rows row).low : ℝ) ((rows row).high : ℝ))
    (hm : ∀ o ∈ used C.cycleSupportOwner,
      multiplicity C.cycleSupportOwner o = 1 ∨
        (multiplicity C.cycleSupportOwner o = 2 ∧ (rows row).doubles ≠ 0))
    (i : Fin C.boundaryCycleOfBlock.length) :
    DiskCovering.N27.Lower.Classification.HalfIncidenceAccounting.contribution C.cycleSupportOwner
      (finRotate C.boundaryCycleOfBlock.length) (C.priceMix (rows row))
      C.physicalSupportCharge (C.priceOwner (rows row)) C.endpointHalfCharge
      (C.priceVertex (rows row)) i <
        if multiplicity C.cycleSupportOwner (C.cycleSupportOwner i) = 1 then
          ((rows row).singleLimit : ℝ) else ((rows row).doubleLimit : ℝ) :=
  C.oneDeep_actual_contribution (C.eighteen_oneDeep hB) row hband hm i

theorem cycle_shell_sum (f : Fin C.siteCount → ℝ) :
    (∑ i : Fin C.boundaryCycleOfBlock.length, f (C.boundaryCycleOfBlock.vertex i)) =
      ∑ j ∈ C.interfaceShell, f j := by
  rw [C.interfaceShell_eq_cycle_vertices, blockCycleVertices,
    Finset.sum_image (fun i _ j _ he => C.boundaryCycleOfBlock.vertex_injective he)]

end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
end

section
/-! Actual one-deep circle budgets including every auxiliary physical
label, with no restriction on the owner count or shell count. -/
namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open DiskCovering.Geometry.Basic (length length_nonneg length_sq length_vsub_triangle sqNorm sqNorm_scale vsmul)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.Wheel.RelativeBoundaryAngle DiskCovering.Geometry.Wheel.PolarChordDistance DiskCovering.N27.Lower.Classification.OneDeepMass DiskCovering.N27.Lower.Classification.OneDeepGeometry DiskCovering.N27.Lower.Classification.OneDeepTail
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
    {r : ℝ} (hr : DiskCovering.N27.Root.upperRadius + DiskCovering.N27.Lower.Classification.OneDeepGeometry.eccentricityBound < r) (hr1 : r ≤ 1)
    (θ : ℝ) : ∃ j ∈ C.owners ∪ C.interfaceShell ∪ C.outsideBlock,
      sqDist (vsmul r (unitPoint θ)) (C.centers j) ≤ DiskCovering.N27.Root.upperRadius ^ 2 := by
  have hr0 : 0 < r := by linarith [DiskCovering.N27.Root.upperRadius_pos, DiskCovering.N27.Lower.Classification.OneDeepGeometry.eccentricityBound_pos]
  have hnorm : sqNorm (vsmul r (unitPoint θ)) = r ^ 2 := by
    rw [sqNorm_scale, unitPoint_sqNorm, mul_one]
  have hunit : inUnitDisk (vsmul r (unitPoint θ)) := by
    dsimp [inUnitDisk]
    rw [show sqDist (vsmul r (unitPoint θ)) (0, 0) = sqNorm (vsmul r (unitPoint θ)) by
      simp [sqDist, sqNorm], hnorm]
    nlinarith
  obtain ⟨j, hj⟩ := C.covers_actual.2 _ hunit
  have hrad : C.coveringRadius ^ 2 ≤ DiskCovering.N27.Root.upperRadius ^ 2 := by
    nlinarith [C.radius_nonneg, C.below_upper, DiskCovering.N27.Root.upperRadius_pos]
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
    {r : ℝ} (hr : 1 + DiskCovering.N27.Lower.Classification.OneDeepMass.eccentricity < r) (hr1 : r ≤ 17 / 5) :
    Real.pi ≤ (∑ o : Fin C.owners.card, beta r (C.priceOwnerRadius o)) +
      (∑ i : Fin C.boundaryCycleOfBlock.length, beta r (C.priceShellRadius i)) +
        ∑ j ∈ C.outsideBlock, beta r (length (C.scaledSite j)) := by
  classical
  have hr0 : 0 < r := by linarith [DiskCovering.N27.Lower.Classification.OneDeepMass.eccentricity_pos]
  have hU0 : 0 < DiskCovering.N27.Root.upperRadius * r := mul_pos DiskCovering.N27.Root.upperRadius_pos hr0
  have hUr : DiskCovering.N27.Root.upperRadius + DiskCovering.N27.Lower.Classification.OneDeepGeometry.eccentricityBound < DiskCovering.N27.Root.upperRadius * r := by
    have h := mul_lt_mul_of_pos_left hr DiskCovering.N27.Root.upperRadius_pos
    have he : DiskCovering.N27.Root.upperRadius * (1 + DiskCovering.N27.Lower.Classification.OneDeepMass.eccentricity) =
        DiskCovering.N27.Root.upperRadius + DiskCovering.N27.Lower.Classification.OneDeepGeometry.eccentricityBound := by
      unfold DiskCovering.N27.Lower.Classification.OneDeepMass.eccentricity DiskCovering.N27.Lower.Classification.OneDeepMass.outerRadius DiskCovering.N27.Lower.Classification.OneDeepGeometry.eccentricityBound
      field_simp [DiskCovering.N27.Root.upperRadius_pos.ne']
    rwa [he] at h
  have hU1 : DiskCovering.N27.Root.upperRadius * r ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hr1 DiskCovering.N27.Root.upperRadius_pos.le
    have hsmall : DiskCovering.N27.Root.upperRadius * (17 / 5) ≤ 1 := by norm_num [DiskCovering.N27.Root.upperRadius, DiskCovering.N27.Root.upperRadiusQ]
    exact h.trans hsmall
  have hpositive (j : Fin C.siteCount) (hj : j ∈ C.owners ∪ C.interfaceShell ∪ C.outsideBlock) :
      0 < length (C.centers j) := by
    rcases Finset.mem_union.mp hj with hos | ha
    · exact C.owner_or_shell_length_pos hos
    · exact C.auxiliary_length_pos ha
  have hbudget := DiskCovering.Geometry.FiniteComplex.FiniteIntervalCover.pi_le_sum_of_circle_cover
    (C.owners ∪ C.interfaceShell ∪ C.outsideBlock) (fun j => DiskCovering.Geometry.CentralPatch.DiskRayCone.phase (C.centers j))
    (fun j => circleHalfCapacity (DiskCovering.N27.Root.upperRadius * r) (length (C.centers j)))
    (fun j hj => ⟨(DiskCovering.Geometry.CentralPatch.DiskRayCone.phase_mem _).1, (DiskCovering.Geometry.CentralPatch.DiskRayCone.phase_mem _).2.le⟩)
    (fun j hj => ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩)
    (by
      intro θ hθ0 hθ1
      obtain ⟨j, hj, hd⟩ := C.oneDeep_circle_covered hdeep hUr hU1 θ
      have hp := hpositive j hj
      have hnorm : sqNorm (vsmul (DiskCovering.N27.Root.upperRadius * r) (unitPoint θ)) = (DiskCovering.N27.Root.upperRadius * r) ^ 2 := by
        rw [sqNorm_scale, unitPoint_sqNorm, mul_one]
      have ha := circleHalfCapacity_of_disk hU0 hp hnorm hd
      obtain ⟨z, hz⟩ := DiskCovering.N27.Lower.Classification.SupportPrices.integer_cap_of_ray hp
        (DiskCovering.Geometry.CentralPatch.DiskRayCone.phase_rep _ hp) hU0 rfl ha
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
    (∑ j ∈ C.outsideBlock, DiskCovering.N27.Lower.Classification.OneDeepPriceChecker.radialValue (DiskCovering.N27.Lower.Classification.OneDeepRows.rows row).radial
      (length (C.scaledSite j))) ≤
      (C.outsideBlock.card : ℝ) * (DiskCovering.N27.Lower.Classification.OneDeepRows.rows row).outerLimit := by
  calc
    _ ≤ ∑ _j ∈ C.outsideBlock, ((DiskCovering.N27.Lower.Classification.OneDeepRows.rows row).outerLimit : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      apply DiskCovering.N27.Lower.Classification.OneDeepAuxiliaryData.price row
      rw [scaledSite, length_scaled]
      exact div_pos (C.auxiliary_length_pos hj) DiskCovering.N27.Root.upperRadius_pos
    _ = _ := by simp

end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
end

section
/-! Complete actual one-deep budget: the direction cover, outer circle,
every declared concentric circle and the one shared positive-density star
circle are added before any pointwise price is applied. -/
namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N27.Lower.Classification.OneDeepRows DiskCovering.N27.Lower.Classification.OneDeepPriceData DiskCovering.N27.Lower.Classification.OneDeepPriceChecker DiskCovering.N27.Lower.Classification.OneDeepMass
open DiskCovering.N27.Lower.Classification.SupportAccounting DiskCovering.Geometry.Circle.HarmonicCircleMass DiskCovering.Exact.Interval
open scoped BigOperators
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

theorem radial_cons_sum {ι : Type*} [Fintype ι] (p : ℚ × ℚ)
    (ps : List (ℚ × ℚ)) (t : ι → ℝ) :
    (∑ i, radialValue (p :: ps) (t i)) =
      (p.2 : ℝ) * (∑ i, beta p.1 (t i)) + ∑ i, radialValue ps (t i) := by
  simp only [radialValue, List.map_cons, List.sum_cons,
    Finset.sum_add_distrib, Finset.mul_sum]

theorem oneDeep_radial_budget (hB : C.owners.card = 18) (r : Row) (hr : r.check = true) :
    Real.pi * (r.radialMass : ℝ) ≤
      (∑ o : Fin C.owners.card, radialValue r.radial (C.priceOwnerRadius o)) +
        ∑ i : Fin C.boundaryCycleOfBlock.length, radialValue r.radial (C.priceShellRadius i) := by
  have hterm (p : ℚ × ℚ) (hp : p ∈ r.radial) :
      0 ≤ (p.2 : ℝ) ∧ Real.pi ≤
        (∑ o : Fin C.owners.card, beta p.1 (C.priceOwnerRadius o)) +
          ∑ i : Fin C.boundaryCycleOfBlock.length, beta p.1 (C.priceShellRadius i) := by
    obtain ⟨hl, hu, hw⟩ := r.radial_full_sound hr p hp
    refine ⟨by exact_mod_cast hw, ?_⟩
    apply C.eighteen_circle_budget_enumerated hB
    · rw [← DiskCovering.N27.Lower.Classification.OneDeepPriceData.eccentricity_cast]
      exact_mod_cast hl
    · calc
        (p.1 : ℝ) ≤ ((17 / 5 : ℚ) : ℝ) := Rat.cast_le.mpr hu
        _ = 17 / 5 := by norm_num
  have hlist (ps : List (ℚ × ℚ))
      (hterm : ∀ p ∈ ps, 0 ≤ (p.2 : ℝ) ∧ Real.pi ≤
        (∑ o : Fin C.owners.card, beta p.1 (C.priceOwnerRadius o)) +
          ∑ i : Fin C.boundaryCycleOfBlock.length, beta p.1 (C.priceShellRadius i)) :
      Real.pi * ((ps.map Prod.snd).sum : ℚ) ≤
        (∑ o : Fin C.owners.card, radialValue ps (C.priceOwnerRadius o)) +
          ∑ i : Fin C.boundaryCycleOfBlock.length, radialValue ps (C.priceShellRadius i) := by
    induction ps with
    | nil => simp [radialValue]
    | cons p ps ih =>
      have hp := hterm p (List.mem_cons_self)
      have htail := ih (fun q hq => hterm q (List.mem_cons_of_mem p hq))
      have hhead := mul_le_mul_of_nonneg_left hp.2 hp.1
      rw [radial_cons_sum p ps C.priceOwnerRadius,
        radial_cons_sum p ps C.priceShellRadius]
      simp only [List.map_cons, List.sum_cons, Rat.cast_add]
      nlinarith only [hhead, htail]
  exact hlist r.radial hterm

theorem oneDeep_star_budget_enumerated (hdeep : C.blockDeep.card = 1) (row : Fin 10)
    (hband : length C.scaledDeep ∈ Set.Icc ((rows row).low : ℝ) ((rows row).high : ℝ)) :
    Real.pi ≤ ∑ i : Fin C.boundaryCycleOfBlock.length,
      C.starMass (rows row).linear (rows row).quadratic (C.boundaryCycleOfBlock.vertex i) := by
  rw [C.cycle_shell_sum]
  exact C.oneDeep_row_star_budget hdeep row hband

theorem oneDeep_total_budget (hB : C.owners.card = 18) (row : Fin 10)
    (hband : length C.scaledDeep ∈ Set.Icc ((rows row).low : ℝ) ((rows row).high : ℝ)) :
    Real.pi * ((rows row).totalMass : ℝ) ≤
      DiskCovering.N27.Lower.Classification.HalfIncidenceAccounting.direction C.cycleSupportOwner (C.priceMix (rows row))
        C.physicalSupportCharge C.endpointHalfCharge +
      (∑ o : Fin C.owners.card, C.priceOwner (rows row) o) +
        ∑ i : Fin C.boundaryCycleOfBlock.length, C.priceVertex (rows row) i := by
  let r := rows row
  have hr := row_check row
  obtain ⟨hlow, horder, hhigh, hc, hdensity, hp, hs,
    hm1, hm1u, hm2, hm2u, hcount, howners, hmass, hcost⟩ := r.check_sound hr
  have hpR : (0 : ℝ) ≤ r.outer := by exact_mod_cast hp
  have hsR : (0 : ℝ) ≤ r.star := by exact_mod_cast hs
  have hdir := C.mixed_endpoint_budget (C.priceMix r) (by
    intro o ho
    unfold priceMix mix
    split_ifs
    · exact ⟨by exact_mod_cast hm1, by exact_mod_cast hm1u⟩
    · exact ⟨by exact_mod_cast hm2, by exact_mod_cast hm2u⟩)
  have hout := mul_le_mul_of_nonneg_left C.outer_beta_budget hpR
  have hradial := C.oneDeep_radial_budget hB r hr
  have hstar := mul_le_mul_of_nonneg_left
    (C.oneDeep_star_budget_enumerated (C.eighteen_oneDeep hB) row hband) hsR
  have hownerEq : (∑ o : Fin C.owners.card, C.priceOwner r o) =
      (r.outer : ℝ) * (∑ o : Fin C.owners.card,
        beta DiskCovering.N27.Lower.Classification.OneDeepMass.outerRadius (C.priceOwnerRadius o)) +
      ∑ o : Fin C.owners.card, radialValue r.radial (C.priceOwnerRadius o) := by
    simp only [priceOwner, ownerValue, outerRadius_cast,
      Finset.sum_add_distrib, Finset.mul_sum]
  have hvertexEq : (∑ i : Fin C.boundaryCycleOfBlock.length, C.priceVertex r i) =
      (∑ i : Fin C.boundaryCycleOfBlock.length, radialValue r.radial (C.priceShellRadius i)) +
      (r.star : ℝ) * ∑ i : Fin C.boundaryCycleOfBlock.length,
        C.starMass r.linear r.quadratic (C.boundaryCycleOfBlock.vertex i) := by
    simp only [priceVertex, Finset.sum_add_distrib, Finset.mul_sum]
  change Real.pi * (r.totalMass : ℝ) ≤ _
  rw [hownerEq, hvertexEq]
  change Real.pi ≤ DiskCovering.N27.Lower.Classification.HalfIncidenceAccounting.direction C.cycleSupportOwner
    (C.priceMix r) C.physicalSupportCharge C.endpointHalfCharge at hdir
  have hmassEq : (r.totalMass : ℝ) = 1 + (r.outer : ℝ) + r.star + r.radialMass := by
    simp only [OneDeepPriceData.Row.totalMass, Rat.cast_add, Rat.cast_one]
  rw [hmassEq]
  change (r.outer : ℝ) * Real.pi ≤ (r.outer : ℝ) *
    ∑ o : Fin C.owners.card, beta DiskCovering.N27.Lower.Classification.OneDeepMass.outerRadius (C.priceOwnerRadius o) at hout
  nlinarith only [hdir, hout, hradial, hstar]

end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
end
