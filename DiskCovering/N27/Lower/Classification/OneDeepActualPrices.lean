module

public import DiskCovering.N27.Lower.Classification.OneDeepForests
public import DiskCovering.N27.Lower.Classification.OneDeepBandGeometry
public import DiskCovering.N27.Lower.Classification.HalfIncidenceAccounting

@[expose] public section

/-! The closed price forests applied to the original physical labels.
Every shell endpoint, every common face witness and every owner radius in
this file belongs to the one given actual competitor. -/
namespace DiskCovering.N27.Classification.ActualCompetitor
open UnitDiskVoronoi TwoLayerBoundaryCount
open OneDeepRows OneDeepPriceData OneDeepPriceChecker OneDeepMass
open SupportAccounting HarmonicCircleMass _root_.DiskCovering.Interval
open scoped BigOperators
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

def priceOwnerRadius (o : Fin C.owners.card) : ℝ := C.ownerRadial o / upperRadius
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
  · apply (le_div_iff₀ upperRadius_pos).2
    have he : (ownerLower : ℝ) * upperRadius = 1 - upperRadius := by
      norm_num [ownerLower, OneDeepPriceChecker.outerRadius, OneDeepPriceData.upper,
        upperRadius, upperRadiusQ]
    change (ownerLower : ℝ) * upperRadius ≤ C.ownerRadial o
    simpa only [he] using ho.1
  · apply (div_le_iff₀ upperRadius_pos).2
    have he : (OneDeepPriceChecker.outerRadius : ℝ) * upperRadius = 1 := by
      norm_num [OneDeepPriceChecker.outerRadius, OneDeepPriceData.upper,
        upperRadius, upperRadiusQ]
    change C.ownerRadial o ≤ (OneDeepPriceChecker.outerRadius : ℝ) * upperRadius
    simpa only [he] using ho.2

theorem price_common_identity (o : Fin C.owners.card) :
    common (multiplicity C.cycleSupportOwner o) (C.priceOwnerRadius o) =
      C.physicalSupportCharge o := by
  unfold common physicalSupportCharge
  split_ifs with hm
  · unfold priceOwnerRadius singleSupportCapacity SupportPrices.singleCapacity
    congr 1
    have hd := (C.ownerRadial_mem o).1
    have hd0 : C.ownerRadial o - upperRadius ≠ 0 := by
      have := upperRadius_lt_quarter
      linarith
    field_simp [upperRadius_pos.ne', hd0]
  · unfold priceOwnerRadius multipleSupportCapacity SupportPrices.multipleCapacity
    congr 1
    field_simp [upperRadius_pos.ne']

theorem price_endpoint_identity (o : Fin C.owners.card) (j : Fin C.siteCount) :
    endpoint (C.priceOwnerRadius o) (length (C.scaledSite j)) =
      OneDeepTail.endpointCapacity (C.ownerRadial o - upperRadius) (length (C.centers j)) := by
  rw [endpoint_scale]
  simp only [priceOwnerRadius, scaledSite, length_scaled]
  have ho : upperRadius * (C.ownerRadial o / upperRadius - 1) =
      C.ownerRadial o - upperRadius := by field_simp [upperRadius_pos.ne']
  rw [ho]
  congr 1
  field_simp [upperRadius_pos.ne']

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
  have hr : C.coveringRadius ^ 2 ≤ upperRadius ^ 2 := by
    nlinarith [C.radius_nonneg, C.below_upper, upperRadius_pos]
  have howner := length_le_radius_of_sqDist_le upperRadius_pos.le
    ((C.cycleSupport_three_rods i).2.2.trans hr)
  have hshell := length_le_radius_of_sqDist_le upperRadius_pos.le (hj.trans hr)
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
  apply (div_le_iff₀ upperRadius_pos).2
  have he : (length (C.centers j) / upperRadius + 2) * upperRadius =
      length (C.centers j) + 2 * upperRadius := by field_simp [upperRadius_pos.ne']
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
  apply OneDeepForests.joint row hm (C.priceOwnerRadius_mem _)
  · rw [shellLower_cast]
    exact C.scaledShell_lower hj
  · exact hband
  · exact C.scaledShell_deep_distance_pos hdeep hj
  · exact C.price_star_triangle j
  · exact C.price_two_rods i j hrod

theorem price_contribution_identity (r : Row) (i : Fin C.boundaryCycleOfBlock.length) :
    HalfIncidenceAccounting.contribution C.cycleSupportOwner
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
  simp only [HalfIncidenceAccounting.contribution, priceMix, priceOwner,
    priceVertex, endpointHalfCharge, starMass, priceShellRadius, priceStarDistance, length_sq]
  ring

theorem oneDeep_actual_contribution (hdeep : C.blockDeep.card = 1) (row : Fin 10)
    (hband : length C.scaledDeep ∈ Set.Icc ((rows row).low : ℝ) ((rows row).high : ℝ))
    (hm : ∀ o ∈ used C.cycleSupportOwner,
      multiplicity C.cycleSupportOwner o = 1 ∨
        (multiplicity C.cycleSupportOwner o = 2 ∧ (rows row).doubles ≠ 0))
    (i : Fin C.boundaryCycleOfBlock.length) :
    HalfIncidenceAccounting.contribution C.cycleSupportOwner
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
    HalfIncidenceAccounting.contribution C.cycleSupportOwner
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
end DiskCovering.N27.Classification.ActualCompetitor
