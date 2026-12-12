module

public import DiskCovering.N27.Lower.Classification.OneDeepFamily
public import DiskCovering.N27.Lower.Classification.OneDeepEightComplete
public import DiskCovering.N27.Lower.Classification.SupportMultiplicityFour

@[expose] public section

/-! Common physical realization and total budget for every accepted
one-deep family.  The supported multiplicity and finite active-row tests
are explicit inputs here and are discharged by the parent census. -/
namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open DiskCovering.N27.Root (upperRadius_pos)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq)
open DiskCovering.N27.Lower.Classification.OneDeepRows DiskCovering.N27.Lower.Classification.OneDeepPriceData DiskCovering.N27.Lower.Classification.OneDeepPriceChecker DiskCovering.N27.Lower.Classification.OneDeepMass
open DiskCovering.N27.Lower.Classification.SupportAccounting DiskCovering.Geometry.Circle.HarmonicCircleMass DiskCovering.Exact.Interval DiskCovering.N27.Lower.Classification.OneDeepFamily
open scoped BigOperators
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

def familyMix (f : Family) (o : Fin C.owners.card) : ℝ :=
  f.mixes (fourSlot (DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity C.cycleSupportOwner o))

theorem family_endpoint (hdeep : C.blockDeep.card = 1) (f : Family) (c : DiskCovering.N27.Lower.Classification.OneDeepFamily.Certificate)
    (hc : c.check f = true)
    (hband : length C.scaledDeep ∈ Set.Icc (f.base.low : ℝ) (f.base.high : ℝ))
    (i : Fin C.boundaryCycleOfBlock.length) (j : Fin C.siteCount)
    (hj : j ∈ C.interfaceShell)
    (hrod : sqDist (C.cycleSupportWitness i) (C.centers j) ≤ C.coveringRadius ^ 2)
    (hmax : DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity C.cycleSupportOwner (C.cycleSupportOwner i) ≤ 4)
    (hactive : f.active (fourSlot (DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity
      C.cycleSupportOwner (C.cycleSupportOwner i))) = true) :
    let slot := fourSlot (DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity C.cycleSupportOwner (C.cycleSupportOwner i))
    jointValue (f.offer slot) (DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity C.cycleSupportOwner (C.cycleSupportOwner i))
      (C.priceOwnerRadius (C.cycleSupportOwner i)) (length (C.scaledSite j))
      (C.priceStarDistance j) (length C.scaledDeep) < (f.limits slot : ℝ) := by
  let slot := fourSlot (DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity C.cycleSupportOwner (C.cycleSupportOwner i))
  have hused : C.cycleSupportOwner i ∈ used C.cycleSupportOwner :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hslot : DiskCovering.N27.Lower.Classification.OneDeepFamily.multiplicity slot =
      DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity C.cycleSupportOwner (C.cycleSupportOwner i) :=
    fourSlot_multiplicity (multiplicity_pos C.cycleSupportOwner hused) hmax
  have h := c.joint hc slot hactive (C.priceOwnerRadius_mem _)
    (by rw [shellLower_cast]; exact C.scaledShell_lower hj) hband
    (C.scaledShell_deep_distance_pos hdeep hj) (C.price_star_triangle j)
    (C.price_two_rods i j hrod)
  rw [hslot] at h
  simpa only [priceStarDistance, slot] using h

theorem family_contribution (hdeep : C.blockDeep.card = 1) (f : Family) (c : DiskCovering.N27.Lower.Classification.OneDeepFamily.Certificate)
    (hc : c.check f = true)
    (hband : length C.scaledDeep ∈ Set.Icc (f.base.low : ℝ) (f.base.high : ℝ))
    (hmax : ∀ o, DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity C.cycleSupportOwner o ≤ 4)
    (hactive : ∀ o ∈ used C.cycleSupportOwner,
      f.active (fourSlot (DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity C.cycleSupportOwner o)) = true)
    (i : Fin C.boundaryCycleOfBlock.length) :
    DiskCovering.N27.Lower.Classification.HalfIncidenceAccounting.contribution C.cycleSupportOwner
      (finRotate C.boundaryCycleOfBlock.length) (C.familyMix f)
      C.physicalSupportCharge (C.priceOwner f.base) C.endpointHalfCharge
      (C.priceVertex f.base) i <
        (f.limits (fourSlot (DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity C.cycleSupportOwner (C.cycleSupportOwner i))) : ℝ) := by
  let slot := fourSlot (DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity C.cycleSupportOwner (C.cycleSupportOwner i))
  have hused : C.cycleSupportOwner i ∈ used C.cycleSupportOwner :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have ha := hactive _ hused
  have hj := C.blockBoundary_interface (C.boundaryCycleOfBlock.edge_mem i)
  have h1 := C.family_endpoint hdeep f c hc hband i (C.boundaryCycleOfBlock.vertex i)
    hj.1 (C.cycleSupport_three_rods i).1 (hmax _) ha
  have h2 := C.family_endpoint hdeep f c hc hband i
    (C.boundaryCycleOfBlock.vertex (finRotate C.boundaryCycleOfBlock.length i))
    hj.2 (C.cycleSupport_three_rods i).2.1 (hmax _) ha
  have he := C.price_contribution_identity (f.offer slot) i
  have he' : DiskCovering.N27.Lower.Classification.HalfIncidenceAccounting.contribution C.cycleSupportOwner
      (finRotate C.boundaryCycleOfBlock.length) (C.familyMix f)
      C.physicalSupportCharge (C.priceOwner f.base) C.endpointHalfCharge
      (C.priceVertex f.base) i =
      DiskCovering.N27.Lower.Classification.HalfIncidenceAccounting.contribution C.cycleSupportOwner
        (finRotate C.boundaryCycleOfBlock.length) (C.priceMix (f.offer slot))
        C.physicalSupportCharge (C.priceOwner (f.offer slot)) C.endpointHalfCharge
        (C.priceVertex (f.offer slot)) i := by
    simp only [DiskCovering.N27.Lower.Classification.HalfIncidenceAccounting.contribution, familyMix, priceMix, mix_offer]
    rfl
  rw [he', he]
  dsimp only at h1 h2
  simp only [priceShellRadius, slot]
  linarith only [h1, h2]

theorem analytic_star_budget (hdeep : C.blockDeep.card = 1) (r : Row)
    (hr : r.analyticCheck = true)
    (hband : length C.scaledDeep ∈ Set.Icc (r.low : ℝ) (r.high : ℝ)) :
    Real.pi ≤ ∑ i : Fin C.boundaryCycleOfBlock.length,
      C.starMass r.linear r.quadratic (C.boundaryCycleOfBlock.vertex i) := by
  rw [C.cycle_shell_sum]
  obtain ⟨hl, horder, hhigh, hquad, hdensity, hp, hs⟩ := r.analytic_sound hr
  have hcR : (0 : ℝ) < r.quadratic := by exact_mod_cast hquad
  have hhR : (0 : ℝ) ≤ r.high := by exact_mod_cast hl.trans horder
  apply C.oneDeep_starMass_budget hdeep r.linear r.quadratic r.high hcR hhR
  · rw [← length_sq C.scaledDeep]
    nlinarith [length_nonneg C.scaledDeep, hband.2]
  · exact (r.analytic_density hr).le

theorem family_total_budget (hdeep : C.blockDeep.card = 1) (f : Family) (c : DiskCovering.N27.Lower.Classification.OneDeepFamily.Certificate)
    (hc : c.check f = true)
    (hband : length C.scaledDeep ∈ Set.Icc (f.base.low : ℝ) (f.base.high : ℝ))
    (hactive : ∀ o ∈ used C.cycleSupportOwner,
      f.active (fourSlot (DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity C.cycleSupportOwner o)) = true) :
    Real.pi * (f.base.totalMass : ℝ) ≤
      DiskCovering.N27.Lower.Classification.HalfIncidenceAccounting.direction C.cycleSupportOwner (C.familyMix f)
        C.physicalSupportCharge C.endpointHalfCharge +
      (∑ o : Fin C.owners.card, C.priceOwner f.base o) +
      (∑ i : Fin C.boundaryCycleOfBlock.length, C.priceVertex f.base i) +
        C.priceAuxiliary f.base := by
  have hr := c.base_analytic hc
  obtain ⟨hlow, horder, hhigh, hq, hdensity, hp, hs⟩ := f.base.analytic_sound hr
  have hpR : (0 : ℝ) ≤ f.base.outer := by exact_mod_cast hp
  have hsR : (0 : ℝ) ≤ f.base.star := by exact_mod_cast hs
  have hdir := C.mixed_endpoint_budget (C.familyMix f) (by
    intro o ho
    have hm := c.mixes_sound hc _ (hactive o ho)
    unfold familyMix
    exact ⟨by exact_mod_cast hm.1, by exact_mod_cast hm.2⟩)
  have hout := mul_le_mul_of_nonneg_left C.outer_beta_budget hpR
  have hradial := C.oneDeep_radial_budget_auxiliary hdeep f.base hr
  have hstar := mul_le_mul_of_nonneg_left (C.analytic_star_budget hdeep f.base hr hband) hsR
  have hownerEq : (∑ o : Fin C.owners.card, C.priceOwner f.base o) =
      (f.base.outer : ℝ) * (∑ o : Fin C.owners.card,
        beta DiskCovering.N27.Lower.Classification.OneDeepMass.outerRadius (C.priceOwnerRadius o)) +
      ∑ o : Fin C.owners.card, radialValue f.base.radial (C.priceOwnerRadius o) := by
    simp only [priceOwner, ownerValue, outerRadius_cast,
      Finset.sum_add_distrib, Finset.mul_sum]
  have hvertexEq : (∑ i : Fin C.boundaryCycleOfBlock.length, C.priceVertex f.base i) =
      (∑ i : Fin C.boundaryCycleOfBlock.length, radialValue f.base.radial (C.priceShellRadius i)) +
      (f.base.star : ℝ) * ∑ i : Fin C.boundaryCycleOfBlock.length,
        C.starMass f.base.linear f.base.quadratic (C.boundaryCycleOfBlock.vertex i) := by
    simp only [priceVertex, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hownerEq, hvertexEq]
  change Real.pi ≤ DiskCovering.N27.Lower.Classification.HalfIncidenceAccounting.direction C.cycleSupportOwner
    (C.familyMix f) C.physicalSupportCharge C.endpointHalfCharge at hdir
  have hmassEq : (f.base.totalMass : ℝ) =
      1 + (f.base.outer : ℝ) + f.base.star + f.base.radialMass := by
    simp only [OneDeepPriceData.Row.totalMass, Rat.cast_add, Rat.cast_one]
  rw [hmassEq]
  change (f.base.outer : ℝ) * Real.pi ≤ (f.base.outer : ℝ) *
    ∑ o : Fin C.owners.card, beta DiskCovering.N27.Lower.Classification.OneDeepMass.outerRadius (C.priceOwnerRadius o) at hout
  nlinarith only [hdir, hout, hradial, hstar]

theorem family_auxiliary_bound (f : Family) (c : DiskCovering.N27.Lower.Classification.OneDeepFamily.Certificate) (hc : c.check f = true) :
    C.priceAuxiliary f.base ≤ (C.outsideBlock.card : ℝ) * f.auxiliaryLimit := by
  calc
    _ ≤ ∑ _j ∈ C.outsideBlock, (f.auxiliaryLimit : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      apply c.auxiliary_price hc
      rw [scaledSite, length_scaled]
      exact div_pos (C.auxiliary_length_pos hj) upperRadius_pos
    _ = _ := by simp

end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
