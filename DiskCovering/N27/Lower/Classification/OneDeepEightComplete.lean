module

public import DiskCovering.N27.Lower.Classification.Bundle08
public import DiskCovering.N27.Lower.Classification.OneDeepAnalytic

@[expose] public section

/-! All eight-shell, one-deep parents, including their actual auxiliary
labels.  The complete ten pointwise forests are shared with the B=18
case.  Every auxiliary disk receives only its radial test-circle price,
and the actual cardinal budget gives B + a ≤ 18. -/
namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open DiskCovering.N27.Root (upperRadiusQ upperRadius)
open DiskCovering.Geometry.Basic (length length_nonneg)
open DiskCovering.N27.Lower.Classification.OneDeepRows DiskCovering.N27.Lower.Classification.OneDeepPriceData DiskCovering.N27.Lower.Classification.OneDeepPriceChecker DiskCovering.N27.Lower.Classification.OneDeepMass
open DiskCovering.N27.Lower.Classification.SupportAccounting DiskCovering.Geometry.Circle.HarmonicCircleMass DiskCovering.Exact.Interval
open scoped BigOperators
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

theorem eight_support_patterns (hk : C.interfaceShell.card = 8) :
    (∀ o, multiplicity C.cycleSupportOwner o ≤ 2) ∧
      (((singles C.cycleSupportOwner).card = 8 ∧ (repeated C.cycleSupportOwner).card = 0) ∨
        ((singles C.cycleSupportOwner).card = 6 ∧ (repeated C.cycleSupportOwner).card = 1)) :=
  eight_at_most_eighteen_patterns C.cycleSupportOwner
    (C.interfaceShell_card_eq_cycle_length.symm.trans hk) C.owners_range.2
    C.actual_cycle_second_paid_bound

def priceAuxiliary (r : Row) : ℝ :=
  ∑ j ∈ C.outsideBlock, radialValue r.radial (length (C.scaledSite j))

theorem radial_auxiliary_cons (p : ℚ × ℚ) (ps : List (ℚ × ℚ)) :
    (∑ j ∈ C.outsideBlock, radialValue (p :: ps) (length (C.scaledSite j))) =
      (p.2 : ℝ) * (∑ j ∈ C.outsideBlock, beta p.1 (length (C.scaledSite j))) +
        ∑ j ∈ C.outsideBlock, radialValue ps (length (C.scaledSite j)) := by
  simp only [radialValue, List.map_cons, List.sum_cons,
    Finset.sum_add_distrib, Finset.mul_sum]

theorem oneDeep_radial_budget_auxiliary (hdeep : C.blockDeep.card = 1)
    (r : Row) (hr : r.analyticCheck = true) :
    Real.pi * (r.radialMass : ℝ) ≤
      (∑ o : Fin C.owners.card, radialValue r.radial (C.priceOwnerRadius o)) +
      (∑ i : Fin C.boundaryCycleOfBlock.length, radialValue r.radial (C.priceShellRadius i)) +
        C.priceAuxiliary r := by
  have hterm (p : ℚ × ℚ) (hp : p ∈ r.radial) :
      0 ≤ (p.2 : ℝ) ∧ Real.pi ≤
        (∑ o : Fin C.owners.card, beta p.1 (C.priceOwnerRadius o)) +
        (∑ i : Fin C.boundaryCycleOfBlock.length, beta p.1 (C.priceShellRadius i)) +
          ∑ j ∈ C.outsideBlock, beta p.1 (length (C.scaledSite j)) := by
    obtain ⟨hl, hu, hw⟩ := r.analytic_radial_sound hr p hp
    refine ⟨by exact_mod_cast hw, ?_⟩
    apply C.oneDeep_circle_budget_auxiliary hdeep
    · rw [← DiskCovering.N27.Lower.Classification.OneDeepPriceData.eccentricity_cast]
      exact_mod_cast hl
    · calc
        (p.1 : ℝ) ≤ ((17 / 5 : ℚ) : ℝ) := Rat.cast_le.mpr hu
        _ = 17 / 5 := by norm_num
  have hlist (ps : List (ℚ × ℚ))
      (hterm : ∀ p ∈ ps, 0 ≤ (p.2 : ℝ) ∧ Real.pi ≤
        (∑ o : Fin C.owners.card, beta p.1 (C.priceOwnerRadius o)) +
        (∑ i : Fin C.boundaryCycleOfBlock.length, beta p.1 (C.priceShellRadius i)) +
          ∑ j ∈ C.outsideBlock, beta p.1 (length (C.scaledSite j))) :
      Real.pi * ((ps.map Prod.snd).sum : ℚ) ≤
        (∑ o : Fin C.owners.card, radialValue ps (C.priceOwnerRadius o)) +
        (∑ i : Fin C.boundaryCycleOfBlock.length, radialValue ps (C.priceShellRadius i)) +
          ∑ j ∈ C.outsideBlock, radialValue ps (length (C.scaledSite j)) := by
    induction ps with
    | nil => simp [radialValue]
    | cons p ps ih =>
      have hp := hterm p (List.mem_cons_self)
      have htail := ih (fun q hq => hterm q (List.mem_cons_of_mem p hq))
      have hhead := mul_le_mul_of_nonneg_left hp.2 hp.1
      rw [radial_cons_sum p ps C.priceOwnerRadius,
        radial_cons_sum p ps C.priceShellRadius, C.radial_auxiliary_cons]
      simp only [List.map_cons, List.sum_cons, Rat.cast_add]
      nlinarith only [hhead, htail]
  exact hlist r.radial hterm

theorem oneDeep_total_budget_auxiliary (hdeep : C.blockDeep.card = 1) (row : Fin 10)
    (hband : length C.scaledDeep ∈ Set.Icc ((rows row).low : ℝ) ((rows row).high : ℝ)) :
    Real.pi * ((rows row).totalMass : ℝ) ≤
      DiskCovering.N27.Lower.Classification.HalfIncidenceAccounting.direction C.cycleSupportOwner (C.priceMix (rows row))
        C.physicalSupportCharge C.endpointHalfCharge +
      (∑ o : Fin C.owners.card, C.priceOwner (rows row) o) +
      (∑ i : Fin C.boundaryCycleOfBlock.length, C.priceVertex (rows row) i) +
        C.priceAuxiliary (rows row) := by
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
  have hradial := C.oneDeep_radial_budget_auxiliary hdeep r (r.analytic_of_check hr)
  have hstar := mul_le_mul_of_nonneg_left
    (C.oneDeep_star_budget_enumerated hdeep row hband) hsR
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

theorem eight_oneDeep_row_excluded (hk : C.interfaceShell.card = 8)
    (hdeep : C.blockDeep.card = 1) (row : Fin 10)
    (hband : length C.scaledDeep ∈ Set.Icc ((rows row).low : ℝ) ((rows row).high : ℝ))
    (hsingle : (singles C.cycleSupportOwner).card = (rows row).singles)
    (hdouble : (repeated C.cycleSupportOwner).card = (rows row).doubles) : False := by
  have hmax := (C.eight_support_patterns hk).1
  have hm (o : Fin C.owners.card) (ho : o ∈ used C.cycleSupportOwner) :
      multiplicity C.cycleSupportOwner o = 1 ∨
        (multiplicity C.cycleSupportOwner o = 2 ∧ (rows row).doubles ≠ 0) := by
    have hlo := multiplicity_pos C.cycleSupportOwner ho
    have hhi := hmax o
    by_cases h1 : multiplicity C.cycleSupportOwner o = 1
    · exact Or.inl h1
    · have h2 : multiplicity C.cycleSupportOwner o = 2 := by omega
      have hmem : o ∈ repeated C.cycleSupportOwner := Finset.mem_filter.mpr ⟨ho, by omega⟩
      have hpos := Finset.card_pos.mpr ⟨o, hmem⟩
      exact Or.inr ⟨h2, by omega⟩
  have hpaid := DiskCovering.N27.Lower.Classification.HalfIncidenceAccounting.paid_bound_with_extra C.cycleSupportOwner
    (finRotate C.boundaryCycleOfBlock.length)
    (C.priceMix (rows row)) C.physicalSupportCharge (C.priceOwner (rows row))
    C.endpointHalfCharge (C.priceVertex (rows row))
    ((rows row).totalMass : ℝ) (C.priceAuxiliary (rows row))
    (rows row).singleLimit (rows row).doubleLimit (rows row).outerLimit
    (by rw [← C.interfaceShell_card_eq_cycle_length, hk]; decide)
    hmax (C.oneDeep_total_budget_auxiliary hdeep row hband)
    (C.oneDeep_actual_contribution hdeep row hband hm)
    (fun o ho => (DiskCovering.N27.Lower.Classification.OneDeepForests.outer row (C.priceOwnerRadius_mem o)).le)
  rw [hsingle, hdouble] at hpaid
  have hcounts : C.owners.card + C.outsideBlock.card ≤ 18 := by
    have h := C.actual_four_part_budget
    rw [hk, hdeep] at h
    omega
  have hcountsR : (C.owners.card : ℝ) + C.outsideBlock.card ≤ 18 := by exact_mod_cast hcounts
  have haux := C.auxiliary_price_bound row
  have houter0 := DiskCovering.N27.Lower.Classification.OneDeepAuxiliaryData.outer_nonnegative row
  have houterCount := mul_le_mul_of_nonneg_right hcountsR houter0
  have he : ((rows row).totalCost : ℝ) =
      ((rows row).singles : ℝ) * (rows row).singleLimit +
        2 * (rows row).doubles * (rows row).doubleLimit +
        (18 - ((rows row).singles : ℝ) - (rows row).doubles) * (rows row).outerLimit := by
    simp only [OneDeepPriceData.Row.totalCost, Rat.cast_add, Rat.cast_mul, Rat.cast_sub,
      Rat.cast_natCast, Rat.cast_ofNat]
  have hbad : Real.pi * ((rows row).totalMass : ℝ) < (rows row).totalCost := by
    rw [he]
    change C.priceAuxiliary (rows row) ≤ _ at haux
    nlinarith only [hpaid, haux, houterCount]
  exact (lt_asymm hbad ((rows row).strict_budget (row_check row))).elim

theorem eight_oneDeep_excluded (hk : C.interfaceShell.card = 8)
    (hdeep : C.blockDeep.card = 1) : False := by
  obtain ⟨hmax, hsingle | hdouble⟩ := C.eight_support_patterns hk
  · apply C.eight_oneDeep_row_excluded hk hdeep 0
    · constructor
      · simpa [rows] using length_nonneg C.scaledDeep
      · have h := C.scaledDeep_eccentricity hdeep
        have he : DiskCovering.N27.Lower.Classification.OneDeepMass.eccentricity = (15397795 / 23079559 : ℝ) := by
          norm_num [DiskCovering.N27.Lower.Classification.OneDeepMass.eccentricity, DiskCovering.N27.Lower.Classification.OneDeepMass.outerRadius, upperRadius, upperRadiusQ]
        have hrow : (((rows 0).high : ℚ) : ℝ) = (15397795 / 23079559 : ℝ) := by
          change ((15397795 / 23079559 : ℚ) : ℝ) = _
          norm_num
        rwa [hrow, ← he]
    · simpa [rows] using hsingle.1
    · simpa [rows] using hsingle.2
  · obtain ⟨i, hi⟩ := C.oneDeep_mem_band hdeep
    have hcounts : (bands i).singles = 6 ∧ (bands i).doubles = 1 := by
      fin_cases i <;> decide +kernel
    apply C.eight_oneDeep_row_excluded hk hdeep i.succ
    · exact hi
    · exact hdouble.1.trans hcounts.1.symm
    · exact hdouble.2.trans hcounts.2.symm

theorem parent_eight_oneDeep_excluded (p : ParentDomain)
    (hp : C.interfaceCounts = p) (hk : p.shell = 8) (hd : p.deep = 1) : False := by
  apply C.eight_oneDeep_excluded
  · exact (congrArg DiskCovering.N27.Lower.Classification.ParentDomain.shell hp).trans hk
  · exact (congrArg DiskCovering.N27.Lower.Classification.ParentDomain.deep hp).trans hd

end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
