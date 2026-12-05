module

public import DiskCovering.N27.Lower.Classification.OneDeepActualPrices

@[expose] public section

/-! Complete actual one-deep budget: the direction cover, outer circle,
every declared concentric circle and the one shared positive-density star
circle are added before any pointwise price is applied. -/
namespace DiskCovering.N27.Classification.ActualCompetitor
open OneDeepRows OneDeepPriceData OneDeepPriceChecker OneDeepMass
open SupportAccounting HarmonicCircleMass _root_.DiskCovering.Interval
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
    · rw [← OneDeepPriceData.eccentricity_cast]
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
      HalfIncidenceAccounting.direction C.cycleSupportOwner (C.priceMix (rows row))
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
        beta OneDeepMass.outerRadius (C.priceOwnerRadius o)) +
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
  change Real.pi ≤ HalfIncidenceAccounting.direction C.cycleSupportOwner
    (C.priceMix r) C.physicalSupportCharge C.endpointHalfCharge at hdir
  have hmassEq : (r.totalMass : ℝ) = 1 + (r.outer : ℝ) + r.star + r.radialMass := by
    simp only [Row.totalMass, Rat.cast_add, Rat.cast_one]
  rw [hmassEq]
  change (r.outer : ℝ) * Real.pi ≤ (r.outer : ℝ) *
    ∑ o : Fin C.owners.card, beta OneDeepMass.outerRadius (C.priceOwnerRadius o) at hout
  nlinarith only [hdir, hout, hradial, hstar]

end
end DiskCovering.N27.Classification.ActualCompetitor
