module

public import DiskCovering.N27.Lower.Classification.OneDeepFamilyActual
public import DiskCovering.N27.Lower.B15.Classification.OneDeepFifteenTenProfiles
public import DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Fifteen.Row00
public import DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Fifteen.Row01
public import DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Fifteen.Row02
public import DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Fifteen.Row03
public import DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Fifteen.Row04
public import DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Fifteen.Row05
public import DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Fifteen.Row06
public import DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Fifteen.Row07
public import DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Fifteen.Row08

@[expose] public section

namespace DiskCovering.N27.Classification.OneDeepFamilyData.Fifteen
open OneDeepFamily

theorem exists_certificate (i : Fin 9) : ∃ c : Certificate, c.check (families i) = true := by
  fin_cases i
  · exact Row00.exists_certificate
  · exact Row01.exists_certificate
  · exact Row02.exists_certificate
  · exact Row03.exists_certificate
  · exact Row04.exists_certificate
  · exact Row05.exists_certificate
  · exact Row06.exists_certificate
  · exact Row07.exists_certificate
  · exact Row08.exists_certificate

end DiskCovering.N27.Classification.OneDeepFamilyData.Fifteen

namespace DiskCovering.N27.Classification.ActualCompetitor
open OneDeepPriceData OneDeepPriceChecker OneDeepMass OneDeepFamily
open SupportAccounting OneDeepTwelveProfiles OneDeepFifteenTen
open scoped BigOperators
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

theorem fifteen_ten_oneDeep_excluded (hB : C.owners.card = 15)
    (hk : C.interfaceShell.card = 10) (hdeep : C.blockDeep.card = 1)
    (haux : C.outsideBlock.card = 0) : False := by
  let owner := C.cycleSupportOwner
  have hk' : C.boundaryCycleOfBlock.length = 10 :=
    C.interfaceShell_card_eq_cycle_length.symm.trans hk
  have hscalar : scalarAdmissible 15 (used owner).card (repeated owner).card = true := by
    simpa only [hB, Nat.add_zero] using C.scalar_lift_admissible 0
  have hKM := used_add_repeated_le owner
  have hMK := repeated_le_used owner
  have hKM' : (used owner).card + (repeated owner).card ≤ 10 := hKM.trans_eq hk'
  have gate := OneDeepFifteenTen.excess_check
  unfold OneDeepFifteenTen.excessCheck at gate
  have hexcess : 8 ≤ (used owner).card + (repeated owner).card :=
    (of_decide_eq_true gate)
      ⟨(used owner).card, by omega⟩ ⟨(repeated owner).card, by omega⟩ hMK hKM' hscalar
  have hmax : ∀ o, SupportAccounting.multiplicity owner o ≤ 4 :=
    multiplicity_le_four_of_excess owner (by omega)
  let n1 := classCount owner 1
  let n2 := classCount owner 2
  let n3 := classCount owner 3
  let n4 := classCount owner 4
  have hweighted : n1 + 2 * n2 + 3 * n3 + 4 * n4 = 10 :=
    (classCount_weighted owner hmax).trans hk'
  have hK : n1 + n2 + n3 + n4 = (used owner).card := classCount_sum owner hmax
  have hM : n2 + n3 + n4 = (repeated owner).card := classCount_repeated owner hmax
  rw [← hK, ← hM] at hscalar
  obtain ⟨band, hband⟩ := OneDeepFifteenTen.bands_cover
    (v := length C.scaledDeep) ⟨length_nonneg _, by
      rw [eccentricity_cast]
      exact C.scaledDeep_eccentricity hdeep⟩
  let index := OneDeepFifteenTen.selected n2 n3 band
  let f := OneDeepFamilyData.Fifteen.families index
  have hprofile := OneDeepFifteenTen.profile_sound (s := n1) (d := n2) (t := n3) (q := n4)
    (by omega) (by omega) (by omega) (by omega) band hweighted hscalar
  change (∀ i : Fin 4, 0 < counts n1 n2 n3 n4 i → f.active i = true) ∧
    f.base.low ≤ OneDeepFifteenTen.bandLow band ∧
    OneDeepFifteenTen.bandHigh band ≤ f.base.high ∧
    OneDeepFifteenTen.cost f n1 n2 n3 n4 < piLower * f.base.totalMass at hprofile
  obtain ⟨hactiveProfile, hlo, hhi, hbudget⟩ := hprofile
  obtain ⟨c, hc⟩ := OneDeepFamilyData.Fifteen.exists_certificate index
  change c.check f = true at hc
  have hactive (o : Fin C.owners.card) (ho : o ∈ used owner) :
      f.active (fourSlot (SupportAccounting.multiplicity owner o)) = true := by
    apply hactiveProfile
    have he (i : Fin 4) : counts n1 n2 n3 n4 i = classCount owner (i.val + 1) := by
      fin_cases i <;> simp only [counts, Fin.reduceFinMk, Matrix.cons_val] <;>
        dsimp [n1, n2, n3, n4]
    rw [he]
    exact fourSlot_active_count owner o ho (hmax o)
  have hfband : length C.scaledDeep ∈ Set.Icc (f.base.low : ℝ) (f.base.high : ℝ) := by
    exact ⟨(by exact_mod_cast hlo : (f.base.low : ℝ) ≤ OneDeepFifteenTen.bandLow band).trans hband.1,
      hband.2.trans (by exact_mod_cast hhi)⟩
  have hpaid := HalfIncidenceAccounting.paid_bound_four owner
    (finRotate C.boundaryCycleOfBlock.length)
    (C.familyMix f) C.physicalSupportCharge (C.priceOwner f.base)
    C.endpointHalfCharge (C.priceVertex f.base) (f.base.totalMass : ℝ)
    (C.priceAuxiliary f.base) f.base.outerLimit (fun i => (f.limits i : ℝ))
    (by omega) hmax (C.family_total_budget hdeep f c hc hfband hactive)
    (C.family_contribution hdeep f c hc hfband hmax hactive)
    (fun o ho => (c.outer_price hc (C.priceOwnerRadius_mem o)).le)
  have hout : C.outsideBlock = ∅ := Finset.card_eq_zero.mp haux
  have hextra : C.priceAuxiliary f.base = 0 := by simp only [priceAuxiliary, hout, Finset.sum_empty]
  have hBR : (C.owners.card : ℝ) = 15 := by exact_mod_cast hB
  rw [hBR, hextra, add_zero] at hpaid
  have hKR : (n1 : ℝ) + n2 + n3 + n4 = (used owner).card := by exact_mod_cast hK
  have hcost : (OneDeepFifteenTen.cost f n1 n2 n3 n4 : ℝ) =
      (n1 : ℝ) * f.limits 0 + 2 * n2 * f.limits 1 +
      3 * n3 * f.limits 2 + 4 * n4 * f.limits 3 +
      (15 - ((used owner).card : ℝ)) * f.base.outerLimit := by
    unfold OneDeepFifteenTen.cost
    push_cast
    rw [← hKR]
    ring
  have hbad : Real.pi * (f.base.totalMass : ℝ) < OneDeepFifteenTen.cost f n1 n2 n3 n4 := by
    rw [hcost]
    exact hpaid
  have hmass := f.base.analytic_totalMass_pos (c.base_analytic hc)
  have hupper : (OneDeepFifteenTen.cost f n1 n2 n3 n4 : ℝ) < Real.pi * f.base.totalMass :=
    (by exact_mod_cast hbudget : (OneDeepFifteenTen.cost f n1 n2 n3 n4 : ℝ) <
      (piLower : ℝ) * f.base.totalMass).trans
        (mul_lt_mul_of_pos_right piLower_lt hmass)
  exact (lt_asymm hbad hupper).elim

end
end DiskCovering.N27.Classification.ActualCompetitor
