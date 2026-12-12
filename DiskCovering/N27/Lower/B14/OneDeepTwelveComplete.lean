module

public import DiskCovering.N27.Lower.Classification.OneDeepFamilyActual
public import DiskCovering.N27.Lower.Classification.OneDeepTwelveProfiles
public import DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Twelve.Row00
public import DiskCovering.N27.Lower.B14.RingArea.ActualRing
public import DiskCovering.N27.Lower.B14.RingArea.Bundle02

@[expose] public section

/-! A physical support of multiplicity four forces a full twelve-shell
rim without attachments. The signed-area exclusion applies to that same
competitor. The complementary support profiles use the original price. -/
namespace DiskCovering.N27.Lower.B14.Classification.OneDeepFamilyData.Twelve
open DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Twelve (families)
open DiskCovering.N27.Lower.Classification.OneDeepFamily

theorem full_band (i : Fin 2) :
    (families i).base.low = 0 ∧ (families i).base.high = DiskCovering.N27.Lower.Classification.OneDeepPriceData.eccentricity := by
  fin_cases i <;> decide +kernel

end DiskCovering.N27.Lower.B14.Classification.OneDeepFamilyData.Twelve

namespace DiskCovering.N27.Lower.B14.Classification.ActualCompetitor
open DiskCovering.N27.Lower.Classification.ActualCompetitor (actualBoundary actualBoundary_size actualShell_four_part_budget actualShell_length_ge_eight blockDeep boundaryCycleOfBlock cycleSupportOwner endpointHalfCharge familyMix family_auxiliary_bound family_contribution family_total_budget fourteen_lift_scalar fourteen_support_multiplicity_le_four interfaceCounts interfaceShell_card_eq_cycle_length outsideBlock owners physicalSupportCharge priceAuxiliary priceOwner priceOwnerRadius_mem priceVertex scaledDeep scaledDeep_eccentricity)
open DiskCovering.N27.Lower.Classification (ActualCompetitor ParentDomain)
open DiskCovering.Geometry.Basic (length length_nonneg)
open DiskCovering.N27.Lower.Classification.OneDeepPriceData DiskCovering.N27.Lower.Classification.OneDeepPriceChecker DiskCovering.N27.Lower.Classification.OneDeepMass DiskCovering.N27.Lower.Classification.OneDeepFamily
open DiskCovering.N27.Lower.Classification.SupportAccounting DiskCovering.N27.Lower.Classification.OneDeepTwelveProfiles
open scoped BigOperators
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

theorem fourteen_oneDeep_excluded (hB : C.owners.card = 14)
    (hdeep : C.blockDeep.card = 1) : False := by
  by_cases whole : C.boundaryCycleOfBlock.length = 12
  · have budget := C.actualShell_four_part_budget
    rw [hB,whole,hdeep] at budget
    exact RingArea.Classification.Area14.excluded C C.actualBoundary hB (by omega)
      (Or.inr (Or.inr (C.actualBoundary_size.trans (C.interfaceShell_card_eq_cycle_length.trans whole))))
  by_cases hfour : 0 < classCount C.cycleSupportOwner 4
  · exact whole (RingArea.Classification.Area14.quadruple_no_outside C hB hdeep hfour).1
  let owner := C.cycleSupportOwner
  let k := C.boundaryCycleOfBlock.length
  let L := 12 - k
  let n1 := classCount owner 1
  let n2 := classCount owner 2
  let n3 := classCount owner 3
  let n4 := classCount owner 4
  have hcard := C.actualShell_four_part_budget
  rw [hB, hdeep] at hcard
  have hk : k ≤ 12 := by dsimp [k]; omega
  have haL : C.outsideBlock.card ≤ L := by dsimp [L, k]; omega
  have hmax := C.fourteen_support_multiplicity_le_four hB hk
  have hweighted : n1 + 2 * n2 + 3 * n3 + 4 * n4 = k := classCount_weighted owner hmax
  have hK : n1 + n2 + n3 + n4 = (used owner).card := classCount_sum owner hmax
  have hM : n2 + n3 + n4 = (repeated owner).card := classCount_repeated owner hmax
  have hlifted : n1 + L + 2 * n2 + 3 * n3 + 4 * n4 = 12 := by dsimp [L]; omega
  have hscalar := C.fourteen_lift_scalar hB L
  have hK' : (used owner).card + L = n1 + L + n2 + n3 + n4 := by omega
  change scalarAdmissible 14 ((used owner).card + L) (repeated owner).card = true at hscalar
  rw [hK', ← hM] at hscalar
  let selected := familyIndex n4
  let f := DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Twelve.families selected
  have hprofile := profile_sound (s := n1 + L) (d := n2) (t := n3) (q := n4)
    (by omega) (by omega) (by omega) (by omega) hlifted hscalar
  change (∀ i : Fin 4, 0 < counts (n1 + L) n2 n3 n4 i → f.active i = true) ∧
    0 ≤ f.base.outerLimit ∧ 0 ≤ f.auxiliaryLimit ∧
    0 ≤ f.limits 0 - f.base.outerLimit - f.auxiliaryLimit ∧
    cost f (n1 + L) n2 n3 n4 < piLower * f.base.totalMass at hprofile
  obtain ⟨hactiveProfile, houter0, haux0, hsave, hbudget⟩ := hprofile
  have hzero : n4 = 0 := Nat.eq_zero_of_not_pos hfour
  have hsel : selected = 0 := by simp [selected,familyIndex,hzero]
  obtain ⟨c, hc₀⟩ := DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Twelve.Row00.exists_certificate
  have hc : c.check f = true := by simpa only [f,hsel] using hc₀
  have hactive (o : Fin C.owners.card) (ho : o ∈ used owner) :
      f.active (fourSlot (DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity owner o)) = true := by
    apply hactiveProfile
    have hpos := fourSlot_active_count owner o ho (hmax o)
    have hcompare (i : Fin 4) :
        classCount owner (i.val + 1) ≤ counts (n1 + L) n2 n3 n4 i := by
      fin_cases i <;> simp only [counts, Fin.reduceFinMk, Matrix.cons_val] <;>
        dsimp [n1, n2, n3, n4] <;> omega
    exact lt_of_lt_of_le hpos (hcompare _)
  have hband : length C.scaledDeep ∈ Set.Icc (f.base.low : ℝ) (f.base.high : ℝ) := by
    have he := OneDeepFamilyData.Twelve.full_band selected
    change f.base.low = 0 ∧ f.base.high = DiskCovering.N27.Lower.Classification.OneDeepPriceData.eccentricity at he
    rw [he.1, he.2, Rat.cast_zero, eccentricity_cast]
    exact ⟨length_nonneg _, C.scaledDeep_eccentricity hdeep⟩
  have hpaid := DiskCovering.N27.Lower.Classification.HalfIncidenceAccounting.paid_bound_four owner
    (finRotate k) (C.familyMix f) C.physicalSupportCharge (C.priceOwner f.base)
    C.endpointHalfCharge (C.priceVertex f.base) (f.base.totalMass : ℝ)
    (C.priceAuxiliary f.base) f.base.outerLimit (fun i => (f.limits i : ℝ))
    (by have h := C.actualShell_length_ge_eight; omega) hmax
    (C.family_total_budget hdeep f c hc hband hactive)
    (C.family_contribution hdeep f c hc hband hmax hactive)
    (fun o ho => (c.outer_price hc (C.priceOwnerRadius_mem o)).le)
  have hBR : (C.owners.card : ℝ) = 14 := by exact_mod_cast hB
  rw [hBR] at hpaid
  change Real.pi * (f.base.totalMass : ℝ) <
    (n1 : ℝ) * f.limits 0 + 2 * n2 * f.limits 1 + 3 * n3 * f.limits 2 +
      4 * n4 * f.limits 3 + (14 - ((used owner).card : ℝ)) * f.base.outerLimit +
        C.priceAuxiliary f.base at hpaid
  have haux := C.family_auxiliary_bound f c hc
  have haLR : (C.outsideBlock.card : ℝ) ≤ L := by exact_mod_cast haL
  have haux0R : (0 : ℝ) ≤ f.auxiliaryLimit := by exact_mod_cast haux0
  have hauxLift := mul_le_mul_of_nonneg_right haLR haux0R
  have hsaveR : (0 : ℝ) ≤ f.limits 0 - f.base.outerLimit - f.auxiliaryLimit := by
    exact_mod_cast hsave
  have hsaveLift := mul_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ L) hsaveR
  have hKR : (n1 : ℝ) + n2 + n3 + n4 = (used owner).card := by exact_mod_cast hK
  have hcost : (cost f (n1 + L) n2 n3 n4 : ℝ) =
      ((n1 : ℝ) + L) * f.limits 0 + (2 * n2 : ℝ) * f.limits 1 +
      (3 * n3 : ℝ) * f.limits 2 + (4 * n4 : ℝ) * f.limits 3 +
      (14 - (n1 : ℝ) - L - n2 - n3 - n4) * f.base.outerLimit := by
    unfold cost
    push_cast
    ring
  have hbad : Real.pi * (f.base.totalMass : ℝ) < cost f (n1 + L) n2 n3 n4 := by
    rw [hcost]
    rw [← hKR] at hpaid
    nlinarith only [hpaid, haux, hauxLift, hsaveLift]
  have hmass := f.base.analytic_totalMass_pos (c.base_analytic hc)
  have hupper : (cost f (n1 + L) n2 n3 n4 : ℝ) < Real.pi * f.base.totalMass :=
    (by exact_mod_cast hbudget : (cost f (n1 + L) n2 n3 n4 : ℝ) <
      (piLower : ℝ) * f.base.totalMass).trans
        (mul_lt_mul_of_pos_right piLower_lt hmass)
  exact (lt_asymm hbad hupper).elim

theorem parent_fourteen_oneDeep_excluded (p : ParentDomain)
    (hp : C.interfaceCounts = p) (hB : p.owners = 14) (hd : p.deep = 1) : False := by
  apply (fourteen_oneDeep_excluded C)
  · exact (congrArg DiskCovering.N27.Lower.Classification.ParentDomain.owners hp).trans hB
  · exact (congrArg DiskCovering.N27.Lower.Classification.ParentDomain.deep hp).trans hd

end
end DiskCovering.N27.Lower.B14.Classification.ActualCompetitor
