module

public import DiskCovering.N27.Lower.B15.K10.OneDeepProfiles
meta import DiskCovering.N27.Lower.B15.K10.OneDeepProfiles
public import DiskCovering.N27.Lower.Classification.Bundle06
meta import DiskCovering.N27.Lower.Classification.Bundle06

@[expose] public section


/-! The six physical support histograms for fifteen owners and ten shell
edges.  This is a scalar support theorem: it has no hypothesis about the
number of deep sites or auxiliary sites.  The second actual entry point
uses exactly `BoundaryLabels.support`, so no change of physical support
assignment is hidden in the histogram transport. -/
namespace DiskCovering.N27.Lower.B15.K10.Classification.FifteenTenSupportHistograms
open DiskCovering.N27.Lower.Classification.SupportAccounting DiskCovering.N27.Lower.Classification.OneDeepTwelveProfiles

def patterns : Fin 6 → Fin 4 → ℕ :=
  ![![2, 4, 0, 0], ![4, 3, 0, 0], ![6, 2, 0, 0],
    ![7, 0, 1, 0], ![8, 1, 0, 0], ![10, 0, 0, 0]]

def histogram {k b : ℕ} (owner : Fin k → Fin b) : Fin 4 → ℕ :=
  fun i => classCount owner (i.val + 1)

def check : Bool := decide (∀ s d t q : Fin 11,
  s.val + 2 * d.val + 3 * t.val + 4 * q.val = 10 →
  scalarAdmissible 15 (s.val + d.val + t.val + q.val) (d.val + t.val + q.val) = true →
  ∃ p : Fin 6, counts s.val d.val t.val q.val = patterns p)

theorem checked : check = true := by native_decide

theorem multiplicity_le_four (owner : Fin 10 → Fin 15)
    (hscalar : scalarAdmissible 15 (used owner).card (repeated owner).card = true) :
    ∀ o, DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity owner o ≤ 4 := by
  have hKM := used_add_repeated_le owner
  have hMK := repeated_le_used owner
  generalize hKeq : (used owner).card = K at hKM hMK hscalar
  generalize hMeq : (repeated owner).card = M at hKM hMK hscalar
  have hexcess := (of_decide_eq_true DiskCovering.N27.Lower.B15.K10.Classification.OneDeepFifteenTen.excess_check)
    ⟨K, by omega⟩ ⟨M, by omega⟩ hMK hKM hscalar
  exact multiplicity_le_four_of_excess owner (by dsimp only at hexcess; rw [hKeq, hMeq]; omega)

theorem census (owner : Fin 10 → Fin 15)
    (hscalar : scalarAdmissible 15 (used owner).card (repeated owner).card = true) :
    ∃ p : Fin 6, histogram owner = patterns p := by
  have hmax := multiplicity_le_four owner hscalar
  have hweighted : classCount owner 1 + 2 * classCount owner 2 +
      3 * classCount owner 3 + 4 * classCount owner 4 = 10 :=
    classCount_weighted owner hmax
  have hK : classCount owner 1 + classCount owner 2 +
      classCount owner 3 + classCount owner 4 = (used owner).card :=
    classCount_sum owner hmax
  have hM : classCount owner 2 + classCount owner 3 +
      classCount owner 4 = (repeated owner).card :=
    classCount_repeated owner hmax
  rw [← hK, ← hM] at hscalar
  generalize hn1 : classCount owner 1 = n1 at hweighted hscalar
  generalize hn2 : classCount owner 2 = n2 at hweighted hscalar
  generalize hn3 : classCount owner 3 = n3 at hweighted hscalar
  generalize hn4 : classCount owner 4 = n4 at hweighted hscalar
  obtain ⟨p, hp⟩ := (of_decide_eq_true checked)
    ⟨n1, by omega⟩ ⟨n2, by omega⟩ ⟨n3, by omega⟩ ⟨n4, by omega⟩ hweighted hscalar
  refine ⟨p, ?_⟩
  have he : histogram owner = counts n1 n2 n3 n4 := by
    funext i
    fin_cases i <;> simp [histogram, counts, hn1, hn2, hn3, hn4]
  exact he.trans hp

theorem multiplicity_le_three (owner : Fin 10 → Fin 15)
    (hscalar : scalarAdmissible 15 (used owner).card (repeated owner).card = true) :
    ∀ o, DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity owner o ≤ 3 := by
  have hmax := multiplicity_le_four owner hscalar
  obtain ⟨p, hp⟩ := census owner hscalar
  have hzero : classCount owner 4 = 0 := by
    have he := congrFun hp (3 : Fin 4)
    fin_cases p <;> simpa [histogram, patterns] using he
  intro o
  by_contra hbad
  have hm : DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity owner o = 4 := by have := hmax o; omega
  have ho : o ∈ used owner := by
    by_contra hn
    have hz := multiplicity_zero_of_not_used owner hn
    omega
  have hpos : 0 < classCount owner 4 :=
    Finset.card_pos.mpr ⟨o, Finset.mem_filter.mpr ⟨ho, hm⟩⟩
  omega

end DiskCovering.N27.Lower.B15.K10.Classification.FifteenTenSupportHistograms

namespace DiskCovering.N27.Lower.B15.K10.Classification.ActualCompetitor
open DiskCovering.N27.Lower.Classification.ActualCompetitor (actualBoundary block centers centralCharge centralCharge_sum edgeOwner interfaceShell multipleSupportCapacity ownerHalfAngle ownerHalfAngle_le_footprint ownerHalfAngle_sum ownerRadial_mem owners singleSupportCapacity)
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.N27.Lower.Classification.SupportAccounting DiskCovering.N27.Lower.Classification.ScalarSupportLines DiskCovering.N27.Lower.Classification.OneDeepTwelveProfiles DiskCovering.N27.Lower.Classification.OneDeepPriceData
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped BigOperators
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

/-- The same certified scalar line on any complete actual boundary. -/
theorem boundary_support_line (D : Data C.centers C.block)
    (l : Line) (hl : l.check = true) :
    (1 + (l.outer : ℝ)) * Real.pi <
      (((used (C.edgeOwner D)).card : ℝ) - (repeated (C.edgeOwner D)).card) * l.single +
      (repeated (C.edgeOwner D)).card * l.multiple +
      (l.outer : ℝ) * ((C.owners.card : ℝ) - (used (C.edgeOwner D)).card) * l.cap := by
  have hp : (0 : ℝ) ≤ l.outer := by
    exact_mod_cast (of_decide_eq_true hl :
      0 ≤ l.outer ∧ 0 < l.single - l.outer * l.cap ∧
      ∀ i : Fin 512, (DiskCovering.N27.Lower.Classification.SupportPriceData.angles i).beta ≤ l.cap ∧
        (DiskCovering.N27.Lower.Classification.SupportPriceData.angles i).single + l.outer * (DiskCovering.N27.Lower.Classification.SupportPriceData.angles i).beta < l.single ∧
        (DiskCovering.N27.Lower.Classification.SupportPriceData.angles i).multiple + l.outer * (DiskCovering.N27.Lower.Classification.SupportPriceData.angles i).beta < l.multiple).1
  apply paid_bound_general (C.edgeOwner D) (C.centralCharge D) C.ownerHalfAngle
    l.outer l.single l.multiple l.cap hp (C.centralCharge_sum D) C.ownerHalfAngle_sum.ge
  · intro o
    exact (C.ownerHalfAngle_le_footprint o).trans (l.sound hl (C.ownerRadial_mem o)).2.2.1
  · intro o ho hm
    have hs := (l.sound hl (C.ownerRadial_mem o)).2.2.2.1
    have hb := mul_le_mul_of_nonneg_left (C.ownerHalfAngle_le_footprint o) hp
    have hn : ¬ 2 ≤ DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity (C.edgeOwner D) o := by omega
    simp only [centralCharge, ite_eq_left ho, ite_eq_right hn]
    unfold singleSupportCapacity
    linarith
  · intro o ho hm
    have hs := (l.sound hl (C.ownerRadial_mem o)).2.2.2.2
    have hb := mul_le_mul_of_nonneg_left (C.ownerHalfAngle_le_footprint o) hp
    simp only [centralCharge, ite_eq_left ho, ite_eq_left hm]
    unfold multipleSupportCapacity
    linarith

theorem boundary_scalar_admissible (D : Data C.centers C.block) :
    scalarAdmissible C.owners.card (used (C.edgeOwner D)).card
      (repeated (C.edgeOwner D)).card = true := by
  apply List.all_eq_true.mpr
  intro i hi
  apply decide_eq_true
  let l := DiskCovering.N27.Lower.Classification.ScalarSupportLineData.lines i
  have hc := DiskCovering.N27.Lower.Classification.ScalarSupportLineData.actual_check i
  have hpaid := (boundary_support_line C) D l hc
  have hp : (0 : ℝ) ≤ l.outer := by
    exact_mod_cast (of_decide_eq_true hc :
      0 ≤ l.outer ∧ 0 < l.single - l.outer * l.cap ∧
      ∀ j : Fin 512, (DiskCovering.N27.Lower.Classification.SupportPriceData.angles j).beta ≤ l.cap ∧
        (DiskCovering.N27.Lower.Classification.SupportPriceData.angles j).single + l.outer * (DiskCovering.N27.Lower.Classification.SupportPriceData.angles j).beta < l.single ∧
        (DiskCovering.N27.Lower.Classification.SupportPriceData.angles j).multiple + l.outer * (DiskCovering.N27.Lower.Classification.SupportPriceData.angles j).beta < l.multiple).1
  have hpi := mul_lt_mul_of_pos_left piLower_lt (show (0 : ℝ) < 1 + l.outer by linarith)
  have hresult := hpi.trans hpaid
  dsimp only [scalarCost]
  exact_mod_cast hresult

/-- All ten original OII supports, on the fixed owner-cycle labels. -/
theorem fifteen_ten_support_histogram (hB : C.owners.card = 15)
    (hk : C.interfaceShell.card = 10) :
    ∃ p : Fin 6, DiskCovering.N27.Lower.B15.K10.Classification.FifteenTenSupportHistograms.histogram (DiskCovering.N27.Lower.Classification.BoundaryLabels.support C hB hk) =
      DiskCovering.N27.Lower.B15.K10.Classification.FifteenTenSupportHistograms.patterns p := by
  apply DiskCovering.N27.Lower.B15.K10.Classification.FifteenTenSupportHistograms.census
  have h := (boundary_scalar_admissible C) C.actualBoundary
  simpa only [DiskCovering.N27.Lower.Classification.BoundaryLabels.support, reindex_used_card, reindex_repeated_card, hB] using h

theorem fifteen_ten_support_multiplicity_le_three (hB : C.owners.card = 15)
    (hk : C.interfaceShell.card = 10) :
    ∀ o, DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity (DiskCovering.N27.Lower.Classification.BoundaryLabels.support C hB hk) o ≤ 3 := by
  apply DiskCovering.N27.Lower.B15.K10.Classification.FifteenTenSupportHistograms.multiplicity_le_three
  have h := (boundary_scalar_admissible C) C.actualBoundary
  simpa only [DiskCovering.N27.Lower.Classification.BoundaryLabels.support, reindex_used_card, reindex_repeated_card, hB] using h

end
end DiskCovering.N27.Lower.B15.K10.Classification.ActualCompetitor
