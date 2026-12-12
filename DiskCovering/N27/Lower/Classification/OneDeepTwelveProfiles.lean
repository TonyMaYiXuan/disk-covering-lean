module

public import DiskCovering.N27.Lower.Classification.ScalarSupportLineData
meta import DiskCovering.N27.Lower.Classification.ScalarSupportLineData
public import DiskCovering.N27.Lower.Classification.SupportMultiplicityFour
meta import DiskCovering.N27.Lower.Classification.SupportMultiplicityFour
public import DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Twelve.Rows
meta import DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Twelve.Rows

@[expose] public section


/-! Finite completeness for the twelve-shell budget lift.  Only the
cardinalities of actual physical support fibers enter this census.  A
formal singleton is added solely to the inequality, never to a graph or
to the list of physical disk centers. -/
namespace DiskCovering.N27.Lower.Classification.OneDeepTwelveProfiles
open DiskCovering.N27.Lower.Classification.ScalarSupportLines DiskCovering.N27.Lower.Classification.ScalarSupportLineData DiskCovering.N27.Lower.Classification.OneDeepPriceData DiskCovering.N27.Lower.Classification.OneDeepFamily

def scalarCost (l : Line) (B K M : ℕ) : ℚ :=
  ((K : ℚ) - M) * l.single + M * l.multiple + l.outer * ((B : ℚ) - K) * l.cap

def scalarAdmissible (B K M : ℕ) : Bool :=
  (List.finRange 13).all (fun i =>
    decide ((1 + (lines i).outer) * piLower < scalarCost (lines i) B K M))

def excessCheck : Bool := decide (∀ K M : Fin 13,
  0 < M.val → M.val ≤ K.val → K.val + M.val ≤ 12 →
  scalarAdmissible 14 K.val M.val = true → 10 ≤ K.val + M.val)

theorem excess_check : excessCheck = true := by native_decide

def familyIndex (quadruples : ℕ) : Fin 2 := if quadruples = 0 then 0 else 1
def counts (s d t q : ℕ) : Fin 4 → ℕ := ![s, d, t, q]
def cost (f : Family) (s d t q : ℕ) : ℚ :=
  s * f.limits 0 + (2 * d) * f.limits 1 + (3 * t) * f.limits 2 +
    (4 * q) * f.limits 3 + (14 - (s : ℚ) - d - t - q) * f.base.outerLimit

def profileCheck : Bool := decide (∀ s d t q : Fin 13,
  s.val + 2 * d.val + 3 * t.val + 4 * q.val = 12 →
  scalarAdmissible 14 (s.val + d.val + t.val + q.val) (d.val + t.val + q.val) = true →
  let f := OneDeepFamilyData.Twelve.families (familyIndex q.val)
  (∀ i : Fin 4, 0 < counts s.val d.val t.val q.val i → f.active i = true) ∧
    0 ≤ f.base.outerLimit ∧
    0 ≤ f.auxiliaryLimit ∧
    0 ≤ f.limits 0 - f.base.outerLimit - f.auxiliaryLimit ∧
    cost f s.val d.val t.val q.val < piLower * f.base.totalMass)

theorem profile_check : profileCheck = true := by native_decide

theorem profile_sound {s d t q : ℕ} (hs : s ≤ 12) (hd : d ≤ 12)
    (ht : t ≤ 12) (hq : q ≤ 12)
    (hweighted : s + 2 * d + 3 * t + 4 * q = 12)
    (hscalar : scalarAdmissible 14 (s + d + t + q) (d + t + q) = true) :
    let f := OneDeepFamilyData.Twelve.families (familyIndex q)
    (∀ i : Fin 4, 0 < counts s d t q i → f.active i = true) ∧
      0 ≤ f.base.outerLimit ∧
      0 ≤ f.auxiliaryLimit ∧
      0 ≤ f.limits 0 - f.base.outerLimit - f.auxiliaryLimit ∧
      cost f s d t q < piLower * f.base.totalMass :=
  (of_decide_eq_true profile_check) ⟨s, by omega⟩ ⟨d, by omega⟩
    ⟨t, by omega⟩ ⟨q, by omega⟩ hweighted hscalar

end DiskCovering.N27.Lower.Classification.OneDeepTwelveProfiles

namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N27.Lower.Classification.SupportAccounting DiskCovering.N27.Lower.Classification.ScalarSupportLines DiskCovering.N27.Lower.Classification.ScalarSupportLineData DiskCovering.N27.Lower.Classification.OneDeepPriceData
open DiskCovering.N27.Lower.Classification.OneDeepTwelveProfiles
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

theorem scalar_lift_admissible (L : ℕ) :
    scalarAdmissible C.owners.card ((used C.cycleSupportOwner).card + L)
      (repeated C.cycleSupportOwner).card = true := by
  apply List.all_eq_true.mpr
  intro i hi
  apply decide_eq_true
  let l := lines i
  have hc := actual_check i
  have hpaid := C.physical_support_line l hc
  have hbasic := (of_decide_eq_true hc : 0 ≤ l.outer ∧
    0 < l.single - l.outer * l.cap ∧
    ∀ j : Fin 512, (DiskCovering.N27.Lower.Classification.SupportPriceData.angles j).beta ≤ l.cap ∧
      (DiskCovering.N27.Lower.Classification.SupportPriceData.angles j).single + l.outer * (DiskCovering.N27.Lower.Classification.SupportPriceData.angles j).beta < l.single ∧
      (DiskCovering.N27.Lower.Classification.SupportPriceData.angles j).multiple + l.outer * (DiskCovering.N27.Lower.Classification.SupportPriceData.angles j).beta < l.multiple)
  have hp : (0 : ℝ) ≤ l.outer := by exact_mod_cast hbasic.1
  have hsave : (0 : ℝ) < l.single - l.outer * l.cap := by exact_mod_cast hbasic.2.1
  have hpi := mul_lt_mul_of_pos_left piLower_lt (show (0 : ℝ) < 1 + l.outer by linarith)
  have hlift := mul_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ L) hsave.le
  have hresult : (1 + (l.outer : ℝ)) * piLower <
      (((used C.cycleSupportOwner).card : ℝ) + L - (repeated C.cycleSupportOwner).card) * l.single +
      (repeated C.cycleSupportOwner).card * l.multiple +
      (l.outer : ℝ) * ((C.owners.card : ℝ) - ((used C.cycleSupportOwner).card + (L : ℝ))) * l.cap := by
    nlinarith only [hpi, hpaid, hlift]
  dsimp only [scalarCost]
  exact_mod_cast hresult

theorem fourteen_lift_scalar (hB : C.owners.card = 14) (L : ℕ) :
    scalarAdmissible 14 ((used C.cycleSupportOwner).card + L)
      (repeated C.cycleSupportOwner).card = true := by
  simpa only [hB] using C.scalar_lift_admissible L

theorem fourteen_support_multiplicity_le_four (hB : C.owners.card = 14)
    (hk : C.boundaryCycleOfBlock.length ≤ 12) :
    ∀ o, multiplicity C.cycleSupportOwner o ≤ 4 := by
  let k := C.boundaryCycleOfBlock.length
  let L := 12 - k
  let K := (used C.cycleSupportOwner).card
  let M := (repeated C.cycleSupportOwner).card
  by_cases hM0 : M = 0
  · intro o
    by_cases hm : 2 ≤ multiplicity C.cycleSupportOwner o
    · have ho : o ∈ used C.cycleSupportOwner := by
        by_contra hnu
        rw [multiplicity_zero_of_not_used C.cycleSupportOwner hnu] at hm
        omega
      have hrep : o ∈ repeated C.cycleSupportOwner := Finset.mem_filter.mpr ⟨ho, hm⟩
      have hpos : 0 < M := Finset.card_pos.mpr ⟨o, hrep⟩
      omega
    · omega
  · have hKM := used_add_repeated_le C.cycleSupportOwner
    have hMK := repeated_le_used C.cycleSupportOwner
    have hK : K + L ≤ 12 := by dsimp [K, L, k]; omega
    have hM : M ≤ 12 := by dsimp [M]; omega
    have hscalar := C.fourteen_lift_scalar hB L
    have hexcess := (of_decide_eq_true excess_check) ⟨K + L, by omega⟩ ⟨M, by omega⟩
      (by dsimp [M]; omega) (by dsimp [K, M] at *; omega)
      (by dsimp [K, M, L, k] at *; omega) hscalar
    apply multiplicity_le_four_of_excess C.cycleSupportOwner
    dsimp [K, M, L, k] at hexcess
    omega

end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
