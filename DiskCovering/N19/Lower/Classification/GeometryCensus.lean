module

public import DiskCovering.N19.Lower.Energy.Scalar.StrictBudget

@[expose] public section

/-!
The numerical part of the N19 census, on the ACTUAL `RawCircle` map.

No filling, simple owner block, extra site, or selected triangulation is
assumed.  Multiplicities are the fibers of `raw.supportOwner`.  The capacity
bound first proves `14 ≤ k + 2K`; the strict tangent budget then leaves the
five families in `Model`.  In particular all 19 sites and all inner
vertices are consequences, not hypotheses of this classification.

This module does not claim the remaining topological fields of `FilledCircle`.
-/

namespace DiskCovering.N19.Lower.Classification.GeometryCensus

open DiskCovering.N19.Lower.Classification.Model
open scoped BigOperators
noncomputable section

theorem supportCount_le {ρ : ℝ} (raw : RawCircle ρ) :
    raw.supportCount ≤ raw.k := by
  classical
  simpa only [Model.RawCircle.supportCount, Finset.card_univ, Fintype.card_fin] using
    (Finset.card_image_le (f := raw.supportOwner)
      (s := (Finset.univ : Finset (Fin raw.k))))

theorem sum_multiplicity {ρ : ℝ} (raw : RawCircle ρ) :
    (∑ i : Fin raw.B, raw.supportMultiplicity i) = raw.k := by
  classical
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Fin raw.k))
    (Finset.univ : Finset (Fin raw.B)) raw.supportOwner
  simpa [Model.RawCircle.supportMultiplicity] using h

theorem sum_multiplicity_used {ρ : ℝ} (raw : RawCircle ρ) :
    (∑ i ∈ Finset.univ.image raw.supportOwner, raw.supportMultiplicity i) =
      raw.k := by
  classical
  have h := Finset.card_eq_sum_card_image raw.supportOwner
    (Finset.univ : Finset (Fin raw.k))
  simpa only [Finset.card_univ, Fintype.card_fin,
    Model.RawCircle.supportMultiplicity] using h.symm

/-- The origin of the rough integer bound is the actual circular capacity
sum, not a presupposed number of used owners. -/
theorem capacity_cardinality (base : ScalarBase) {ρ : ℝ} (raw : RawCircle ρ) :
    14 ≤ raw.k + 2 * raw.supportCount := by
  classical
  let s := Finset.univ.image raw.supportOwner
  let cap : Fin raw.B → ℝ := fun i =>
    if raw.supportMultiplicity i = 0 then 0
    else if raw.supportMultiplicity i = 1 then F (raw.arc i) else G (raw.arc i)
  have hpos (i : Fin raw.B) (hi : i ∈ s) : 0 < raw.supportMultiplicity i := by
    obtain ⟨j, _hj, hji⟩ := Finset.mem_image.mp hi
    apply Finset.card_pos.mpr
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩⟩
  have hzero (i : Fin raw.B) (hi : i ∉ s) : raw.supportMultiplicity i = 0 := by
    unfold Model.RawCircle.supportMultiplicity
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    exact hi (Finset.mem_image.mpr
      ⟨j, Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
  have hsum : (∑ i ∈ s, (raw.supportMultiplicity i : ℝ)) = (raw.k : ℝ) := by
    exact_mod_cast sum_multiplicity_used raw
  have hcapsum : (∑ i, cap i) = ∑ i ∈ s, cap i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ s)
    intro i _hi hnot
    simp [cap, hzero i hnot]
  have hterm (i : Fin raw.B) (hi : i ∈ s) :
      cap i ≤ ((raw.supportMultiplicity i : ℝ) + 2) / 14 := by
    have ha := DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw i
    have hf : F (raw.arc i) < 3 / 14 :=
      (base.F_antitone ⟨le_rfl, base.A_pos.le⟩ ha ha.1).trans_lt base.F_zero
    have hm0 : raw.supportMultiplicity i ≠ 0 := ne_of_gt (hpos i hi)
    by_cases hm1 : raw.supportMultiplicity i = 1
    · simp only [cap, ite_eq_right hm0, hm1, ite_true, Nat.cast_one]
      linarith
    · have hm : 2 ≤ raw.supportMultiplicity i := by
        have := hpos i hi
        omega
      have hmR : (2 : ℝ) ≤ (raw.supportMultiplicity i : ℝ) := by exact_mod_cast hm
      have hg := base.G_loss (raw.arc i) ha
      simp only [cap, ite_eq_right hm0, ite_eq_right hm1]
      linarith
  have hupper := Finset.sum_le_sum hterm
  have hformula : (∑ i ∈ s, ((raw.supportMultiplicity i : ℝ) + 2) / 14) =
      ((raw.k : ℝ) + 2 * (s.card : ℝ)) / 14 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, hsum]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hformula] at hupper
  have hcap : 1 ≤ ∑ i ∈ s, cap i := by
    rw [← hcapsum]
    exact base.joint_capacity raw
  have hreal : (14 : ℝ) ≤ (raw.k : ℝ) + 2 * (raw.supportCount : ℝ) := by
    change (14 : ℝ) ≤ (raw.k : ℝ) + 2 * (s.card : ℝ)
    linarith
  exact_mod_cast hreal

/-- A small arithmetic lemma.  There is no geometric or finite-enumeration
certificate in this proof: after the elementary cardinal bounds, only the
integer ranges B=12..14, k=5..7 and K=4..7 remain. -/
theorem five_cases {B I k K : ℕ}
    (hBmin : 12 ≤ B) (hBmax : B ≤ 14) (hImin : 5 ≤ I)
    (hsites : B + I ≤ 19) (hcycle : k ≤ I) (howners : K ≤ k)
    (hcapacity : 14 ≤ k + 2 * K)
    (hApos : 0 < A) (hAupper : A < 9 / 100)
    (hbudget : 1 < U B k K) :
    ((B = 14 ∧ I = 5 ∧ k = 5 ∧ K = 5) ∨
      (B = 12 ∧ I = 7 ∧ k = 7 ∧ K = 7) ∨
      (B = 13 ∧ I = 6 ∧ k = 6 ∧ K = 5) ∨
      (B = 12 ∧ I = 7 ∧ k = 7 ∧ K = 6)) ∨
      (B = 13 ∧ I = 6 ∧ k = 6 ∧ K = 6) := by
  have hImax : I ≤ 7 := by omega
  have hkmin : 5 ≤ k := by omega
  have hkmax : k ≤ 7 := by omega
  have hKmin : 4 ≤ K := by omega
  have hKmax : K ≤ 7 := by omega
  interval_cases B <;> interval_cases k <;> interval_cases K
  all_goals try omega
  all_goals norm_num [U] at hbudget
  all_goals nlinarith

theorem numerical_families (base : ScalarBase) {ρ : ℝ} (raw : RawCircle ρ) :
    FirstFourFamilies raw ∨ HexagonFamily raw := by
  exact five_cases raw.boundary_min raw.boundary_max raw.interior_min
    raw.site_budget raw.cycle_le (supportCount_le raw) (capacity_cardinality base raw)
    base.A_pos base.A_lt (base.strict_budget raw)

/-- These are the first three `FilledCircle` fields, proved before and
independently of its filling and owner-continuity fields. -/
theorem numerical_census (base : ScalarBase) {ρ : ℝ} (raw : RawCircle ρ) :
    raw.k = raw.I ∧ raw.B + raw.I = 19 ∧
      (FirstFourFamilies raw ∨ HexagonFamily raw) := by
  have hf := numerical_families base raw
  refine ⟨?_, ?_, hf⟩
  all_goals
    rcases hf with (h | h | h | h) | h <;>
      rcases h with ⟨hB, hI, hk, hK⟩ <;> omega

end
end DiskCovering.N19.Lower.Classification.GeometryCensus
