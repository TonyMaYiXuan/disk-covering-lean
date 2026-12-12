module

public import DiskCovering.N15.Lower.Classification.CapacityEnvelopeData
public import DiskCovering.N15.Lower.Classification.CapacityGap
public import DiskCovering.N15.Lower.Classification.CapacityBudget
public import DiskCovering.N15.Lower.Classification.FanBounds

@[expose] public section

/-!
Owner identity and full-domain aggregation.  A repeated guard spends the
responsibility of the same physical owner once.  Its additional capacity is
bounded using the proved G-F correction, irrespective of whether the edges
it supports are contiguous on the chosen inner circle.

Only the actual directional circle-cover inequality is an input below.  The
five scalar consequences used by `small_core_counts` are proved here from
the finite affine majorants, with no concavity or equal-gap hypothesis.
-/

namespace DiskCovering.N15.Lower.Classification

open scoped BigOperators

def guardOwners {B k : ℕ} (guard : Fin k → Fin B) : Finset (Fin B) :=
  Finset.univ.image guard

def guardMultiplicity {B k : ℕ} (guard : Fin k → Fin B) (b : Fin B) : ℕ :=
  (Finset.univ.filter (fun i => guard i = b)).card

def repeatedOwners {B k : ℕ} (guard : Fin k → Fin B) : Finset (Fin B) :=
  (guardOwners guard).filter (fun b => 2 ≤ guardMultiplicity guard b)

noncomputable def guardCapacity {B k : ℕ} (guard : Fin k → Fin B)
    (a : Fin B → ℝ) (b : Fin B) : ℝ :=
  if 2 ≤ guardMultiplicity guard b then mergedCapacity (a b) else singleCapacity (a b)

theorem guardOwners_nonempty {B k : ℕ} (guard : Fin k → Fin B) (hk : 0 < k) :
    (guardOwners guard).Nonempty := by
  refine ⟨guard ⟨0, hk⟩, ?_⟩
  exact Finset.mem_image.mpr ⟨⟨0, hk⟩, Finset.mem_univ _, rfl⟩

theorem guardOwners_card_le {B k : ℕ} (guard : Fin k → Fin B) :
    (guardOwners guard).card ≤ k := by
  simpa only [guardOwners, Finset.card_univ, Fintype.card_fin] using
    (Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := guard))

theorem guardMultiplicity_pos {B k : ℕ} (guard : Fin k → Fin B)
    {b : Fin B} (hb : b ∈ guardOwners guard) : 0 < guardMultiplicity guard b := by
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hb
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, he⟩⟩

theorem guardMultiplicity_sum {B k : ℕ} (guard : Fin k → Fin B) :
    (∑ b ∈ guardOwners guard, guardMultiplicity guard b) = k := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin k))) (t := guardOwners guard) (f := guard)
    (fun i hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  simpa only [Finset.card_univ, Fintype.card_fin, guardMultiplicity] using h.symm

theorem repeatedOwners_budget {B k : ℕ} (guard : Fin k → Fin B) :
    (guardOwners guard).card + (repeatedOwners guard).card ≤ k := by
  have hterm (b : Fin B) (hb : b ∈ guardOwners guard) :
      1 + (if 2 ≤ guardMultiplicity guard b then 1 else 0) ≤ guardMultiplicity guard b := by
    have hp := guardMultiplicity_pos guard hb
    by_cases hh : 2 ≤ guardMultiplicity guard b <;> simp only [hh, ite_true, ite_false]; omega
  have hsum := Finset.sum_le_sum hterm
  have hind : (∑ b ∈ guardOwners guard,
      (if 2 ≤ guardMultiplicity guard b then 1 else 0)) = (repeatedOwners guard).card := by
    rw [← Finset.sum_filter]
    simp [repeatedOwners]
  rw [Finset.sum_add_distrib, hind, guardMultiplicity_sum] at hsum
  simpa using hsum

theorem guardCapacity_le_merged {B k : ℕ} (guard : Fin k → Fin B)
    (a : Fin B → ℝ) (ha : ∀ b, PhysicalResponsibility (a b)) (b : Fin B) :
    guardCapacity guard a b ≤ mergedCapacity (a b) := by
  unfold guardCapacity
  split
  · exact le_rfl
  · have h := (mergedCapacity_gap (ha b)).1
    linarith

theorem guardCapacity_sum_le {B k : ℕ} (guard : Fin k → Fin B)
    (a : Fin B → ℝ) (ha : ∀ b, PhysicalResponsibility (a b)) :
    (∑ b ∈ guardOwners guard, guardCapacity guard a b) ≤
      (∑ b ∈ guardOwners guard, singleCapacity (a b)) +
        ((k : ℝ) - ((guardOwners guard).card : ℝ)) / 12 := by
  have hterm (b : Fin B) : guardCapacity guard a b ≤ singleCapacity (a b) +
      (if 2 ≤ guardMultiplicity guard b then (1 / 12 : ℝ) else 0) := by
    by_cases hh : 2 ≤ guardMultiplicity guard b
    · have hg := (mergedCapacity_gap (ha b)).2
      simp only [guardCapacity, hh, ite_true]
      linarith
    · simp only [guardCapacity, hh, ite_false, add_zero, le_refl]
  have hsum := Finset.sum_le_sum (fun b (_ : b ∈ guardOwners guard) => hterm b)
  have hind : (∑ b ∈ guardOwners guard,
      (if 2 ≤ guardMultiplicity guard b then (1 / 12 : ℝ) else 0)) =
        ((repeatedOwners guard).card : ℝ) / 12 := by
    rw [← Finset.sum_filter]
    simp [repeatedOwners, div_eq_mul_inv]
  rw [Finset.sum_add_distrib, hind] at hsum
  have hcount : ((guardOwners guard).card : ℝ) +
      ((repeatedOwners guard).card : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast repeatedOwners_budget guard
  linarith

private theorem selected_resource {B : ℕ} (a : Fin B → ℝ)
    (ha : ∀ b, PhysicalResponsibility (a b)) (hsum : (∑ b, a b) = 1)
    (S : Finset (Fin B)) {missing : ℕ} (hm : B - S.card ≤ missing) :
    1 - (missing : ℝ) * responsibilityCap ≤ ∑ b ∈ S, a b := by
  have hcap (b : Fin B) : a b ≤ responsibilityCap :=
    ((ha b).2.trans_lt physicalResponsibilityLimit_lt_cap).le
  have h := responsibility_subset_lower a hsum hcap S
  have hmR : ((B - S.card : ℕ) : ℝ) ≤ (missing : ℝ) := by exact_mod_cast hm
  have hp := mul_le_mul_of_nonneg_right hmR responsibilityCap_pos.le
  linarith

/-- Full-domain scalar aggregation for every actual owner responsibility
assignment.  The remaining geometric input is the single circle-cover
inequality in `hcover`, not any of the five numerical case exclusions. -/
theorem cycleBudget_of_direction_cover {B k : ℕ}
    (guard : Fin k → Fin B) (hk : 0 < k)
    (a : Fin B → ℝ) (ha : ∀ b, PhysicalResponsibility (a b))
    (hsum : (∑ b, a b) = 1)
    (hcover : (1 : ℝ) ≤ ∑ b ∈ guardOwners guard, guardCapacity guard a b) :
    CycleBudget B k (guardOwners guard).card := by
  have hne := guardOwners_nonempty guard hk
  have haggregate := guardCapacity_sum_le guard a ha
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _hK
    have hh : (∑ b ∈ guardOwners guard, guardCapacity guard a b) ≤
        ((guardOwners guard).card : ℝ) * (48 / 125) := by
      calc
        _ ≤ ∑ _b ∈ guardOwners guard, (48 / 125 : ℝ) :=
          Finset.sum_le_sum (fun b _ =>
            ((guardCapacity_le_merged guard a ha b).trans_lt (mergedCapacity_lt (ha b))).le)
        _ = _ := by simp
    exact hcover.trans hh
  · intro hB hk3 hK
    have hmissing : B - (guardOwners guard).card ≤ 9 := by omega
    have hresource := selected_resource a ha hsum (guardOwners guard) hmissing
    norm_num only [Nat.cast_ofNat] at hresource
    have hs := average_responsibility_samples.1
    have hmean : ((guardOwners guard).card : ℝ) * (triangleEnvelope.base : ℝ) ≤
        ∑ b ∈ guardOwners guard, a b := by
      rw [hK]
      norm_num only [triangleEnvelope,Rat.cast_div,Rat.cast_ofNat]
      nlinarith
    have hu := sum_singleCapacity_lt triangleEnvelope triangleEnvelope_check
      (guardOwners guard) hne a (fun b _ => ha b) hmean
    norm_num only [triangleEnvelope,Rat.cast_div,Rat.cast_ofNat] at hu
    rw [hK] at haggregate hu
    have hk3R : (k : ℝ) = 3 := by exact_mod_cast hk3
    rw [hk3R] at haggregate
    norm_num only [Nat.cast_ofNat, sub_self, zero_div, add_zero] at haggregate hu
    linarith
  · intro hB hK
    have hmissing : B - (guardOwners guard).card ≤ 7 := by omega
    have hresource := selected_resource a ha hsum (guardOwners guard) hmissing
    norm_num only [Nat.cast_ofNat] at hresource
    have hs := average_responsibility_samples.2.2.1
    have hmean : ((guardOwners guard).card : ℝ) * (threeGuardTenEnvelope.base : ℝ) ≤
        ∑ b ∈ guardOwners guard, a b := by
      rw [hK]
      norm_num only [threeGuardTenEnvelope,Rat.cast_div,Rat.cast_ofNat]
      nlinarith
    have hu := sum_singleCapacity_lt threeGuardTenEnvelope threeGuardTenEnvelope_check
      (guardOwners guard) hne a (fun b _ => ha b) hmean
    norm_num only [threeGuardTenEnvelope,Rat.cast_div,Rat.cast_ofNat] at hu
    rw [hK] at haggregate hu
    norm_num only [Nat.cast_ofNat] at haggregate hu
    linarith
  · intro hB hK
    have hmissing : B - (guardOwners guard).card ≤ 6 := by omega
    have hresource := selected_resource a ha hsum (guardOwners guard) hmissing
    norm_num only [Nat.cast_ofNat] at hresource
    have hs := average_responsibility_samples.2.2.2
    have hmean : ((guardOwners guard).card : ℝ) * (fourGuardTenEnvelope.base : ℝ) ≤
        ∑ b ∈ guardOwners guard, a b := by
      rw [hK]
      norm_num only [fourGuardTenEnvelope,Rat.cast_div,Rat.cast_ofNat]
      nlinarith
    have hu := sum_singleCapacity_lt fourGuardTenEnvelope fourGuardTenEnvelope_check
      (guardOwners guard) hne a (fun b _ => ha b) hmean
    norm_num only [fourGuardTenEnvelope,Rat.cast_div,Rat.cast_ofNat] at hu
    rw [hK] at haggregate hu
    norm_num only [Nat.cast_ofNat] at haggregate hu
    linarith
  · intro hB hK
    have hmissing : B - (guardOwners guard).card ≤ 8 := by omega
    have hresource := selected_resource a ha hsum (guardOwners guard) hmissing
    norm_num only [Nat.cast_ofNat] at hresource
    have hs := average_responsibility_samples.2.1
    have hmean : ((guardOwners guard).card : ℝ) * (threeGuardElevenEnvelope.base : ℝ) ≤
        ∑ b ∈ guardOwners guard, a b := by
      rw [hK]
      norm_num only [threeGuardElevenEnvelope,Rat.cast_div,Rat.cast_ofNat]
      nlinarith
    have hu := sum_singleCapacity_lt threeGuardElevenEnvelope threeGuardElevenEnvelope_check
      (guardOwners guard) hne a (fun b _ => ha b) hmean
    norm_num only [threeGuardElevenEnvelope,Rat.cast_div,Rat.cast_ofNat] at hu
    rw [hK] at haggregate hu
    norm_num only [Nat.cast_ofNat] at haggregate hu
    linarith

theorem small_core_counts_of_direction_cover {B I k : ℕ}
    (guard : Fin k → Fin B) (a : Fin B → ℝ)
    (hB : 10 ≤ B) (hbudget : B + I ≤ 15) (hk3 : 3 ≤ k) (hkI : k ≤ I)
    (ha : ∀ b, PhysicalResponsibility (a b)) (hsum : (∑ b, a b) = 1)
    (hcover : (1 : ℝ) ≤ ∑ b ∈ guardOwners guard, guardCapacity guard a b) :
    (B = 10 ∧ I = 5 ∧ k = 5 ∧ (guardOwners guard).card = 5) ∨
      (B = 11 ∧ I = 4 ∧ k = 4 ∧ (guardOwners guard).card = 4) := by
  apply small_core_counts hB hbudget hk3 hkI (guardOwners_card_le guard)
  exact cycleBudget_of_direction_cover guard (by omega) a ha hsum hcover

end DiskCovering.N15.Lower.Classification
