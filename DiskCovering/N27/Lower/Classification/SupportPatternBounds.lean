module

public import DiskCovering.N27.Lower.Classification.SecondSupportPrice
meta import DiskCovering.N27.Lower.Classification.SecondSupportPrice
public import DiskCovering.N27.Lower.Classification.Bundle02
meta import DiskCovering.N27.Lower.Classification.Bundle02

@[expose] public section


/-! Complete support multiplicities for all four parents. K counts USED
physical owners and M counts owners used at least twice. Both prices charge
the same owners. The finite gate is over 11×11 count pairs, not over a
selected set of support words. -/
namespace DiskCovering.N27.Lower.Classification.SupportPatternBounds

open DiskCovering.N27.Lower.Classification.SupportAccounting DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped BigOperators

def Parent (b k : ℕ) : Prop :=
  (b = 16 ∧ k = 9) ∨ (b = 16 ∧ k = 10) ∨
    (b = 17 ∧ k = 8) ∨ (b = 17 ∧ k = 9)

def Allowed (b k K M : ℕ) : Prop :=
  if b = 16 then
    if k = 9 then
      (K = 9 ∧ M = 0) ∨ (K = 8 ∧ M = 1) ∨ (K = 7 ∧ M = 2)
    else if k = 10 then
      (K = 10 ∧ M = 0) ∨ (K = 9 ∧ M = 1) ∨
      (K = 8 ∧ M = 1) ∨ (K = 8 ∧ M = 2) ∨
      (K = 7 ∧ M = 2) ∨ (K = 7 ∧ M = 3) ∨ (K = 6 ∧ M = 4)
    else False
  else if b = 17 then
    if k = 8 then (K = 8 ∧ M = 0) ∨ (K = 7 ∧ M = 1)
    else if k = 9 then
      (K = 9 ∧ M = 0) ∨ (K = 8 ∧ M = 1) ∨
      (K = 7 ∧ M = 1) ∨ (K = 7 ∧ M = 2) ∨ (K = 6 ∧ M = 3)
    else False
  else False

instance (b k K M : ℕ) : Decidable (Allowed b k K M) := by
  unfold Allowed
  infer_instance

def PatternBounds (b k : ℕ) : Prop := ∀ K M : Fin 11,
  K.val+M.val ≤ k → (M.val = 0 → K.val = k) →
  56548 < 3486*K.val+1950*M.val+1864*b →
  47123 < 3675*K.val+1960*M.val+1165*b → Allowed b k K.val M.val

opaque PatternBounds.decision (b k : ℕ) : Decidable (PatternBounds b k) := by
  unfold PatternBounds
  infer_instance

def check (b k : ℕ) : Bool := @decide (PatternBounds b k) (PatternBounds.decision b k)

theorem sixteen_nine_checked : check 16 9 = true := by native_decide
theorem sixteen_ten_checked : check 16 10 = true := by native_decide
theorem seventeen_eight_checked : check 17 8 = true := by native_decide
theorem seventeen_nine_checked : check 17 9 = true := by native_decide

theorem checked {b k : ℕ} (h : Parent b k) : check b k = true := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact sixteen_nine_checked
  · exact sixteen_ten_checked
  · exact seventeen_eight_checked
  · exact seventeen_nine_checked

theorem allowed_excess {b k K M : ℕ} (h : Allowed b k K M) :
    k ≤ K+M+1 := by
  unfold Allowed at h
  split_ifs at h <;> omega

noncomputable section

theorem used_eq_size_of_no_repeat {k b : ℕ} (s : Fin k → Fin b)
    (h : (repeated s).card = 0) : (used s).card = k := by
  classical
  have hlocal (o : Fin b) (ho : o ∈ used s) : DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity s o = 1 := by
    have hp := multiplicity_pos s ho
    have hn : ¬2 ≤ DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity s o := by
      intro hm
      have hmem : o ∈ repeated s := Finset.mem_filter.mpr ⟨ho,hm⟩
      have hpos := Finset.card_pos.mpr ⟨o,hmem⟩
      omega
    omega
  have he : (∑ o ∈ used s, DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity s o) = (used s).card := by
    calc
      _ = ∑ _o ∈ used s, 1 := Finset.sum_congr rfl hlocal
      _ = _ := by simp
  rw [multiplicity_sum s] at he
  exact he.symm

theorem counts_equiv {k b c : ℕ} (s : Fin k → Fin b) (e : Fin b ≃ Fin c) :
    (used (fun i => e (s i))).card = (used s).card ∧
      (repeated (fun i => e (s i))).card = (repeated s).card := by
  classical
  have hu : used (fun i => e (s i)) = (used s).image e := by
    simp only [used,Finset.image_image]
    rfl
  have hm (o : Fin b) : DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity (fun i => e (s i)) (e o) = DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity s o := by
    unfold DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity
    congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,e.injective.eq_iff]
  have hr : repeated (fun i => e (s i)) = (repeated s).image e := by
    ext v
    obtain ⟨o,rfl⟩ := e.surjective v
    simp only [repeated,Finset.mem_filter,hu,hm,
      Finset.mem_image,e.injective.eq_iff]
    constructor
    · rintro ⟨⟨a,ha,rfl⟩,hrep⟩
      exact ⟨a,⟨ha,hrep⟩,rfl⟩
    · rintro ⟨a,⟨ha,hrep⟩,rfl⟩
      exact ⟨⟨a,ha,rfl⟩,hrep⟩
  rw [hu,hr,Finset.card_image_of_injective _ e.injective,
    Finset.card_image_of_injective _ e.injective]
  exact ⟨rfl,rfl⟩

def exactMultiplicity {k b : ℕ} (s : Fin k → Fin b) (a : ℕ) : Finset (Fin b) :=
  (used s).filter (fun o => DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity s o = a)

/-- At most one unit of excess above the first two occurrences remains.
This gives the complete histogram, including a possible unique triple. -/
theorem histogram_of_excess {k b : ℕ} (s : Fin k → Fin b)
    (hsmall : k ≤ (used s).card+(repeated s).card+1) :
    (∀ o ∈ used s, DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity s o ≤ 3) ∧
    (exactMultiplicity s 1).card = (used s).card-(repeated s).card ∧
    (exactMultiplicity s 2).card = (repeated s).card-
      (k-(used s).card-(repeated s).card) ∧
    (exactMultiplicity s 3).card = k-(used s).card-(repeated s).card := by
  classical
  have hrep : (∑ o ∈ used s, if 2 ≤ DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity s o then 1 else 0) =
      (repeated s).card := by
    rw [← Finset.sum_filter]
    simp [repeated]
  have hsum : k = (used s).card+(repeated s).card+
      ∑ o ∈ used s, (DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity s o-2) := by
    calc
      k = ∑ o ∈ used s, DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity s o := (multiplicity_sum s).symm
      _ = ∑ o ∈ used s, (1+(if 2 ≤ DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity s o then 1 else 0)+
          (DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity s o-2)) := by
        apply Finset.sum_congr rfl
        intro o ho
        have hp := multiplicity_pos s ho
        split_ifs <;> omega
      _ = _ := by simp only [Finset.sum_add_distrib,hrep]; simp
  have hex : (∑ o ∈ used s, (DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity s o-2)) ≤ 1 := by omega
  have hthree (o : Fin b) (ho : o ∈ used s) : DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity s o ≤ 3 := by
    have hle := Finset.single_le_sum (fun x (_hx : x ∈ used s) =>
      Nat.zero_le (DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity s x-2)) ho
    omega
  have hsum3 : (∑ o ∈ used s, (DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity s o-2)) =
      (exactMultiplicity s 3).card := by
    calc
      _ = ∑ o ∈ used s, if DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity s o = 3 then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro o ho
        have hp := multiplicity_pos s ho
        have hb := hthree o ho
        split_ifs <;> omega
      _ = _ := by rw [← Finset.sum_filter]; simp [exactMultiplicity]
  have hsum1 : (exactMultiplicity s 1).card+(repeated s).card = (used s).card := by
    have hl : (∑ o ∈ used s,
        ((if DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity s o = 1 then 1 else 0)+
          (if 2 ≤ DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity s o then 1 else 0))) = (used s).card := by
      calc
        _ = ∑ _o ∈ used s, 1 := by
          apply Finset.sum_congr rfl
          intro o ho
          have hp := multiplicity_pos s ho
          split_ifs <;> omega
        _ = _ := by simp
    rw [Finset.sum_add_distrib,hrep,← Finset.sum_filter] at hl
    simpa [exactMultiplicity] using hl
  have hsum2 : (exactMultiplicity s 2).card+(exactMultiplicity s 3).card =
      (repeated s).card := by
    have hl : (∑ o ∈ used s,
        ((if DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity s o = 2 then 1 else 0)+
          (if DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity s o = 3 then 1 else 0))) =
        ∑ o ∈ used s, if 2 ≤ DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity s o then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro o ho
      have hp := multiplicity_pos s ho
      have hb := hthree o ho
      split_ifs <;> omega
    rw [Finset.sum_add_distrib,hrep,← Finset.sum_filter,← Finset.sum_filter] at hl
    simpa [exactMultiplicity] using hl
  exact ⟨hthree,by omega,by omega,by omega⟩

variable {R : ℝ} (C : ActualCompetitor R) (D : Data C.centers C.block)

theorem actual_counts (hp : Parent C.owners.card D.size) :
    Allowed C.owners.card D.size (used (C.edgeOwner D)).card
      (repeated (C.edgeOwner D)).card := by
  have hk : D.size ≤ 10 := by rcases hp with h|h|h|h <;> omega
  have htotal := used_add_repeated_le (C.edgeOwner D)
  have hfirst := C.actual_paid_bound D
  have hsecond := C.actual_half_paid_bound D
  have hpi := Real.pi_gt_d20
  norm_num at hpi
  have hfR : (56548 : ℝ) < 3486*(used (C.edgeOwner D)).card+
      1950*(repeated (C.edgeOwner D)).card+1864*C.owners.card := by
    nlinarith only [hfirst,hpi]
  have hsR : (47123 : ℝ) < 3675*(used (C.edgeOwner D)).card+
      1960*(repeated (C.edgeOwner D)).card+1165*C.owners.card := by
    nlinarith only [hsecond,hpi]
  let K : Fin 11 := ⟨(used (C.edgeOwner D)).card,by omega⟩
  let M : Fin 11 := ⟨(repeated (C.edgeOwner D)).card,by omega⟩
  have accepted : PatternBounds C.owners.card D.size :=
    @of_decide_eq_true _ (PatternBounds.decision _ _) (checked hp)
  exact accepted K M htotal
    (used_eq_size_of_no_repeat (C.edgeOwner D))
    (by exact_mod_cast hfR) (by exact_mod_cast hsR)

theorem actual_cycle_counts (hp : Parent C.owners.card D.size) :
    Allowed C.owners.card D.size (used (C.supportCycleIndex D)).card
      (repeated (C.supportCycleIndex D)).card := by
  have he := counts_equiv (C.edgeOwner D) C.ownerCycleEquiv.symm
  change (used (C.supportCycleIndex D)).card = (used (C.edgeOwner D)).card ∧
    (repeated (C.supportCycleIndex D)).card = (repeated (C.edgeOwner D)).card at he
  rw [he.1,he.2]
  exact actual_counts C D hp

theorem actual_cycle_histogram (hp : Parent C.owners.card D.size) :
    (∀ o ∈ used (C.supportCycleIndex D), DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity (C.supportCycleIndex D) o ≤ 3) ∧
    (exactMultiplicity (C.supportCycleIndex D) 1).card =
      (used (C.supportCycleIndex D)).card-(repeated (C.supportCycleIndex D)).card ∧
    (exactMultiplicity (C.supportCycleIndex D) 2).card =
      (repeated (C.supportCycleIndex D)).card-
        (D.size-(used (C.supportCycleIndex D)).card-(repeated (C.supportCycleIndex D)).card) ∧
    (exactMultiplicity (C.supportCycleIndex D) 3).card =
      D.size-(used (C.supportCycleIndex D)).card-(repeated (C.supportCycleIndex D)).card :=
  histogram_of_excess (C.supportCycleIndex D) (allowed_excess (actual_cycle_counts C D hp))




end
end DiskCovering.N27.Lower.Classification.SupportPatternBounds
