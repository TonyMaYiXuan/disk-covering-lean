module

public import DiskCovering.N27.Lower.Classification.Bundle07

@[expose] public section

/-! Exact physical support histograms through multiplicity four.  The
bound follows from the total excess incidence budget, without arranging
equal owners consecutively on the shell cycle. -/
namespace DiskCovering.N27.Lower.Classification.SupportAccounting
open scoped BigOperators

def classCount {k b : ℕ} (owner : Fin k → Fin b) (m : ℕ) : ℕ :=
  ((used owner).filter (fun o => multiplicity owner o = m)).card

theorem classCount_zero_of_bound {k b bound m : ℕ} (owner : Fin k → Fin b)
    (hmax : ∀ o, multiplicity owner o ≤ bound) (hm : bound < m) : classCount owner m = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro o ho
  have he := (Finset.mem_filter.mp ho).2
  have hu := hmax o
  omega

theorem repeated_extra_budget {k b : ℕ} (owner : Fin k → Fin b)
    (o : Fin b) (ho : o ∈ used owner) (hm : 2 ≤ multiplicity owner o) :
    (used owner).card + (repeated owner).card + multiplicity owner o ≤ k + 2 := by
  classical
  have hrep : o ∈ repeated owner := Finset.mem_filter.mpr ⟨ho, hm⟩
  have hlocal (p : Fin b) (hp : p ∈ (used owner).erase o) :
      1 + (if 2 ≤ multiplicity owner p then 1 else 0) ≤ multiplicity owner p := by
    have hpos := multiplicity_pos owner (Finset.mem_erase.mp hp).2
    split_ifs <;> omega
  have hsum := Finset.sum_le_sum hlocal
  have hfilter : ((used owner).erase o).filter (fun p => 2 ≤ multiplicity owner p) =
      (repeated owner).erase o := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase, repeated, and_assoc]
  have hsumbase : (∑ p ∈ (used owner).erase o,
      (1 + if 2 ≤ multiplicity owner p then 1 else 0)) =
      ((used owner).erase o).card + ((repeated owner).erase o).card := by
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, hfilter]
    simp
  rw [hsumbase] at hsum
  have hmSum := Finset.sum_erase_add (used owner) (multiplicity owner) ho
  rw [multiplicity_sum owner] at hmSum
  have hK := Finset.card_erase_add_one ho
  have hM := Finset.card_erase_add_one hrep
  omega

theorem multiplicity_le_four_of_excess {k b : ℕ} (owner : Fin k → Fin b)
    (hexcess : k ≤ (used owner).card + (repeated owner).card + 2) :
    ∀ o, multiplicity owner o ≤ 4 := by
  intro o
  by_cases ho : o ∈ used owner
  · have hp := multiplicity_pos owner ho
    by_cases hm : 2 ≤ multiplicity owner o
    · have h := repeated_extra_budget owner o ho hm
      omega
    · omega
  · rw [multiplicity_zero_of_not_used owner ho]
    decide

theorem sum_indicator_nat {k b : ℕ} (owner : Fin k → Fin b) (m a : ℕ) :
    (∑ o ∈ used owner, if multiplicity owner o = m then a else 0) = classCount owner m * a := by
  rw [← Finset.sum_filter]
  simp [classCount]

theorem sum_indicator_real {k b : ℕ} (owner : Fin k → Fin b) (m : ℕ) (a : ℝ) :
    (∑ o ∈ used owner, if multiplicity owner o = m then a else 0) =
      (classCount owner m : ℝ) * a := by
  rw [← Finset.sum_filter]
  simp [classCount]

theorem classCount_sum {k b : ℕ} (owner : Fin k → Fin b)
    (hmax : ∀ o, multiplicity owner o ≤ 4) :
    classCount owner 1 + classCount owner 2 + classCount owner 3 + classCount owner 4 =
      (used owner).card := by
  have hlocal (o : Fin b) (ho : o ∈ used owner) :
      (if multiplicity owner o = 1 then 1 else 0) +
      (if multiplicity owner o = 2 then 1 else 0) +
      (if multiplicity owner o = 3 then 1 else 0) +
      (if multiplicity owner o = 4 then 1 else 0) = (1 : ℕ) := by
    have hlo := multiplicity_pos owner ho
    have hhi := hmax o
    interval_cases hm : multiplicity owner o <;> norm_num [hm]
  have hsum := Finset.sum_congr rfl hlocal
  simp only [Finset.sum_add_distrib, sum_indicator_nat, Finset.sum_const, smul_eq_mul] at hsum
  omega

theorem classCount_weighted {k b : ℕ} (owner : Fin k → Fin b)
    (hmax : ∀ o, multiplicity owner o ≤ 4) :
    classCount owner 1 + 2 * classCount owner 2 + 3 * classCount owner 3 +
      4 * classCount owner 4 = k := by
  have hlocal (o : Fin b) (ho : o ∈ used owner) :
      (if multiplicity owner o = 1 then 1 else 0) +
      (if multiplicity owner o = 2 then 2 else 0) +
      (if multiplicity owner o = 3 then 3 else 0) +
      (if multiplicity owner o = 4 then 4 else 0) = multiplicity owner o := by
    have hlo := multiplicity_pos owner ho
    have hhi := hmax o
    interval_cases hm : multiplicity owner o <;> norm_num [hm]
  have hsum := Finset.sum_congr rfl hlocal
  simp only [Finset.sum_add_distrib, sum_indicator_nat, multiplicity_sum] at hsum
  omega

theorem classCount_single {k b : ℕ} (owner : Fin k → Fin b) :
    classCount owner 1 = (singles owner).card := rfl

theorem classCount_repeated {k b : ℕ} (owner : Fin k → Fin b)
    (hmax : ∀ o, multiplicity owner o ≤ 4) :
    classCount owner 2 + classCount owner 3 + classCount owner 4 = (repeated owner).card := by
  have hsum := classCount_sum owner hmax
  have hpartition := singles_add_repeated owner
  rw [classCount_single] at hsum
  omega

def fourSlot (m : ℕ) : Fin 4 := ⟨(m - 1) % 4, Nat.mod_lt _ (by decide)⟩

theorem fourSlot_multiplicity {m : ℕ} (hm : 1 ≤ m) (hmax : m ≤ 4) :
    (fourSlot m).val + 1 = m := by
  have hsmall : m - 1 < 4 := by omega
  simp only [fourSlot, Nat.mod_eq_of_lt hsmall]
  omega

theorem fourSlot_active_count {k b : ℕ} (owner : Fin k → Fin b) (o : Fin b)
    (ho : o ∈ used owner) (hmax : multiplicity owner o ≤ 4) :
    0 < classCount owner ((fourSlot (multiplicity owner o)).val + 1) := by
  rw [fourSlot_multiplicity (multiplicity_pos owner ho) hmax]
  exact Finset.card_pos.mpr ⟨o, Finset.mem_filter.mpr ⟨ho, rfl⟩⟩

theorem classPrice_sum {k b : ℕ} (owner : Fin k → Fin b) (price : Fin 4 → ℝ)
    (hmax : ∀ o, multiplicity owner o ≤ 4) :
    (∑ i : Fin k, price (fourSlot (multiplicity owner (owner i)))) =
      (classCount owner 1 : ℝ) * price 0 + 2 * classCount owner 2 * price 1 +
      3 * classCount owner 3 * price 2 + 4 * classCount owner 4 * price 3 := by
  rw [← DiskCovering.N27.Lower.Classification.HalfIncidenceAccounting.sum_fibers owner
    (fun i => price (fourSlot (multiplicity owner (owner i))))]
  have hfiber (o : Fin b) (ho : o ∈ used owner) :
      (∑ i ∈ Finset.univ.filter (fun i => owner i = o),
        price (fourSlot (multiplicity owner (owner i)))) =
      (multiplicity owner o : ℝ) * price (fourSlot (multiplicity owner o)) := by
    calc
      _ = ∑ _i ∈ Finset.univ.filter (fun i => owner i = o),
          price (fourSlot (multiplicity owner o)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [(Finset.mem_filter.mp hi).2]
      _ = _ := by simp [multiplicity]
  rw [Finset.sum_congr rfl hfiber]
  have hlocal (o : Fin b) (ho : o ∈ used owner) :
      (multiplicity owner o : ℝ) * price (fourSlot (multiplicity owner o)) =
        (if multiplicity owner o = 1 then price 0 else 0) +
        (if multiplicity owner o = 2 then 2 * price 1 else 0) +
        (if multiplicity owner o = 3 then 3 * price 2 else 0) +
        (if multiplicity owner o = 4 then 4 * price 3 else 0) := by
    have hlo := multiplicity_pos owner ho
    have hhi := hmax o
    interval_cases hm : multiplicity owner o <;>
      norm_num [hm, fourSlot]
  rw [Finset.sum_congr rfl hlocal]
  simp only [Finset.sum_add_distrib, sum_indicator_real]
  ring

end DiskCovering.N27.Lower.Classification.SupportAccounting

namespace DiskCovering.N27.Lower.Classification.HalfIncidenceAccounting
open DiskCovering.N27.Lower.Classification.SupportAccounting
open scoped BigOperators

theorem paid_bound_four {k b : ℕ} (owner : Fin k → Fin b)
    (next : Equiv.Perm (Fin k)) (eta common outer : Fin b → ℝ)
    (endpoint vertex : Fin k → ℝ) (mass extra cO : ℝ) (price : Fin 4 → ℝ) (hk : 0 < k)
    (hmax : ∀ o, multiplicity owner o ≤ 4)
    (hbudget : Real.pi * mass ≤ direction owner eta common endpoint +
      (∑ o : Fin b, outer o) + (∑ i : Fin k, vertex i) + extra)
    (hpoint : ∀ i, contribution owner next eta common outer endpoint vertex i <
      price (fourSlot (multiplicity owner (owner i))))
    (houter : ∀ o ∉ used owner, outer o ≤ cO) :
    Real.pi * mass < (classCount owner 1 : ℝ) * price 0 +
      2 * classCount owner 2 * price 1 + 3 * classCount owner 3 * price 2 +
      4 * classCount owner 4 * price 3 + ((b : ℝ) - (used owner).card) * cO + extra := by
  classical
  have hstrict : (∑ i : Fin k, contribution owner next eta common outer endpoint vertex i) <
      ∑ i : Fin k, price (fourSlot (multiplicity owner (owner i))) := by
    apply Finset.sum_lt_sum
    · exact fun i hi => (hpoint i).le
    · exact ⟨⟨0, hk⟩, Finset.mem_univ _, hpoint _⟩
  rw [contribution_sum, classPrice_sum owner price hmax] at hstrict
  have hout : (∑ o ∈ Finset.univ \ used owner, outer o) ≤
      ((Finset.univ \ used owner).card : ℝ) * cO := by
    calc
      _ ≤ ∑ _o ∈ Finset.univ \ used owner, cO := by
        apply Finset.sum_le_sum
        intro o ho
        exact houter o (Finset.mem_sdiff.mp ho).2
      _ = _ := by simp
  have hsplit : (∑ o : Fin b, outer o) =
      (∑ o ∈ used owner, outer o) + ∑ o ∈ Finset.univ \ used owner, outer o := by
    rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ _)]
    ring
  have hcard : (Finset.univ \ used owner).card + (used owner).card = b := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (used owner))
  have hcardR : ((Finset.univ \ used owner).card : ℝ) + (used owner).card = b := by
    exact_mod_cast hcard
  rw [hsplit] at hbudget
  have hco : ((Finset.univ \ used owner).card : ℝ) * cO =
      ((b : ℝ) - (used owner).card) * cO := by
    rw [← hcardR]
    ring
  linarith

end DiskCovering.N27.Lower.Classification.HalfIncidenceAccounting
