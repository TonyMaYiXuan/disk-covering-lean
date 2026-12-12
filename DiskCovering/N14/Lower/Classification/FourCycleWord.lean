module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Four distinct changes, each using one edge of a labelled four-cycle,
force one complete ordered tour of that cycle. This finite word lemma is
independent of geometric embedding, face enumeration or numerical data. -/
namespace DiskCovering.N14.Lower.Classification.FourCycleWord

def next (i : Fin 4) : Fin 4 := ⟨(i.val+1)%4, by omega⟩

theorem interval_constant {α : Type*} (w : ℕ → α) (a b : ℕ) (hab : a ≤ b)
    (hstep : ∀ i, a < i → i ≤ b → w (i-1) = w i) : w a = w b := by
  induction b generalizing a with
  | zero => 
      have ha : a = 0 := by omega
      subst a
      rfl
  | succ b ih => 
      by_cases he : a = b+1
      · rw [he]
      have hprev := ih a (by omega) (fun i hi hj => hstep i hi (by omega))
      have hlast := hstep (b+1) (by omega) le_rfl
      simpa only [Nat.add_sub_cancel] using hprev.trans hlast

private theorem next_0 : next 0=1 := by decide +kernel
private theorem next_1 : next 1=2 := by decide +kernel
private theorem next_2 : next 2=3 := by decide +kernel
private theorem next_3 : next 3=0 := by decide +kernel

private theorem index_cases : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  decide +kernel

structure Data (α : Type*) (B : ℕ) where
  label : Fin 4 → α
  injective : Function.Injective label
  word : ℕ → α
  position : Fin 4 → ℕ
  distinct : Function.Injective position
  lt : ∀ j, position j < B
  cut : position 3 = 0
  initial : word 0 = label 0
  constant : ∀ i, 0 < i → i < B → ( ∀ j, position j ≠ i) → word (i-1) = word i
  transition : ∀ j : Fin 4, j ≠ 3 → 
    (word (position j-1) = label j ∧ word (position j) = label (next j)) ∨ 
    (word (position j-1) = label (next j) ∧ word (position j) = label j)

namespace Data
variable {α : Type*} {B : ℕ} (T : Data α B)

theorem positive {j : Fin 4} (hj : j ≠ 3) : 0 < T.position j := by
  have hn : T.position j ≠ 0 := by
    intro he
    apply hj
    apply T.distinct
    rw [he, T.cut]
  omega

theorem constant_between (a b : ℕ) (hab : a ≤ b) (hb : b < B)
    (hguard : ∀ j : Fin 4, ¬(a < T.position j ∧ T.position j ≤ b)) :
    T.word a = T.word b := by
  apply interval_constant T.word a b hab
  intro i hi hib
  apply T.constant i (by omega) (by omega)
  intro j hj
  exact hguard j (by rw [hj]; exact ⟨hi, hib⟩)

theorem first_before_others : T.position 0 < T.position 1 ∧ T.position 0 < T.position 2 := by
  have hp0 := T.positive (by decide : (0 : Fin 4) ≠ 3)
  have hp1 := T.positive (by decide : (1 : Fin 4) ≠ 3)
  have hp2 := T.positive (by decide : (2 : Fin 4) ≠ 3)
  have h01 := T.distinct.ne (by decide : (0 : Fin 4) ≠ 1)
  have h02 := T.distinct.ne (by decide : (0 : Fin 4) ≠ 2)
  have hmin : T.position 0 ≤ min (T.position 1) (T.position 2) := by
    by_contra hn
    have hsmall : min (T.position 1) (T.position 2) < T.position 0 := by omega
    let p := min (T.position 1) (T.position 2)
    have hp : 0 < p := lt_min hp1 hp2
    have hpB : p < B := (min_le_left _ _).trans_lt (T.lt 1)
    have hc : T.word (p-1) = T.label 0 := by
      rw [← T.initial]
      symm
      apply T.constant_between 0 (p-1) (Nat.zero_le _) (by omega)
      intro j
      rcases index_cases j with rfl | rfl | rfl | rfl <;> (try simp only [T.cut])
      · dsimp [p] at *
        omega
      · have hh : p ≤ T.position 1 := min_le_left _ _
        omega
      · have hh : p ≤ T.position 2 := min_le_right _ _
        omega
      · omega
    by_cases h12 : T.position 1 ≤ T.position 2
    · have he : p = T.position 1 := min_eq_left h12
      rw [he] at hc
      rcases T.transition 1 (by decide) with ht|ht
      · have hh := T.injective (hc.symm.trans ht.1)
        norm_num [Fin.ext_iff] at hh
      · have hh := T.injective (hc.symm.trans ht.1)
        norm_num [next_0,next_1,next_2,next_3,Fin.ext_iff] at hh
    · have he : p = T.position 2 := min_eq_right (by omega)
      rw [he] at hc
      rcases T.transition 2 (by decide) with ht|ht
      · have hh := T.injective (hc.symm.trans ht.1)
        norm_num [Fin.ext_iff] at hh
      · have hh := T.injective (hc.symm.trans ht.1)
        norm_num [next_0,next_1,next_2,next_3,Fin.ext_iff] at hh
  have hm1 := (le_min_iff.mp hmin).1
  have hm2 := (le_min_iff.mp hmin).2
  constructor <;> omega

theorem at_first : T.word (T.position 0) = T.label 1 := by
  have hp := T.positive (by decide : (0 : Fin 4) ≠ 3)
  have ho := T.first_before_others
  have hc : T.word (T.position 0-1) = T.label 0 := by
    rw [← T.initial]
    symm
    apply T.constant_between 0 (T.position 0-1) (Nat.zero_le _) (by have := T.lt 0; omega)
    intro j
    rcases index_cases j with rfl | rfl | rfl | rfl <;> (try simp only [T.cut]) <;> omega
  rcases T.transition 0 (by decide) with ht|ht
  · simpa only [next_0,next_1,next_2,next_3] using ht.2
  · have he := T.injective (hc.symm.trans ht.1)
    norm_num [next_0,next_1,next_2,next_3,Fin.ext_iff] at he

theorem second_before_third : T.position 1 < T.position 2 := by
  have ho := T.first_before_others
  have h12 := T.distinct.ne (by decide : (1 : Fin 4) ≠ 2)
  by_contra hn
  have h21 : T.position 2 < T.position 1 := by omega
  have hc : T.word (T.position 2-1) = T.label 1 := by
    rw [← T.at_first]
    symm
    apply T.constant_between (T.position 0) (T.position 2-1) (by omega)
      (by have := T.lt 2; omega)
    intro j
    rcases index_cases j with rfl | rfl | rfl | rfl <;> (try simp only [T.cut]) <;> omega
  rcases T.transition 2 (by decide) with ht|ht
  · have he := T.injective (hc.symm.trans ht.1)
    norm_num [Fin.ext_iff] at he
  · have he := T.injective (hc.symm.trans ht.1)
    norm_num [next_0,next_1,next_2,next_3,Fin.ext_iff] at he

theorem ordered : 0 < T.position 0 ∧ T.position 0 < T.position 1 ∧ 
    T.position 1 < T.position 2 ∧ T.position 2 < B :=
  ⟨T.positive (by decide), T.first_before_others.1, T.second_before_third, T.lt 2⟩

theorem at_second : T.word (T.position 1) = T.label 2 := by
  have ho := T.ordered
  have hc : T.word (T.position 1-1) = T.label 1 := by
    rw [← T.at_first]
    symm
    apply T.constant_between (T.position 0) (T.position 1-1) (by omega) (by omega)
    intro j
    rcases index_cases j with rfl | rfl | rfl | rfl <;> (try simp only [T.cut]) <;> omega
  rcases T.transition 1 (by decide) with ht|ht
  · simpa only [next_0,next_1,next_2,next_3] using ht.2
  · have he := T.injective (hc.symm.trans ht.1)
    norm_num [next_0,next_1,next_2,next_3,Fin.ext_iff] at he

theorem at_third : T.word (T.position 2) = T.label 3 := by
  have ho := T.ordered
  have hc : T.word (T.position 2-1) = T.label 2 := by
    rw [← T.at_second]
    symm
    apply T.constant_between (T.position 1) (T.position 2-1) (by omega) (by omega)
    intro j
    rcases index_cases j with rfl | rfl | rfl | rfl <;> (try simp only [T.cut]) <;> omega
  rcases T.transition 2 (by decide) with ht|ht
  · simpa only [next_0,next_1,next_2,next_3] using ht.2
  · have he := T.injective (hc.symm.trans ht.1)
    norm_num [next_0,next_1,next_2,next_3,Fin.ext_iff] at he

def start (j : Fin 4) : ℕ := if j.val = 0 then 0 else if j.val = 1 then T.position 0
  else if j.val = 2 then T.position 1 else T.position 2
def stop (j : Fin 4) : ℕ := if j.val = 0 then T.position 0 else if j.val = 1 then T.position 1
  else if j.val = 2 then T.position 2 else B
def count (j : Fin 4) : ℕ := T.stop j-T.start j
def lengths : List ℕ := [T.count 0, T.count 1, T.count 2, T.count 3]

theorem bounds (j : Fin 4) : T.start j < T.stop j ∧ T.stop j ≤ B := by
  have ho := T.ordered
  rcases index_cases j with rfl | rfl | rfl | rfl <;> norm_num [start, stop] <;> omega

theorem count_positive (j : Fin 4) : 0 < T.count j := by
  have h := T.bounds j
  dsimp only [count]
  omega

theorem count_sum : T.count 0+T.count 1+T.count 2+T.count 3 = B := by
  have ho := T.ordered
  norm_num [count, start, stop]
  omega

theorem block_constant (j : Fin 4) (i : ℕ) (hi : T.start j ≤ i ∧ i < T.stop j) :
    T.word i = T.label j := by
  have ho := T.ordered
  have hbase : T.word (T.start j) = T.label j := by
    rcases index_cases j with rfl | rfl | rfl | rfl <;> norm_num [start]
    · exact T.initial
    · exact T.at_first
    · exact T.at_second
    · exact T.at_third
  rw [← hbase]
  symm
  apply T.constant_between (T.start j) i hi.1 (hi.2.trans_le (T.bounds j).2)
  intro k
  rcases index_cases j with rfl | rfl | rfl | rfl <;> rcases index_cases k with rfl | rfl | rfl | rfl <;> norm_num [start, stop, T.cut] at hi ⊢ <;> omega

theorem lengths_at (j : Fin 4) : (T.lengths[j.val]?).getD 0 = T.count j := by
  rcases index_cases j with rfl | rfl | rfl | rfl <;> rfl

theorem prefix_start (j : Fin 4) : (T.lengths.take j.val).sum = T.start j := by
  have ho := T.ordered
  rcases index_cases j with rfl | rfl | rfl | rfl <;> norm_num [lengths, count, start, stop] <;> omega

theorem prefix_stop (j : Fin 4) : (T.lengths.take (j.val+1)).sum = T.stop j := by
  have ho := T.ordered
  rcases index_cases j with rfl | rfl | rfl | rfl <;> norm_num [lengths, count, start, stop] <;> omega

end Data
end DiskCovering.N14.Lower.Classification.FourCycleWord
