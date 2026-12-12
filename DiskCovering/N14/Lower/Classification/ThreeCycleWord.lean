module

public import DiskCovering.N14.Lower.Classification.FourCycleWord

@[expose] public section

/-! Three distinct changes labelled by the edges of a triangle force
three complete consecutive blocks. This is a theorem about arbitrary
finite words; it does not enumerate diagrams or point placements. -/
namespace DiskCovering.N14.Lower.Classification.ThreeCycleWord

def next (i : Fin 3) : Fin 3 := ⟨(i.val+1)%3, by omega⟩

private theorem next_0 : next 0=1 := by decide +kernel
private theorem next_1 : next 1=2 := by decide +kernel
private theorem next_2 : next 2=0 := by decide +kernel

private theorem index_cases : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by
  decide +kernel

structure Data (α : Type*) (B : ℕ) where
  label : Fin 3 → α
  injective : Function.Injective label
  word : ℕ → α
  position : Fin 3 → ℕ
  distinct : Function.Injective position
  lt : ∀ j, position j < B
  cut : position 2 = 0
  initial : word 0 = label 0
  constant : ∀ i, 0 < i → i < B → ( ∀ j, position j ≠ i) → word (i-1) = word i
  transition : ∀ j : Fin 3, j ≠ 2 → 
    (word (position j-1) = label j ∧ word (position j) = label (next j)) ∨ 
    (word (position j-1) = label (next j) ∧ word (position j) = label j)

namespace Data
variable {α : Type*} {B : ℕ} (T : Data α B)

theorem positive {j : Fin 3} (hj : j ≠ 2) : 0 < T.position j := by
  have hn : T.position j ≠ 0 := by
    intro he
    apply hj
    apply T.distinct
    rw [he, T.cut]
  omega

theorem constant_between (a b : ℕ) (hab : a ≤ b) (hb : b < B)
    (hguard : ∀ j : Fin 3, ¬(a < T.position j ∧ T.position j ≤ b)) :
    T.word a = T.word b := by
  apply DiskCovering.N14.Lower.Classification.FourCycleWord.interval_constant T.word a b hab
  intro i hi hib
  apply T.constant i (by omega) (by omega)
  intro j hj
  exact hguard j (by rw [hj]; exact ⟨hi, hib⟩)

theorem ordered : 0 < T.position 0 ∧ T.position 0 < T.position 1 ∧ T.position 1 < B := by
  have hp0 := T.positive (by decide : (0 : Fin 3) ≠ 2)
  have hp1 := T.positive (by decide : (1 : Fin 3) ≠ 2)
  have hne := T.distinct.ne (by decide : (0 : Fin 3) ≠ 1)
  refine ⟨hp0, ?_, T.lt 1⟩
  by_contra hn
  have h10 : T.position 1 < T.position 0 := by omega
  have hc : T.word (T.position 1-1) = T.label 0 := by
    rw [← T.initial]
    symm
    apply T.constant_between 0 (T.position 1-1) (Nat.zero_le _)
      (by have := T.lt 1; omega)
    intro j
    rcases index_cases j with rfl | rfl | rfl <;> (try simp only [T.cut]) <;> omega
  rcases T.transition 1 (by decide) with ht|ht
  · have he := T.injective (hc.symm.trans ht.1)
    norm_num [Fin.ext_iff] at he
  · have he := T.injective (hc.symm.trans ht.1)
    norm_num [next_0,next_1,next_2,Fin.ext_iff] at he

theorem at_first : T.word (T.position 0) = T.label 1 := by
  have ho := T.ordered
  have hc : T.word (T.position 0-1) = T.label 0 := by
    rw [← T.initial]
    symm
    apply T.constant_between 0 (T.position 0-1) (Nat.zero_le _) (by omega)
    intro j
    rcases index_cases j with rfl | rfl | rfl <;> (try simp only [T.cut]) <;> omega
  rcases T.transition 0 (by decide) with ht|ht
  · simpa only [next_0,next_1,next_2] using ht.2
  · have he := T.injective (hc.symm.trans ht.1)
    norm_num [next_0,next_1,next_2,Fin.ext_iff] at he

theorem at_second : T.word (T.position 1) = T.label 2 := by
  have ho := T.ordered
  have hc : T.word (T.position 1-1) = T.label 1 := by
    rw [← T.at_first]
    symm
    apply T.constant_between (T.position 0) (T.position 1-1) (by omega) (by omega)
    intro j
    rcases index_cases j with rfl | rfl | rfl <;> (try simp only [T.cut]) <;> omega
  rcases T.transition 1 (by decide) with ht|ht
  · simpa only [next_0,next_1,next_2] using ht.2
  · have he := T.injective (hc.symm.trans ht.1)
    norm_num [next_0,next_1,next_2,Fin.ext_iff] at he

def start (j : Fin 3) : ℕ := if j.val = 0 then 0 else if j.val = 1 then T.position 0
  else T.position 1
def stop (j : Fin 3) : ℕ := if j.val = 0 then T.position 0 else if j.val = 1 then T.position 1
  else B
def count (j : Fin 3) : ℕ := T.stop j-T.start j
def lengths : List ℕ := [T.count 0, T.count 1, T.count 2]

theorem bounds (j : Fin 3) : T.start j < T.stop j ∧ T.stop j ≤ B := by
  have ho := T.ordered
  rcases index_cases j with rfl | rfl | rfl <;> norm_num [start, stop] <;> omega

theorem count_positive (j : Fin 3) : 0 < T.count j := by
  have h := T.bounds j
  dsimp only [count]
  omega

theorem count_sum : T.count 0+T.count 1+T.count 2 = B := by
  have ho := T.ordered
  norm_num [count, start, stop]
  omega

theorem block_constant (j : Fin 3) (i : ℕ) (hi : T.start j ≤ i ∧ i < T.stop j) :
    T.word i = T.label j := by
  have ho := T.ordered
  have hbase : T.word (T.start j) = T.label j := by
    rcases index_cases j with rfl | rfl | rfl <;> norm_num [start]
    · exact T.initial
    · exact T.at_first
    · exact T.at_second
  rw [← hbase]
  symm
  apply T.constant_between (T.start j) i hi.1 (hi.2.trans_le (T.bounds j).2)
  intro k
  rcases index_cases j with rfl | rfl | rfl <;> rcases index_cases k with rfl | rfl | rfl <;> norm_num [start, stop, T.cut] at hi ⊢ <;> omega

/-- Once a physical argument bounds all three blocks by four, their
lengths are 3, 4, 4 in a cyclic order. There is no graph census in this step. -/
theorem lengths_344 (hB : B = 11) (hmax : ∀ j : Fin 3, T.count j ≤ 4) :
    (T.count 0 = 3 ∧ T.count 1 = 4 ∧ T.count 2 = 4) ∨ 
    (T.count 0 = 4 ∧ T.count 1 = 3 ∧ T.count 2 = 4) ∨ 
    (T.count 0 = 4 ∧ T.count 1 = 4 ∧ T.count 2 = 3) := by
  have hs := T.count_sum
  have h0 := hmax 0
  have h1 := hmax 1
  have h2 := hmax 2
  omega

end Data
end DiskCovering.N14.Lower.Classification.ThreeCycleWord
