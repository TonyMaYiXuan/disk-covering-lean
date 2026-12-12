module

public import DiskCovering.N14.Lower.Classification.ThreeCycleWord

@[expose] public section

/-! Canonical re-cutting of the actual three-block word. The unique block
of length three is first; the same cyclic permutation relabels all inner
labels and their guard edges. The resulting guard positions are 0,3,7 on
the original eleven-owner circle, without deleting or padding any owner. -/
namespace DiskCovering.N14.Lower.Classification.Normalization344
open DiskCovering.N14.Lower.Classification.ThreeCycleWord

private theorem index_cases : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 := by
  decide +kernel

def rotate (j k : Fin 3) : Fin 3 := ⟨(j.val+k.val)%3,by omega⟩

def rotateEquiv (j : Fin 3) : Fin 3≃Fin 3 where
  toFun := rotate j
  invFun k := ⟨(k.val+3-j.val)%3,by omega⟩
  left_inv k := by apply Fin.ext; rcases index_cases j with rfl | rfl | rfl <;> rcases index_cases k with rfl | rfl | rfl <;> decide
  right_inv k := by apply Fin.ext; rcases index_cases j with rfl | rfl | rfl <;> rcases index_cases k with rfl | rfl | rfl <;> decide

theorem rotate_next (j k : Fin 3) : rotate j (DiskCovering.N14.Lower.Classification.ThreeCycleWord.next k)=
    DiskCovering.N14.Lower.Classification.ThreeCycleWord.next (rotate j k) := by
  rcases index_cases j with rfl | rfl | rfl <;> rcases index_cases k with rfl | rfl | rfl <;> decide

def start (k : Fin 3) : ℕ := if k.val=0 then 0 else if k.val=1 then 3 else 7
def stop (k : Fin 3) : ℕ := if k.val=0 then 3 else if k.val=1 then 7 else 11
def block (i : ℕ) : Fin 3 := if i<3 then 0 else if i<7 then 1 else 2

theorem block_bounds (i : ℕ) (hi : i<11) : start (block i) ≤ i ∧ i<stop (block i) := by
  by_cases h3 : i<3
  · simp [block, h3, start, stop]
  · by_cases h7 : i<7
    · have h : 3 ≤ i ∧ i<7 := by omega
      simpa [block,h3,h7,start,stop] using h
    · have h : 7 ≤ i ∧ i<11 := by omega
      simpa [block,h3,h7,start,stop] using h

variable {α : Type*} (T : DiskCovering.N14.Lower.Classification.ThreeCycleWord.Data α 11)

def Pattern (j : Fin 3) : Prop :=
  ∀ k : Fin 3,T.count (rotate j k)=if k.val=0 then 3 else 4

theorem short_exists (hmax : ∀k : Fin 3,T.count k ≤ 4) : ∃j,Pattern T j := by
  rcases T.lengths_344 rfl hmax with h|h|h
  · refine ⟨0,?_⟩
    intro k
    rcases index_cases k with rfl | rfl | rfl
    · simpa [rotate] using h.1
    · simpa [rotate] using h.2.1
    · simpa [rotate] using h.2.2
  · refine ⟨1,?_⟩
    intro k
    rcases index_cases k with rfl | rfl | rfl
    · simpa [rotate] using h.2.1
    · simpa [rotate] using h.2.2
    · simpa [rotate] using h.1
  · refine ⟨2,?_⟩
    intro k
    rcases index_cases k with rfl | rfl | rfl
    · simpa [rotate] using h.2.2
    · simpa [rotate] using h.1
    · simpa [rotate] using h.2.1

theorem position_cases (j : Fin 3) (hj : Pattern T j) :
    (j=0 ∧ T.position 0=3 ∧ T.position 1=7) ∨
    (j=1 ∧ T.position 0=4 ∧ T.position 1=7) ∨
    (j=2 ∧ T.position 0=4 ∧ T.position 1=8) := by
  have h0 := hj 0
  have h1 := hj 1
  have h2 := hj 2
  have ho := T.ordered
  rcases index_cases j with rfl | rfl | rfl <;>
    norm_num [rotate,ThreeCycleWord.Data.count,ThreeCycleWord.Data.start,
      ThreeCycleWord.Data.stop] at h0 h1 h2 ⊢ <;> omega

/-- Every index of every new block maps back into its corresponding
original full block, including either possible crossing of the seam. -/
theorem reindexed_interval (j : Fin 3) (hj : Pattern T j) (k : Fin 3)
    (i : ℕ) (hi : start k ≤ i ∧ i<stop k) :
    T.start (rotate j k) ≤ (T.start j+i)%11 ∧
      (T.start j+i)%11<T.stop (rotate j k) := by
  rcases position_cases T j hj with ⟨rfl,h0,h1⟩|⟨rfl,h0,h1⟩|⟨rfl,h0,h1⟩
  all_goals
    rcases index_cases k with rfl | rfl | rfl <;>
      norm_num [start,stop,rotate,ThreeCycleWord.Data.start,
        ThreeCycleWord.Data.stop,h0,h1,Fin.ext_iff] at hi ⊢ <;> omega

theorem reindexed_word (j : Fin 3) (hj : Pattern T j)
    (i : ℕ) (hi : i<11) :
    T.word ((T.start j+i)%11)=T.label (rotate j (block i)) :=
  T.block_constant (rotate j (block i)) ((T.start j+i)%11)
    (reindexed_interval T j hj (block i) i (block_bounds i hi))

/-- Edge k follows new inner k, hence its guard is at 3,7,0. -/
theorem guard_after (j : Fin 3) (hj : Pattern T j) (k : Fin 3) :
    (T.position (rotate j k)+11-T.start j)%11=stop k%11 := by
  have cut_at (i : Fin 3) (hi : i.val=2) : T.position i=0 := by
    have he : i=2 := Fin.ext hi
    rw [he]
    exact T.cut
  rcases position_cases T j hj with ⟨rfl,h0,h1⟩|⟨rfl,h0,h1⟩|⟨rfl,h0,h1⟩
  all_goals
    rcases index_cases k with rfl | rfl | rfl <;>
      norm_num [stop,rotate,ThreeCycleWord.Data.start,h0,h1,Fin.ext_iff]
  all_goals rw [cut_at _ rfl]

/-- In the original earFaces convention, the left guard of block k is
the preceding inner edge. Its three positions are exactly 0,3,7. -/
theorem guard_before (j : Fin 3) (hj : Pattern T j) (k : Fin 3) :
    (T.position (rotate j ⟨(k.val+2)%3,by omega⟩)+11-T.start j)%11=start k := by
  have h := guard_after T j hj ⟨(k.val+2)%3,by omega⟩
  rcases index_cases k with rfl | rfl | rfl <;> simpa [start,stop] using h

theorem cut_lt (j : Fin 3) : T.start j<11 :=
  (T.bounds j).1.trans_le (T.bounds j).2

theorem reindex_injective (j : Fin 3) :
    Function.Injective (fun i : Fin 11 => (T.start j+i.val)%11) := by
  intro a b hab
  change (T.start j+a.val)%11=(T.start j+b.val)%11 at hab
  have ha := a.isLt
  have hb := b.isLt
  have hc := cut_lt T j
  apply Fin.ext
  omega

/-- This is the complete finite normal-form record needed by the actual
owner/site constructor. All source word positions remain present. -/
theorem normal_form (hmax : ∀k : Fin 3,T.count k ≤ 4) :
    ∃j : Fin 3,Pattern T j ∧
      (∀i<11,T.word ((T.start j+i)%11)=T.label (rotate j (block i))) ∧
      (∀k : Fin 3,(T.position (rotate j k)+11-T.start j)%11=stop k%11) := by
  obtain ⟨j,hj⟩ := short_exists T hmax
  exact ⟨j,hj,reindexed_word T j hj,guard_after T j hj⟩

end DiskCovering.N14.Lower.Classification.Normalization344
