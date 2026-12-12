module

public import DiskCovering.Geometry.FiniteComplex.FiniteRingWord

@[expose] public section

/-! Exact consecutive runs of a monotone, surjective finite word.  The
indices are the prefix counts of the original word; no new ordering or
list of occurrences is postulated.  The dependent sum of all runs is
bijective with the original positions, including the cyclic predecessor
at each run boundary. -/

namespace DiskCovering.N20.Lower.Classification.NormalForms.WordRuns

open Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators
noncomputable section

variable {m k : ℕ} (word : Fin m → Fin k)

theorem prefix_le_length (j : ℕ) : orderedWordPrefix word j ≤ m := by
  classical
  have h := Finset.card_le_card
    (Finset.filter_subset (fun i : Fin m => (word i).val < j) Finset.univ)
  simpa only [orderedWordPrefix,Finset.card_univ,Fintype.card_fin] using h

theorem prefix_step_lt (hmono : Monotone word) (hsurj : Function.Surjective word)
    (j : Fin k) : orderedWordPrefix word j.val < orderedWordPrefix word (j.val+1) := by
  obtain ⟨i,hi⟩ := hsurj j
  obtain ⟨hl,hu⟩ := (orderedWord_at_run hmono i j).mp hi
  omega

def runLength (j : Fin k) : ℕ :=
  orderedWordPrefix word (j.val+1)-orderedWordPrefix word j.val

theorem runLength_pos (hmono : Monotone word) (hsurj : Function.Surjective word)
    (j : Fin k) : 0 < runLength word j := by
  have h := prefix_step_lt word hmono hsurj j
  unfold runLength
  omega

theorem prefix_lt_length (hmono : Monotone word) (hsurj : Function.Surjective word)
    (j : Fin k) : orderedWordPrefix word j.val < m :=
  lt_of_lt_of_le (prefix_step_lt word hmono hsurj j) (prefix_le_length word _)

/-- Original position of an offset within a run. -/
def index (hmono : Monotone word) (hsurj : Function.Surjective word)
    (j : Fin k) (t : Fin (runLength word j)) : Fin m :=
  ⟨orderedWordPrefix word j.val+t.val,by
    have ht := t.isLt
    have hs := prefix_step_lt word hmono hsurj j
    have hm := prefix_le_length word (j.val+1)
    dsimp only [runLength] at ht
    omega⟩

@[simp] theorem index_val (hmono : Monotone word) (hsurj : Function.Surjective word)
    (j : Fin k) (t : Fin (runLength word j)) :
    (index word hmono hsurj j t).val=orderedWordPrefix word j.val+t.val := rfl

theorem word_index (hmono : Monotone word) (hsurj : Function.Surjective word)
    (j : Fin k) (t : Fin (runLength word j)) :
    word (index word hmono hsurj j t)=j := by
  apply (orderedWord_at_run hmono _ j).mpr
  have ht := t.isLt
  have hs := prefix_step_lt word hmono hsurj j
  dsimp only [runLength] at ht
  simp only [index_val]
  omega

theorem index_injective (hmono : Monotone word) (hsurj : Function.Surjective word)
    (j : Fin k) : Function.Injective (index word hmono hsurj j) := by
  intro t u h
  apply Fin.ext
  have hv := congrArg Fin.val h
  simp only [index_val] at hv
  omega

theorem index_exists (hmono : Monotone word) (hsurj : Function.Surjective word)
    (i : Fin m) : ∃ t : Fin (runLength word (word i)),
      index word hmono hsurj (word i) t=i := by
  obtain ⟨hl,hu⟩ := (orderedWord_at_run hmono i (word i)).mp rfl
  let t : Fin (runLength word (word i)) := ⟨i.val-orderedWordPrefix word (word i).val,by
    dsimp only [runLength]
    omega⟩
  refine ⟨t,?_⟩
  apply Fin.ext
  simp only [index_val]
  dsimp only [t]
  omega

/-- The runs partition all original positions without duplication. -/
def positionsEquiv (hmono : Monotone word) (hsurj : Function.Surjective word) :
    (Σ j : Fin k,Fin (runLength word j)) ≃ Fin m :=
  Equiv.ofBijective (fun jt => index word hmono hsurj jt.1 jt.2) (by
    constructor
    · rintro ⟨j,t⟩ ⟨l,u⟩ he
      have hj : j=l := by
        have h := congrArg word he
        simpa only [word_index] using h
      subst l
      have ht : t=u := index_injective word hmono hsurj j he
      subst u
      rfl
    · intro i
      obtain ⟨t,ht⟩ := index_exists word hmono hsurj i
      exact ⟨⟨word i,t⟩,ht⟩)

theorem sum_runLength (hmono : Monotone word) (hsurj : Function.Surjective word) :
    (∑ j : Fin k,runLength word j)=m := by
  have h := Fintype.card_congr (positionsEquiv word hmono hsurj)
  simpa only [Fintype.card_sigma,Fintype.card_fin] using h

def first (hmono : Monotone word) (hsurj : Function.Surjective word) (j : Fin k) : Fin m :=
  index word hmono hsurj j ⟨0,runLength_pos word hmono hsurj j⟩

def last (hmono : Monotone word) (hsurj : Function.Surjective word) (j : Fin k) : Fin m :=
  index word hmono hsurj j
    ⟨runLength word j-1,Nat.sub_lt (runLength_pos word hmono hsurj j) (by decide)⟩

@[simp] theorem first_val (hmono : Monotone word) (hsurj : Function.Surjective word)
    (j : Fin k) : (first word hmono hsurj j).val=orderedWordPrefix word j.val := by
  simp only [first,index_val,Nat.add_zero]

@[simp] theorem last_val (hmono : Monotone word) (hsurj : Function.Surjective word)
    (j : Fin k) : (last word hmono hsurj j).val=orderedWordPrefix word (j.val+1)-1 := by
  simp only [last,index_val]
  have hs := prefix_step_lt word hmono hsurj j
  dsimp only [runLength]
  omega

theorem word_first (hmono : Monotone word) (hsurj : Function.Surjective word)
    (j : Fin k) : word (first word hmono hsurj j)=j := word_index word hmono hsurj j _

theorem word_last (hmono : Monotone word) (hsurj : Function.Surjective word)
    (j : Fin k) : word (last word hmono hsurj j)=j := word_index word hmono hsurj j _

theorem previous_of_pos (i : Fin m) (hi : 0 < i.val) :
    (finRotate m).symm i=⟨i.val-1,by have := i.isLt; omega⟩ := by
  apply (finRotate m).injective
  simp only [Equiv.apply_symm_apply]
  apply Fin.ext
  rw [finRotate_val]
  simp [show i.val-1+1=i.val by omega,Nat.mod_eq_of_lt i.isLt]

theorem previous_of_zero (i : Fin m) (hi : i.val=0) :
    (finRotate m).symm i=⟨m-1,by have := i.isLt; omega⟩ := by
  apply (finRotate m).injective
  simp only [Equiv.apply_symm_apply]
  apply Fin.ext
  rw [finRotate_val]
  have hm : 0 < m := by have := i.isLt; omega
  simp [hi,show m-1+1=m by omega]

/-- Every step inside a run keeps exactly the same label. -/
theorem internal_predecessor (hmono : Monotone word) (i : Fin m) (j : Fin k)
    (hword : word i=j) (hinside : orderedWordPrefix word j.val < i.val) :
    word ((finRotate m).symm i)=j := by
  have hi : 0 < i.val := by omega
  rw [previous_of_pos i hi]
  apply (orderedWord_at_run hmono _ j).mpr
  obtain ⟨_,hu⟩ := (orderedWord_at_run hmono i j).mp hword
  change orderedWordPrefix word j.val ≤ i.val-1 ∧
    i.val-1 < orderedWordPrefix word (j.val+1)
  omega

/-- The predecessor of the first position in a run is the last position
in the previous run, with the first run wrapping to the final run. -/
theorem first_predecessor (hmono : Monotone word) (hsurj : Function.Surjective word)
    (j : Fin k) : (finRotate m).symm (first word hmono hsurj j)=
      last word hmono hsurj ((finRotate k).symm j) := by
  by_cases hj : j.val=0
  · have hf : (first word hmono hsurj j).val=0 := by
      rw [first_val,hj,(orderedWordPrefix_ends word).1]
    rw [previous_of_zero _ hf,previous_of_zero j hj]
    apply Fin.ext
    rw [last_val]
    have hk : 0 < k := Nat.zero_lt_of_lt j.isLt
    simp only [show k-1+1=k by omega,(orderedWordPrefix_ends word).2]
  · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj
    let p : Fin k := ⟨j.val-1,by have := j.isLt; omega⟩
    have hp : p.val+1=j.val := by dsimp only [p]; omega
    have hpref := prefix_step_lt word hmono hsurj p
    rw [hp] at hpref
    have hf : 0 < (first word hmono hsurj j).val := by
      rw [first_val]
      omega
    rw [previous_of_pos _ hf,previous_of_pos j hjpos]
    apply Fin.ext
    rw [last_val]
    simp only [first_val]
    have he : j.val-1+1=j.val := by omega
    rw [he]

theorem word_first_predecessor (hmono : Monotone word)
    (hsurj : Function.Surjective word) (j : Fin k) :
    word ((finRotate m).symm (first word hmono hsurj j))=(finRotate k).symm j := by
  rw [first_predecessor]
  exact word_last word hmono hsurj _

/-- The guard is the unique position at which the label changes. -/
theorem predecessor_changes_iff_first (hmono : Monotone word)
    (hsurj : Function.Surjective word) (hk : 2 ≤ k) (i : Fin m) :
    word ((finRotate m).symm i) ≠ word i ↔ i=first word hmono hsurj (word i) := by
  constructor
  · intro hchange
    have hlo := ((orderedWord_at_run hmono i (word i)).mp rfl).1
    by_cases he : orderedWordPrefix word (word i).val=i.val
    · apply Fin.ext
      simpa only [first_val] using he.symm
    · have hs : orderedWordPrefix word (word i).val < i.val := by omega
      exact False.elim (hchange (internal_predecessor word hmono i (word i) rfl hs))
  · intro hi
    let j := word i
    have hj : i=first word hmono hsurj j := hi
    have hlabel : word ((finRotate m).symm i)=(finRotate k).symm j := by
      rw [hj]
      exact word_first_predecessor word hmono hsurj j
    rw [hlabel]
    change (finRotate k).symm j ≠ j
    intro he
    have hn := congrArg (finRotate k) he
    rw [Equiv.apply_symm_apply] at hn
    have hv := congrArg Fin.val hn
    rw [finRotate_val] at hv
    have hjlt := j.isLt
    by_cases hlast : j.val+1=k
    · rw [hlast,Nat.mod_self] at hv
      omega
    · rw [Nat.mod_eq_of_lt (show j.val+1<k by omega)] at hv
      omega

/-- Finite lists used to collect the original cap data within each run. -/
def block (hmono : Monotone word) (hsurj : Function.Surjective word)
    (j : Fin k) : List (Fin m) := List.ofFn (index word hmono hsurj j)

@[simp] theorem block_length (hmono : Monotone word) (hsurj : Function.Surjective word)
    (j : Fin k) : (block word hmono hsurj j).length=runLength word j := by
  simp [block]

theorem block_nonempty (hmono : Monotone word) (hsurj : Function.Surjective word)
    (j : Fin k) : block word hmono hsurj j ≠ [] := by
  intro he
  have h := congrArg List.length he
  rw [block_length,List.length_nil] at h
  have := runLength_pos word hmono hsurj j
  omega

theorem mem_block_iff (hmono : Monotone word) (hsurj : Function.Surjective word)
    (j : Fin k) (i : Fin m) : i ∈ block word hmono hsurj j ↔ word i=j := by
  classical
  simp only [block,List.mem_ofFn]
  constructor
  · rintro ⟨t,ht⟩
    rw [← ht]
    exact word_index word hmono hsurj j t
  · intro hi
    obtain ⟨t,ht⟩ := index_exists word hmono hsurj i
    subst j
    exact ⟨t,ht⟩

/-- Positions after the guard at the start of a run.  In the actual
mixed word these, and only these, are the BBI cap positions. -/
def capIndex (hmono : Monotone word) (hsurj : Function.Surjective word)
    (j : Fin k) (t : Fin (runLength word j-1)) : Fin m :=
  index word hmono hsurj j ⟨t.val+1,by
    have ht := t.isLt
    have hp := runLength_pos word hmono hsurj j
    omega⟩

@[simp] theorem capIndex_val (hmono : Monotone word) (hsurj : Function.Surjective word)
    (j : Fin k) (t : Fin (runLength word j-1)) :
    (capIndex word hmono hsurj j t).val=orderedWordPrefix word j.val+t.val+1 := by
  simp only [capIndex,index_val]
  omega

theorem capIndex_labels (hmono : Monotone word) (hsurj : Function.Surjective word)
    (j : Fin k) (t : Fin (runLength word j-1)) :
    word (capIndex word hmono hsurj j t)=j ∧
      word ((finRotate m).symm (capIndex word hmono hsurj j t))=j := by
  have hj : word (capIndex word hmono hsurj j t)=j :=
    word_index word hmono hsurj j _
  refine ⟨hj,internal_predecessor word hmono _ j hj ?_⟩
  rw [capIndex_val]
  omega

theorem capIndex_ne_first (hmono : Monotone word) (hsurj : Function.Surjective word)
    (j : Fin k) (t : Fin (runLength word j-1)) :
    capIndex word hmono hsurj j t ≠ first word hmono hsurj j := by
  intro he
  have hv := congrArg Fin.val he
  simp only [capIndex_val,first_val] at hv
  omega

theorem capIndex_injective (hmono : Monotone word) (hsurj : Function.Surjective word)
    (j : Fin k) : Function.Injective (capIndex word hmono hsurj j) := by
  intro t u he
  apply Fin.ext
  have hv := congrArg Fin.val he
  simp only [capIndex_val] at hv
  omega

/-- Every original face position is its run's guard or a unique cap
position; in particular no face can be omitted by the run extraction. -/
theorem position_cases (hmono : Monotone word) (hsurj : Function.Surjective word)
    (i : Fin m) : i=first word hmono hsurj (word i) ∨
      ∃ t : Fin (runLength word (word i)-1),capIndex word hmono hsurj (word i) t=i := by
  obtain ⟨hl,hu⟩ := (orderedWord_at_run hmono i (word i)).mp rfl
  by_cases he : i.val=orderedWordPrefix word (word i).val
  · left
    apply Fin.ext
    simpa only [first_val] using he
  · right
    have hstrict : orderedWordPrefix word (word i).val < i.val := by omega
    let t : Fin (runLength word (word i)-1) :=
      ⟨i.val-orderedWordPrefix word (word i).val-1,by
        dsimp only [runLength]
        omega⟩
    refine ⟨t,?_⟩
    apply Fin.ext
    rw [capIndex_val]
    dsimp only [t]
    omega

def capPositions (hmono : Monotone word) (hsurj : Function.Surjective word)
    (j : Fin k) : List (Fin m) := List.ofFn (capIndex word hmono hsurj j)

@[simp] theorem capPositions_length (hmono : Monotone word)
    (hsurj : Function.Surjective word) (j : Fin k) :
    (capPositions word hmono hsurj j).length=runLength word j-1 := by
  simp [capPositions]

theorem mem_capPositions_iff (hmono : Monotone word) (hsurj : Function.Surjective word)
    (j : Fin k) (i : Fin m) : i ∈ capPositions word hmono hsurj j ↔
      word i=j ∧ i ≠ first word hmono hsurj j := by
  classical
  simp only [capPositions,List.mem_ofFn]
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨(capIndex_labels word hmono hsurj j t).1,
      capIndex_ne_first word hmono hsurj j t⟩
  · rintro ⟨hj,hne⟩
    rcases position_cases word hmono hsurj i with hf | ⟨t,ht⟩
    · exact False.elim (hne (by simpa only [hj] using hf))
    · subst j
      exact ⟨t,ht⟩

theorem sum_capPositions_length (hmono : Monotone word)
    (hsurj : Function.Surjective word) :
    (∑ j : Fin k,(capPositions word hmono hsurj j).length)+k=m := by
  have hlen (j : Fin k) : (runLength word j-1)+1=runLength word j := by
    have h := runLength_pos word hmono hsurj j
    omega
  calc
    _ = (∑ j : Fin k,((runLength word j-1)+1)) := by
      simp [capPositions_length,Finset.sum_add_distrib]
    _ = ∑ j : Fin k,runLength word j := Finset.sum_congr rfl (fun j _ => hlen j)
    _ = m := sum_runLength word hmono hsurj

end
end DiskCovering.N20.Lower.Classification.NormalForms.WordRuns
