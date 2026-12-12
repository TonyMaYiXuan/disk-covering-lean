module

public import Mathlib.Data.Finset.Pi
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic

@[expose] public section

/-! A finite generator for bounded nonnegative compositions.  Only
prefixes whose remaining sum is feasible are generated.  Completeness
is proved for arbitrary lengths and totals, before any actual catalogue
is checked. -/
namespace DiskCovering.Exact.Root.BoundedCompositions
open scoped BigOperators

def words (cap : ℕ) : (length : ℕ) → ℕ → Finset (Fin length → ℕ)
  | 0,total => if total=0 then {Fin.elim0} else ∅
  | n+1,total => (Finset.range (min cap total+1)).biUnion (fun first =>
      (words cap n (total-first)).image (Fin.cons first))

theorem mem_words (cap n total : ℕ) (w : Fin n → ℕ) :
    w∈words cap n total ↔ (∀ j,w j≤cap) ∧ ∑ j,w j=total := by
  induction n generalizing total with
  | zero =>
      have he : w=Fin.elim0 := by funext i;exact Fin.elim0 i
      subst w
      by_cases ht : total=0 <;> simp [words,ht,eq_comm]
  | succ n ih =>
      constructor
      · intro hw
        obtain ⟨a,ha,hw⟩ := Finset.mem_biUnion.mp hw
        obtain ⟨t,ht,hwt⟩ := Finset.mem_image.mp hw
        have ha' : a≤cap ∧ a≤total := by
          have h := Finset.mem_range.mp ha
          omega
        obtain ⟨hbound,hsum⟩ := (ih (total-a) t).mp ht
        subst w
        constructor
        · intro j
          refine Fin.cases ?_ (fun i => ?_) j
          · simpa using ha'.1
          · simpa using hbound i
        · rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero,Fin.cons_succ,hsum,Nat.add_sub_of_le ha'.2]
      · rintro ⟨hbound,hsum⟩
        have ht : w 0≤total := by
          rw [Fin.sum_univ_succ] at hsum
          omega
        have htail : (fun j : Fin n => w j.succ)∈words cap n (total-w 0) := by
          apply (ih _ _).mpr
          constructor
          · intro j;exact hbound j.succ
          · rw [Fin.sum_univ_succ] at hsum
            omega
        refine Finset.mem_biUnion.mpr ⟨w 0,Finset.mem_range.mpr (by
          have := hbound 0;omega),Finset.mem_image.mpr ⟨_,htail,?_⟩⟩
        funext j
        refine Fin.cases ?_ (fun i => ?_) j <;> rfl

def «prefix» {n : ℕ} (w : Fin n → ℕ) (m : ℕ) : ℕ :=
  ∑ j,if j.val<m then w j else 0

@[simp] theorem prefix_zero {n : ℕ} (w : Fin n → ℕ) : «prefix» w 0=0 := by
  simp [«prefix»]

theorem prefix_succ {n : ℕ} (w : Fin n → ℕ) (m : ℕ) (hm : m<n) :
    «prefix» w (m+1)=«prefix» w m+w ⟨m,hm⟩ := by
  have he (j : Fin n) : (if j.val<m+1 then w j else 0)=
      (if j.val<m then w j else 0)+(if j=⟨m,hm⟩ then w ⟨m,hm⟩ else 0) := by
    by_cases hlt : j.val<m
    · have hne : j≠⟨m,hm⟩ := by intro h;have hv := congrArg Fin.val h;dsimp at hv;omega
      simp only [ite_eq_left hlt,ite_eq_left (show j.val<m+1 by omega),ite_eq_right hne,add_zero]
    · by_cases heq : j=⟨m,hm⟩
      · subst j;simp
      · have hne : j.val≠m := fun hv => heq (Fin.ext hv)
        have hge : ¬j.val<m+1 := by omega
        simp only [ite_eq_right hlt,ite_eq_right hge,ite_eq_right heq,Nat.zero_add]
  simp only [«prefix»,he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem prefix_length {n : ℕ} (w : Fin n → ℕ) : «prefix» w n=∑ j,w j := by
  simp only [«prefix»,Fin.isLt,ite_true]

def checkAllWords (cap : ℕ) : (n : ℕ) → ℕ → ((Fin n → ℕ) → Bool) → Bool
  | 0,total,p => if total=0 then p Fin.elim0 else true
  | n+1,total,p =>
    (List.range (min cap total+1)).all (fun first =>
      checkAllWords cap n (total-first) (fun tail => p (Fin.cons first tail)))

theorem checkAllWords_eq (cap n total : ℕ) (p : (Fin n → ℕ) → Bool) :
    checkAllWords cap n total p=true ↔ ∀ w∈words cap n total,p w=true := by
  revert total p
  induction n with
  | zero =>
    intro total p
    by_cases h0 : total=0
    · subst h0
      simp only [checkAllWords,words,↓reduceIte,Finset.mem_singleton,forall_eq]
    · simp [checkAllWords,words,h0]
  | succ n ih =>
    intro total p
    simp only [checkAllWords,words,List.all_eq_true,List.mem_range,
      Finset.mem_biUnion,Finset.mem_range,Finset.mem_image]
    constructor
    · rintro h w ⟨first,hfirst,tail,htail,rfl⟩
      exact (ih (total-first) _).mp (h first hfirst) tail htail
    · intro h first hfirst
      exact (ih (total-first) _).mpr fun tail htail =>
        h (Fin.cons first tail) ⟨first,hfirst,tail,htail,rfl⟩

end DiskCovering.Exact.Root.BoundedCompositions
