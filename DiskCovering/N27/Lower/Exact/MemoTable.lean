module

public import Mathlib.Tactic

@[expose] public section

/-! A pure, proved memo table. Search is only an optimization. The returned
entry's exact key is checked; a missing key computes the original value.
Thus neither sortedness nor successful search is a logical assumption.
Every stored value is computed from its input once, by the sole provider.
-/
namespace DiskCovering.Exact.MemoTable

def seek (keys : Array Nat) (key : Nat) : Nat → Nat → Nat → Option Nat
  | 0,_,_ => none
  | fuel+1,lo,hi =>
      if lo<hi then
        let middle := (lo+hi)/2
        if h : middle<keys.size then
          if keys[middle]'h=key then some middle
          else if keys[middle]'h<key then seek keys key fuel (middle+1) hi
          else seek keys key fuel lo middle
        else none
      else none

structure Table {α : Type} (compute : Nat → α) where
  keys : Array Nat
  values : Array α
  size_eq : values.size=keys.size
  correct : ∀ i : Fin keys.size, values[i.val]'(by rw [size_eq]; exact i.isLt)=compute keys[i.val]

def build {α : Type} (keys : Array Nat) (compute : Nat → α) : Table compute where
  keys := keys
  values := keys.map compute
  size_eq := by simp only [Array.size_map]
  correct := by intro i; simp only [Array.getElem_map]

/-- The mask dictionary is sorted once, independently of all word DAGs. -/
def prepared {α : Type} (keys : Array Nat) (compute : Nat → α) : Table compute :=
  build ((keys.toList.mergeSort (fun a b => decide (a≤b))).toArray) compute

def Table.lookup {α : Type} {compute : Nat → α} (t : Table compute) (key : Nat) : α :=
  match seek t.keys key (t.keys.size+1) 0 t.keys.size with
  | none => compute key
  | some i =>
      if hi : i<t.keys.size then
        if hk : t.keys[i]'hi=key then
          t.values[i]'(by rw [t.size_eq]; exact hi)
        else compute key
      else compute key

theorem Table.lookup_eq {α : Type} {compute : Nat → α} (t : Table compute) (key : Nat) :
    t.lookup key=compute key := by
  unfold Table.lookup
  split
  · rfl
  · rename_i i hs
    split
    next hi =>
      split
      next hk => simpa only [hk] using t.correct ⟨i,hi⟩
      next hk => rfl
    next hi => rfl

end DiskCovering.Exact.MemoTable
