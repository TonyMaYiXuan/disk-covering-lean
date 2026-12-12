module

public import DiskCovering.N29.Lower.B17.MarkedGridLeaf
meta import DiskCovering.N29.Lower.B17.MarkedGridLeaf

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.MarkedLedger.Chart
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.B17.B17Unit22.RadialExtra DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle
theorem counts : profileCounts.length=8 ∧ (profileCounts.map ProfileCount.left).sum=4660 ∧
    profileCounts.all (fun r => decide (stat r=#[r.left,r.empty,r.sweep,r.paid]))=true := by native_decide

theorem placements : Fan.B17Unit22.FanFine.radialWords.all (fun r => decide (∀ a : Fin 2,
    (r.index,27+a.val,actualTotal r.word a)∈actualCounts ∧
    actualTotal r.word a = if a=0 then 16381 else 16305))=true := by native_decide
def measured (w : List Int) (a b : Fin 2) (j : Slot) :=
  let u := receipt w a b j ⟨phaseBand,phaseBand,phaseBand,phaseBand,phaseBand⟩
  ((profileCounts.find? fun r => decide (u.role=r.role ∧ u.oldMark=r.oldMark ∧ u.newMark=r.newMark)).map
    (fun r => (stat r)[0]?.getD 1025)).getD 1025

private theorem find_getD {α β : Type} (table : List α) (f : α → Bool) (u v : α → β) (fallback : β)
    (agree : ∀ row ∈ table, u row = v row) :
    ((table.find? f).map u).getD fallback = ((table.find? f).map v).getD fallback := by
  cases h : table.find? f with
  | none => rfl
  | some row => exact agree row (List.mem_of_find?_eq_some h)

attribute [local irreducible] stat profileCounts in
theorem measured_eq (w : List Int) (a b : Fin 2) (j : Slot) : measured w a b j=paidCount w a b j := by
  let u := receipt w a b j ⟨phaseBand,phaseBand,phaseBand,phaseBand,phaseBand⟩
  let f (r : ProfileCount) := decide (u.role=r.role ∧ u.oldMark=r.oldMark ∧ u.newMark=r.newMark)
  change ((profileCounts.find? f).map (fun r=> (stat r)[0]?.getD 1025)).getD 1025 =
    ((profileCounts.find? f).map ProfileCount.left).getD 1025
  apply find_getD
  intro row mem
  have verified := of_decide_eq_true (List.all_eq_true.mp counts.2.2 row mem)
  calc
    (stat row)[0]?.getD 1025 = (#[row.left,row.empty,row.sweep,row.paid] : Array Nat)[0]?.getD 1025 :=
      congrArg (fun arr : Array Nat => arr[0]?.getD 1025) verified
    _ = row.left := rfl
def measuredTotal (w : List Int) (a : Fin 2) := ∑ j : Slot,measured w a (if a=0 then 1 else 0) j
def censusResidual {n : Nat} (w : List Int) (d : Fin n→Point) (l : Fin 29 ↪ Fin n) (i : Nat) :=
  gridResidual w d l ∧ ∀ a : Fin 2, (i,27+a.val,measuredTotal w a)∈actualCounts ∧
    measuredTotal w a=if a=0 then 16381 else 16305
theorem certified {n : Nat} {w : List Int} {d : Fin n→Point} {l : Fin 29 ↪ Fin n} {i : Nat}
    (special : Fan.B17Unit22.FanFine.isRadial w i=true) (g : gridResidual w d l) : censusResidual w d l i := by
  obtain ⟨r,mem,m⟩ := List.any_eq_true.mp special
  obtain ⟨ix,word,_⟩ := of_decide_eq_true m
  refine ⟨g,?_⟩
  intro a
  have eq : measuredTotal w a=actualTotal w a := by simp only [measuredTotal,actualTotal,measured_eq]
  rw [eq,←ix,←word]
  exact (of_decide_eq_true (List.all_eq_true.mp placements r mem)) a
end DiskCovering.N29.Lower.B17.B17Unit22.MarkedLedger.Chart
