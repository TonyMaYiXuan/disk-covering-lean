module

public import DiskCovering.N27.Lower.B16.K8.Area.Mount
public import DiskCovering.N27.Lower.B16.Elimination.EightTargets
public import DiskCovering.N27.Lower.Classification.SupportWordEncoding
public import Std.Data.HashMap

@[expose] public section

namespace DiskCovering.N27.Lower.B16.K8.Area.Classification.B16AreaEight

open Elimination.Residual.B16EightRelabel Elimination.Residual.B16EightTargets

def supportOf (w : List Nat) (j : Fin 8) := own ((w.take j.val).sum)
def keyOf (u : Support) := (List.finRange 8).foldl (fun n j => 16*n+(u j).val) 0

def choiceFrame (n : Nat) : Data :=
  ⟨decide (n/256%2=1),own (n/16),decide (n/8%2=1),slot n⟩

structure Choice where
  id : Nat
  mount : Data
  deriving DecidableEq, Repr

def candidate (db : Std.HashMap Nat Nat) (u : Support) : Option Choice :=
  (List.finRange 16).findSome? fun j =>
    let reverse := decide (8≤j.val)
    let s := slot j.val
    let idx := if reverse then slot (j.val+7) else s
    let d : Data := ⟨reverse,u idx,reverse,s⟩
    let normalized := fun k => ownerInv d (u (edge d k))
    (db.get? (keyOf normalized)).map (fun n => ⟨n/512,compose d (choiceFrame n)⟩)

def Choice.test (c : Choice) (shapes : List Shape) (u : Support) : Bool :=
  if _h : c.id<158 then
    match shapes[c.id]? with
    | none => false
    | some p => decide (Mounted p c.mount u)
  else if h : c.id-158<6 then
    decide (0<c.id-158 ∧ Relabels c.mount (Elimination.Residual.B16EightTargets.support ⟨c.id-158,h⟩) u)
  else false

def necessary (w : List Nat) : Bool :=
  decide (8≤(DiskCovering.N27.Lower.Classification.SupportAccounting.used (supportOf w)).card ∧
    ∀ i : Fin 8, w.getD i.val 0+w.getD (nextShell i).val 0≤6)

def acceptedWord (db : Std.HashMap Nat Nat) (ps : List Shape) (w : List Nat) : Bool :=
  !necessary w || ((candidate db (supportOf w)).any (fun c => c.test ps (supportOf w)))

theorem accepted_choice (db : Std.HashMap Nat Nat) (ps : List Shape) (w : List Nat)
    (hn : necessary w=true) (ok : acceptedWord db ps w=true) :
    ∃ c : Choice, c.test ps (supportOf w)=true := by
  cases h : candidate db (supportOf w) with
  | none => simp [acceptedWord,hn,h] at ok
  | some c => exact ⟨c,by simpa [acceptedWord,hn,h] using ok⟩

end DiskCovering.N27.Lower.B16.K8.Area.Classification.B16AreaEight
