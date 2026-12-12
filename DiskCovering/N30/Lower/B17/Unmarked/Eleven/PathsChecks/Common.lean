module

public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase
public import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroBoxRows
meta import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase
meta import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroBoxRows

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Eleven.PathsChecks.ZeroElevenPathsCore
open Model.ZeroBoxRows
open scoped Fin.NatCast

def coreArr : Array (List Leaves.K9.LeafNineTariff.Triangle) :=
  Array.ofFn (fun m : Fin 664 => DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase.core m)

def valid (b : Box) := decide (b.model < 664) && check 11 (DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase.core (b.model : Fin 664)) b

def validFast (b : Box) : Bool :=
  if b.model < 664 then check 11 (coreArr.getD b.model []) b else false

theorem validFast_eq (b : Box) : validFast b = valid b := by
  unfold validFast valid
  by_cases h : b.model < 664
  · rw [ite_eq_left h, decide_eq_true h, Bool.true_and]
    unfold coreArr
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left h, Option.getD_some]
    congr 2
    exact Fin.ext (Nat.mod_eq_of_lt h).symm
  · rw [ite_eq_right h, decide_eq_false h, Bool.false_and]

end DiskCovering.N30.Lower.B17.Unmarked.Eleven.PathsChecks.ZeroElevenPathsCore
