module

public import DiskCovering.N29.Lower.Residual.Bridge.TwinData
public import DiskCovering.Exact.Interval.IntervalArithmetic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
meta import DiskCovering.N29.Lower.Residual.Bridge.TwinData
meta import DiskCovering.Exact.Interval.IntervalArithmetic

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins
open scoped BigOperators Classical
noncomputable section

abbrev Kind := Fin 3
def rim (t : Kind) := 6+t.val
abbrev Node (t : Kind) := Fin (8+t.val)
abbrev Face (t : Kind) := Fin (8+t.val)
def left (t : Kind) : Node t := ⟨rim t,by dsimp [rim];omega⟩
def right (t : Kind) : Node t := ⟨rim t+1,by dsimp [rim];omega⟩
def atRim (t : Kind) (k : ℕ) : Node t := ⟨k%rim t,by
  have b := Nat.mod_lt k (show 0<rim t by dsimp [rim];omega)
  change k % (6 + t.val) < 8 + t.val
  dsimp [rim] at b
  omega⟩
def triple (t : Kind) (j : Face t) : Fin 3→Node t :=
  if j.val<rim t then ![if j.val<3 then left t else right t,atRim t j.val,atRim t (j.val+1)]
  else if j.val=rim t then ![left t,right t,atRim t 0]
  else ![right t,left t,atRim t 3]
def vertices (t : Kind) (j : Face t) := Finset.univ.image (triple t j)
theorem simple : ∀ t : Kind,Function.Injective (vertices t) ∧
    (∀ j,Function.Injective (triple t j)) ∧
    ((Finset.univ : Finset (Face t)).filter (fun j => left t∈vertices t j)).card=5 ∧
    ((Finset.univ : Finset (Face t)).filter (fun j => right t∈vertices t j)).card=5+t.val := by native_decide

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins
