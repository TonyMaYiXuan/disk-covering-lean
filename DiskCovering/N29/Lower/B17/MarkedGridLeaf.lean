module

public import DiskCovering.N29.Lower.B17.MarkedGridData
meta import DiskCovering.N29.Lower.B17.MarkedGridData

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.MarkedLedger.Chart
open Geometry.Basic (length)
open DiskCovering.N29.Lower.B17.B17Unit22.RadialExtra DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle

def digit (k stride : Nat) : Fin 4 := ⟨k/stride%4,Nat.mod_lt _ (by decide)⟩
def offset (k : Nat) : Index := ⟨digit k 256,digit k 64,digit k 16,digit k 4,digit k 1⟩
def code (r : ProfileCount) (k : Nat) : Fin 4 :=
  let box := cell (rootWindow r.role r.oldMark r.newMark) (offset k)
  let u : Receipt := ⟨r.role,r.oldMark,r.newMark,box⟩
  if infeasible box then 1 else if phaseImpossible u then 2 else if check u then 3 else 0
def stat (r : ProfileCount) := (List.range 1024).foldl (fun a k => let i := (code r k).val
  a.set! i (a[i]?.getD 0+1)) (Array.replicate 4 0)
def paidCount (w : List Int) (a b : Fin 2) (j : Slot) :=
  let u := receipt w a b j ⟨phaseBand,phaseBand,phaseBand,phaseBand,phaseBand⟩
  ((profileCounts.find? fun r => decide (u.role=r.role ∧ u.oldMark=r.oldMark ∧ u.newMark=r.newMark)).map
    ProfileCount.left).getD 1025
def actualTotal (w : List Int) (a : Fin 2) := ∑ j : Slot,paidCount w a (if a=0 then 1 else 0) j
theorem first_original : (List.range 32).map (code (profileCounts[0]))=first32 ∧
    (let t := receipt [0,2,3,4,5,7,8,10,12,14,17] 0 1 ⟨16,by decide⟩ (rootWindow 1 true false)
     (t.role,t.oldMark,t.newMark)=(1,true,false)) ∧ first32.length=32 := by native_decide
end DiskCovering.N29.Lower.B17.B17Unit22.MarkedLedger.Chart
