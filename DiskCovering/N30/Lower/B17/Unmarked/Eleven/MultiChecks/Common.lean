module

public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.MultiBox.Zero11MultiBox
meta import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.MultiBox.Zero11MultiBox

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Eleven.MultiChecks.ZeroElevenMultiFast
open DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket Rings.RingMesh DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase
open scoped Fin.NatCast

def rates := DiskCovering.N30.Lower.B17.Unmarked.ZeroCapCatalog.eleven
def ratesArr := rates.toArray
def rateIndex := book rates
def words11Aligned : List (Code 11 × Array Nat × List (Motion 11 × Nat)) :=
  (digits 11 17).map fun ds =>
    let w : Code 11 := digitCode ds
    (w, Array.ofFn (fun j : Fin 11 => advance w j + 1), alignments w)

def single (cs : Cells) (i : Fin 11) : Prop := {i.val, (i+1).val, (i+2).val} ∈ cs
def double (cs : Cells) (i : Fin 11) : Prop := ∃ f ∈ cs, i.val ∈ f ∧ (i+3).val ∈ f
instance (cs : Cells) (i : Fin 11) : Decidable (single cs i) := by unfold single; infer_instance
instance (cs : Cells) (i : Fin 11) : Decidable (double cs i) := by unfold double; infer_instance

def longAt (cs : Cells) (w : Code 11) : Prop :=
  ∃ i : Fin 11, let a := advance w i; let b := advance w (i+1); let c := advance w (i+2); let d := advance w (i+3)
    (single cs i ∧ 6 ≤ a+b+c) ∨ (double cs i ∧ 6 ≤ a+b+c+d)
instance (cs : Cells) (w : Code 11) : Decidable (longAt cs w) := by unfold longAt; infer_instance

def singleMask (cs : Cells) : Array Bool := Array.ofFn (fun i : Fin 11 => decide (single cs i))
def doubleMask (cs : Cells) : Array Bool := Array.ofFn (fun i : Fin 11 => decide (double cs i))

def longAtFast (sMask dMask : Array Bool) (w : Code 11) : Bool :=
  (List.finRange 11).any fun i =>
    let a := advance w i; let b := advance w (i+1); let c := advance w (i+2); let d := advance w (i+3)
    (sMask.getD i.val false && decide (6 ≤ a+b+c)) || (dMask.getD i.val false && decide (6 ≤ a+b+c+d))

theorem longAtFast_eq (cs : Cells) (w : Code 11) :
    longAtFast (singleMask cs) (doubleMask cs) w = decide (longAt cs w) := by
  have hs : ∀ i : Fin 11, (singleMask cs).getD i.val false = decide (single cs i) := fun i => by
    unfold singleMask
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]
  have hd : ∀ i : Fin 11, (doubleMask cs).getD i.val false = decide (double cs i) := fun i => by
    unfold doubleMask
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  unfold longAtFast longAt
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.or_eq_true, Bool.and_eq_true, hs, hd, decide_eq_true_eq]

def scanFast (m : Fin 664) : Bool :=
  let fs := eleven m
  let tax := DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase.fee m
  let scs := shellCaps 11 fs
  if 2 ≤ scs.card then
    let cs := capsList 11 fs
    let c := core m
    let inner := innerArr m
    let edges := adjEdges m
    let sMask := singleMask scs
    let dMask := doubleMask scs
    let mb := DiskCovering.N30.Lower.B17.Unmarked.ZeroBoxLookup.byModel Certificates.Eleven.MultiBox.Zero11MultiBox.rows m.val
    words11Aligned.all fun wa =>
      if admissibleFast inner edges wa.2.1 then
        (requests rateIndex cs wa.2.2).any (available ratesArr fs wa.1 tax.1 tax.2) ||
        (longAtFast sMask dMask wa.1 || mb.any (DiskCovering.N30.Lower.B17.Unmarked.ZeroBoxLookup.admissible c wa.1))
      else true
  else true

end DiskCovering.N30.Lower.B17.Unmarked.Eleven.MultiChecks.ZeroElevenMultiFast
