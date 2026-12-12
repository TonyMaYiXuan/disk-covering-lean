module

public import DiskCovering.N29.Lower.Residual.Nine.EarChordCenter
public import DiskCovering.N29.Lower.Residual.Nine.EarChordBellman
public import DiskCovering.N29.Lower.Residual.Nine.EarAreaDefaults
public import DiskCovering.N29.Lower.Residual.Nine.EarBankFast
meta import DiskCovering.N29.Lower.Residual.Nine.EarChordCenter
meta import DiskCovering.N29.Lower.Residual.Nine.EarChordBellman
meta import DiskCovering.N29.Lower.Residual.Nine.EarAreaDefaults
meta import DiskCovering.N29.Lower.Residual.Nine.EarBankFast

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle
open Bridge.Receiver.BridgeLeaf (Slot)
open DiskCovering.N29.Lower.Classification Classification.OriginalArea DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area Area.Complex
open scoped Classical BigOperators

def entry (two : Bool) (b : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source) (j : ℕ) (w : Slot→ℕ) :=
  match DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.lookup b j with
  | none => false
  | some (k,_) => if k=DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Kind.area then (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.integerRow b j).any (fun (p : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Kind × Array ℤ) =>
      if wallet (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.allowance two) w p.2 standard then true else
        decide (accounting w ∧ twoOwners w) && check (goal two) w p.2 standard) else true

def all (two : Bool) (b : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source) :=
  let W:=(DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.count two)).toArray
  (List.range W.size).all (fun i=>entry two b i (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read (W.getD i [])))

@[no_expose] private def allowFalseQ : Lower.NativeKernel.Q :=
  Lower.Classification.NativeBridge.ofRat (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.allowance false)

@[no_expose] private def allowTrueQ : Lower.NativeKernel.Q :=
  Lower.Classification.NativeBridge.ofRat (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.allowance true)

@[no_expose] private def goalFalseQ : Lower.NativeKernel.Q :=
  Lower.Classification.NativeBridge.ofRat (goal false)

@[no_expose] private def goalTrueQ : Lower.NativeKernel.Q :=
  Lower.Classification.NativeBridge.ofRat (goal true)

private theorem allowQ_den_pos (two : Bool) : 0 < (if two then allowTrueQ else allowFalseQ).den := by
  cases two
  · exact Lower.Classification.NativeBridge.ofRat_den_pos _
  · exact Lower.Classification.NativeBridge.ofRat_den_pos _

private theorem allowQ_toRat (two : Bool) :
    Lower.Classification.NativeBridge.toRat (if two then allowTrueQ else allowFalseQ) =
      DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.allowance two := by
  cases two
  · change Lower.Classification.NativeBridge.toRat allowFalseQ = DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.allowance false
    exact Lower.Classification.NativeBridge.toRat_ofRat _
  · change Lower.Classification.NativeBridge.toRat allowTrueQ = DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.allowance true
    exact Lower.Classification.NativeBridge.toRat_ofRat _

private theorem goalQ_den_pos (two : Bool) : 0 < (if two then goalTrueQ else goalFalseQ).den := by
  cases two
  · exact Lower.Classification.NativeBridge.ofRat_den_pos _
  · exact Lower.Classification.NativeBridge.ofRat_den_pos _

private theorem goalQ_toRat (two : Bool) :
    Lower.Classification.NativeBridge.toRat (if two then goalTrueQ else goalFalseQ) = goal two := by
  cases two
  · change Lower.Classification.NativeBridge.toRat goalFalseQ = goal false
    exact Lower.Classification.NativeBridge.toRat_ofRat _
  · change Lower.Classification.NativeBridge.toRat goalTrueQ = goal true
    exact Lower.Classification.NativeBridge.toRat_ofRat _

@[no_expose] def entryFast (two : Bool) (b : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source) (j : ℕ) (w : Slot→ℕ) : Bool :=
  match DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.lookup b j with
  | none => false
  | some (k,_) => if k=DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Kind.area then
      let tbl := DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w
      let wArr := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toWArr w
      let tblArr := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toTblArr tbl
      let wiOK := DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.withinStandardFast w
      let allowQ := if two then allowTrueQ else allowFalseQ
      let goalQ := if two then goalTrueQ else goalFalseQ
      (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.integerRow b j).any fun (p : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Kind × Array ℤ) =>
        if DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.walletFast allowQ p.2 DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.standardPhInt then true
        else
          decide (accounting w ∧ twoOwners w) &&
          DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.checkFastWith goalQ w tbl wArr tblArr DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.standardPhCos DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.standardPhSin
            DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.standardPhInt wiOK p.2
    else true

theorem entry_of_fast {two : Bool} {b : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source} {j : ℕ} {w : Slot→ℕ}
    (h : entryFast two b j w = true) : entry two b j w = true := by
  unfold entryFast at h
  unfold entry
  cases hl : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.lookup b j with
  | none => simp [hl] at h
  | some kp =>
    rcases kp with ⟨k, payload⟩
    simp only [hl] at h ⊢
    by_cases hk : k = DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Kind.area
    · simp only [hk, ite_true] at h ⊢
      cases hr : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.integerRow b j with
      | none => simp [hr] at h
      | some p =>
        simp only [hr, Option.any_some] at h ⊢
        set tbl := DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w
        set allowQ := if two then allowTrueQ else allowFalseQ
        set goalQ := if two then goalTrueQ else goalFalseQ
        have hwalEq : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.walletFast allowQ p.2 DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.standardPhInt =
            wallet (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.allowance two) w p.2 standard :=
          DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.walletFast_eq allowQ (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.allowance two)
            (allowQ_den_pos two) (allowQ_toRat two)
            w p.2 DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.standard DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.standardPhInt DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.standardPhInt_den_pos DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.standardPhInt_toRat
        by_cases hw1 : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.walletFast allowQ p.2 DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.standardPhInt = true
        · have hw1' : wallet (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.allowance two) w p.2 standard = true := hwalEq.symm.trans hw1
          simp [hw1']
        · have hw1' : wallet (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.allowance two) w p.2 standard = false :=
            hwalEq.symm.trans (Bool.eq_false_iff.mpr hw1)
          simp only [hw1, Bool.false_eq_true, ite_false] at h
          simp only [hw1', Bool.false_eq_true, ite_false]
          obtain ⟨hacc, hchk⟩ := Bool.and_eq_true_iff.mp h
          exact Bool.and_eq_true_iff.mpr ⟨hacc,
            DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.check_of_fastWith_standard goalQ (goal two) (goalQ_den_pos two) (goalQ_toRat two)
              (rfl : tbl = DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toWArr_getD w)
              (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toTblArr_getD tbl) DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.standardPhCos_getD DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.standardPhSin_getD
              DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.standardPhInt_den_pos DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.standardPhInt_toRat rfl hchk⟩
    · simp only [hk, ite_false] at h ⊢

end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle
