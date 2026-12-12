module

public import DiskCovering.N29.Lower.Residual.Nine.EarClippedMeasured
public import DiskCovering.N29.Lower.Residual.Nine.EarAreaDefaults
public import DiskCovering.N29.Lower.Residual.Nine.EarBankFast
meta import DiskCovering.N29.Lower.Residual.Nine.EarClippedMeasured
meta import DiskCovering.N29.Lower.Residual.Nine.EarAreaDefaults
meta import DiskCovering.N29.Lower.Residual.Nine.EarBankFast

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped
open Bridge.Receiver.BridgeLeaf (Slot)
open DiskCovering.N29.Lower.Classification Classification.OriginalArea DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area Area.Complex
open scoped BigOperators Classical

def entry (two : Bool) (b : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source) (j : ℕ) (w : Slot→ℕ) : Bool :=
  match DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.lookup b j with
  | none => false
  | some (k,_) => if k=.area then (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.integerRow b j).any (fun p =>
      if wallet DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Loss.allowance w p.2 standard then true else if wallet (allowance two) w p.2 standard then
        decide (accounting w ∧ beforeStrip w) && check (allowance two) w p.2 standard else true) else true

def all (two : Bool) (b : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source) :=
  let l:=(DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words (count two)).toArray
  (List.range l.size).all (fun j => entry two b j (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read (l.getD j [])))

@[no_expose] private def lossAllowQ : Lower.NativeKernel.Q :=
  Lower.Classification.NativeBridge.ofRat DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Loss.allowance

@[no_expose] private def allowFalseQ : Lower.NativeKernel.Q :=
  Lower.Classification.NativeBridge.ofRat (allowance false)

@[no_expose] private def allowTrueQ : Lower.NativeKernel.Q :=
  Lower.Classification.NativeBridge.ofRat (allowance true)

private theorem allowQ_den_pos (two : Bool) : 0 < (if two then allowTrueQ else allowFalseQ).den := by
  cases two
  · exact Lower.Classification.NativeBridge.ofRat_den_pos _
  · exact Lower.Classification.NativeBridge.ofRat_den_pos _

private theorem allowQ_toRat (two : Bool) :
    Lower.Classification.NativeBridge.toRat (if two then allowTrueQ else allowFalseQ) = allowance two := by
  cases two
  · change Lower.Classification.NativeBridge.toRat allowFalseQ = allowance false
    exact Lower.Classification.NativeBridge.toRat_ofRat _
  · change Lower.Classification.NativeBridge.toRat allowTrueQ = allowance true
    exact Lower.Classification.NativeBridge.toRat_ofRat _

@[no_expose] def entryFast (two : Bool) (b : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source) (j : ℕ) (w : Slot→ℕ) : Bool :=
  match DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.lookup b j with
  | none => false
  | some (k,_) => if k=.area then
      let tbl := DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w
      let wArr := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toWArr w
      let tblArr := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toTblArr tbl
      let wiOK := DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.withinStandardFast w
      let allowQ := if two then allowTrueQ else allowFalseQ
      (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.integerRow b j).any fun p =>
        if DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.walletFast lossAllowQ p.2 DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.standardPhInt then true
        else if DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.walletFast allowQ p.2 DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.standardPhInt then
          decide (accounting w ∧ beforeStrip w) &&
          DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.pdCheckFastWith w tbl wArr tblArr DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.standardPhCos DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.standardPhSin wiOK p.2
        else true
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
    by_cases hk : k = .area
    · simp only [hk, ite_true] at h ⊢
      cases hr : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.integerRow b j with
      | none => simp [hr] at h
      | some p =>
        simp only [hr, Option.any_some] at h ⊢
        set tbl := DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w
        set allowQ := if two then allowTrueQ else allowFalseQ
        have hwal1Eq : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.walletFast lossAllowQ p.2 DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.standardPhInt =
            wallet DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Loss.allowance w p.2 standard :=
          DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.walletFast_eq lossAllowQ DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Loss.allowance
            (Lower.Classification.NativeBridge.ofRat_den_pos _)
            (Lower.Classification.NativeBridge.toRat_ofRat _)
            w p.2 DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.standard DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.standardPhInt DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.standardPhInt_den_pos DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.standardPhInt_toRat
        by_cases hw1 : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.walletFast lossAllowQ p.2 DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.standardPhInt = true
        · have hw1' : wallet DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Loss.allowance w p.2 standard = true := hwal1Eq.symm.trans hw1
          simp [hw1']
        · have hw1' : wallet DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Loss.allowance w p.2 standard = false :=
            hwal1Eq.symm.trans (Bool.eq_false_iff.mpr hw1)
          simp only [hw1, Bool.false_eq_true, ite_false] at h
          simp only [hw1', Bool.false_eq_true, ite_false]
          have hwal2Eq : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.walletFast allowQ p.2 DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.standardPhInt =
              wallet (allowance two) w p.2 standard :=
            DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.walletFast_eq allowQ (allowance two)
              (allowQ_den_pos two) (allowQ_toRat two)
              w p.2 DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.standard DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.standardPhInt DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.standardPhInt_den_pos DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.standardPhInt_toRat
          by_cases hw2 : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.walletFast allowQ p.2 DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.standardPhInt = true
          · simp only [hw2, ite_true] at h
            have hw2' : wallet (allowance two) w p.2 standard = true := hwal2Eq.symm.trans hw2
            simp only [hw2', ite_true]
            obtain ⟨hacc, hchk⟩ := Bool.and_eq_true_iff.mp h
            exact Bool.and_eq_true_iff.mpr ⟨hacc,
              DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.check_of_pdCheckFastWith_standard (allowance two) (rfl : tbl = DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w)
                (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toWArr_getD w) (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toTblArr_getD tbl)
                DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.standardPhCos_getD DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.standardPhSin_getD rfl hw2' hchk⟩
          · have hw2' : wallet (allowance two) w p.2 standard = false :=
              hwal2Eq.symm.trans (Bool.eq_false_iff.mpr hw2)
            simp [hw2']
    · simp only [hk, ite_false] at h ⊢

end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped
