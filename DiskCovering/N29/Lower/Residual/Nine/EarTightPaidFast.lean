module

public import DiskCovering.N29.Lower.Residual.Nine.EarTightWindow
public import DiskCovering.N29.Lower.Residual.Nine.EarChordBellman
public import DiskCovering.N29.Lower.Residual.Nine.EarChordCenter
public import DiskCovering.N29.Lower.Residual.Nine.EarBankFast
meta import DiskCovering.N29.Lower.Residual.Nine.EarTightWindow
meta import DiskCovering.N29.Lower.Residual.Nine.EarChordBellman
meta import DiskCovering.N29.Lower.Residual.Nine.EarChordCenter
meta import DiskCovering.N29.Lower.Residual.Nine.EarBankFast

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight
open Bridge.Receiver.BridgeLeaf (Slot)
open DiskCovering.N29.Lower.Classification Classification.OriginalArea DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Complex DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide
open scoped Classical

def entry (book : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source) (j : ℕ) (w : Slot→ℕ) :=
  match DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.lookup book j with
  | none => false
  | some (k,_) => if k=DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Kind.tight then (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.integerRow book j).any (fun (v : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Kind × Array ℤ) =>
      decide (accounting w ∧ twoOwners w) && check (SharedSide.Cycle.goal false) w v.2 (phases w)) else true

def complete (book : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source) :=
  let L:=(DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words 1).toArray
  (List.range L.size).all (fun j=>entry book j (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read (L.getD j [])))
def ordinaryOrOther (book : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source) :=
  (List.range book.index.size).all (fun j=>(DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.lookup book j).any (fun v => v.1!=.tight && v.1!=.patch))

@[no_expose] private def goalFalseQ : Lower.NativeKernel.Q :=
  Lower.Classification.NativeBridge.ofRat (SharedSide.Cycle.goal false)

@[no_expose] def entryFast (book : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source) (j : ℕ) (w : Slot→ℕ) : Bool :=
  match DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.lookup book j with
  | none => false
  | some (k,_) => if k=DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Kind.tight then
      if decide (accounting w ∧ twoOwners w) then
        let tbl := DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w
        let ph := phases w
        let wArr := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toWArr w
        let tblArr := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toTblArr tbl
        let phCos := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhCos ph
        let phSin := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhSin ph
        let phInt := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhInt ph
        let wiOK := DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.withinFast w ph
        (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.integerRow book j).any fun (v : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Kind × Array ℤ) =>
          DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.checkFastWith goalFalseQ w tbl wArr tblArr phCos phSin phInt wiOK v.2
      else false
    else true

theorem entry_of_fast {book : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source} {j : ℕ} {w : Slot→ℕ}
    (h : entryFast book j w = true) : entry book j w = true := by
  unfold entryFast at h
  unfold entry
  cases hl : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.lookup book j with
  | none => simp [hl] at h
  | some kp =>
    rcases kp with ⟨k, payload⟩
    simp only [hl] at h ⊢
    by_cases hk : k = DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Kind.tight
    · simp only [hk, ite_true] at h ⊢
      by_cases hacc : decide (accounting w ∧ twoOwners w) = true
      · simp only [hacc, ite_true] at h
        cases hr : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.integerRow book j with
        | none => simp [hr] at h
        | some v =>
          simp only [hr, Option.any_some] at h ⊢
          set tbl := DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w
          set ph := phases w
          exact Bool.and_eq_true_iff.mpr ⟨hacc,
            DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.check_of_fastWith goalFalseQ (SharedSide.Cycle.goal false)
              (Lower.Classification.NativeBridge.ofRat_den_pos _)
              (Lower.Classification.NativeBridge.toRat_ofRat _)
              ph (rfl : tbl = DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toWArr_getD w)
              (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toTblArr_getD tbl) (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhCos_getD ph)
              (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhSin_getD ph) (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhInt_den_pos ph)
              (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhInt_toRat ph) rfl h⟩
      · simp [hacc] at h
    · simp only [hk, ite_false] at h ⊢

end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight
