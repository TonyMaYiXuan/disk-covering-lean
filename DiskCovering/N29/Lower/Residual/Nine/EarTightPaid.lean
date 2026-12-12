module

public import DiskCovering.N29.Lower.Residual.Nine.EarTightWindow
public import DiskCovering.N29.Lower.Residual.Nine.EarChordPaid
public import DiskCovering.N29.Lower.Residual.Nine.EarTightPaidFast
public import DiskCovering.N29.Lower.Residual.Nine.EarTightPaidBlocks.One00
public import DiskCovering.N29.Lower.Residual.Nine.EarTightPaidBlocks.One01
public import DiskCovering.N29.Lower.Residual.Nine.EarTightPaidBlocks.One02
public import DiskCovering.N29.Lower.Residual.Nine.EarTightPaidBlocks.One03
public import DiskCovering.N29.Lower.Residual.Nine.EarTightPaidBlocks.One04
public import DiskCovering.N29.Lower.Residual.Nine.EarTightPaidBlocks.One05
public import DiskCovering.N29.Lower.Residual.Nine.EarTightPaidBlocks.One06
public import DiskCovering.N29.Lower.Residual.Nine.EarTightPaidBlocks.One07
meta import DiskCovering.N29.Lower.Residual.Nine.EarTightWindow
meta import DiskCovering.N29.Lower.Residual.Nine.EarChordPaid
meta import DiskCovering.N29.Lower.Residual.Nine.EarTightPaidFast
meta import DiskCovering.N29.Lower.Residual.Nine.EarTightPaidBlocks.One00
meta import DiskCovering.N29.Lower.Residual.Nine.EarTightPaidBlocks.One01
meta import DiskCovering.N29.Lower.Residual.Nine.EarTightPaidBlocks.One02
meta import DiskCovering.N29.Lower.Residual.Nine.EarTightPaidBlocks.One03
meta import DiskCovering.N29.Lower.Residual.Nine.EarTightPaidBlocks.One04
meta import DiskCovering.N29.Lower.Residual.Nine.EarTightPaidBlocks.One05
meta import DiskCovering.N29.Lower.Residual.Nine.EarTightPaidBlocks.One06
meta import DiskCovering.N29.Lower.Residual.Nine.EarTightPaidBlocks.One07

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf (rows selected)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Classification.OriginalArea DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Complex DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide
open scoped Classical
noncomputable section

theorem one : Book.One.source.any complete=true :=
  DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.option_bookAll_of_shards (s := 1) (f := entry) (fFast := entryFast)
    (fun _ _ _ h => entry_of_fast h)
    (fun ⟨j, hj⟩ => match j with
    | 0 => EarTightPaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.One0.checked
    | 1 => EarTightPaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.One1.checked
    | 2 => EarTightPaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.One2.checked
    | 3 => EarTightPaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.One3.checked
    | 4 => EarTightPaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.One4.checked
    | 5 => EarTightPaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.One5.checked
    | 6 => EarTightPaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.One6.checked
    | 7 => EarTightPaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.One7.checked
    | n + 8 => False.elim (Nat.not_le_of_gt hj (Nat.le_add_left 8 n)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem two : Book.Two.source.any ordinaryOrOther=true := by native_decide

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {P : ShellPatch (positiveOwners d) Q D.labels.1} {hb : (positiveOwners d).card=17}
variable {hs : P.size=9} {B : Placed D Q hb P hs}

structure PatchRow (K : Canonical B) extends SharedSide.Cycle.Special K where
  separation : K.sep=0
  patch : kind=.patch
  rows : Array DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Patch
  actual_rows : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.patches book address=some rows
  cardinal : rows.size=84

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem payloads : Book.One.source.any (fun book=>(List.range book.index.size).all (fun j=>(DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.lookup book j).any
  (fun p=>if p.1=.patch then (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.patches book j).any (fun v=>v.size=84) else true)))=true := by native_decide

private theorem check_selected {α : Type} {o : Option α} {x : α} (check : α→Bool)
    (selected : o=some x) (verified : o.any check=true) : check x=true := by
  rw [selected] at verified
  exact verified

attribute [local irreducible] DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words Book.One.source Book.Two.source DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.integerRow DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.patches in
set_option maxHeartbeats 450000 in
theorem remaining (K : Canonical B) (M : CappedMinimum 29 n r d) (hn : n=29) (coarse : 10/49≤r)
    (cap : r≤(Root.cap:ℝ)) : Nonempty (PatchRow K) := by
  obtain ⟨R⟩:=SharedSide.Cycle.special K M hn coarse cap
  have bound : R.address<R.book.index.size := by
    by_contra! bad
    have absent : R.book.index[R.address]?=none := getElem?_neg _ _ (by omega)
    have source:=R.source
    simp [DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.lookup,absent] at source
  have sep : K.sep=0 := by
    by_contra neq
    have src : Book.Two.source=some R.book := by
      simpa only [DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Pure.originalBook,ite_eq_right neq] using R.original
    have none := check_selected ordinaryOrOther src two
    have row:=List.all_eq_true.mp none R.address (List.mem_range.mpr bound)
    rcases R.special with tight|patch
    · simp [R.source,tight,show (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Kind.tight != DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Kind.tight)=false by decide] at row
    · simp [R.source,patch,show (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Kind.patch != DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Kind.patch)=false by decide] at row
  have src : Book.One.source=some R.book := by
    simpa only [DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Pure.originalBook,ite_eq_left sep] using R.original
  have isPatch : R.kind=.patch := by
    rcases R.special with isTight|isPatch
    · have all := check_selected complete src one
      change (List.range (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words 1).toArray.size).all
        (fun j=>entry R.book j (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read ((DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words 1).toArray.getD j [])))=true at all
      have id : (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words 1)[R.address]?=some (List.ofFn K.w) := by simpa [DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.count,sep] using R.word
      obtain ⟨valid,_⟩:=List.getElem?_eq_some_iff.mp id
      have address : R.address∈List.range (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words 1).toArray.size :=
        List.mem_range.mpr (by simpa only [List.size_toArray] using valid)
      have paid:=List.all_eq_true.mp all R.address address
      have back : (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words 1).toArray.getD R.address []=List.ofFn K.w := by
        simp only [Array.getD_eq_getD_getElem?,List.getElem?_toArray,id,Option.getD_some]
      have orig : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read (List.ofFn K.w)=K.w := by
        funext i
        have lt : i.val<(List.ofFn K.w).length := by simpa only [List.length_ofFn] using i.isLt
        rw [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read,List.getElem?_eq_getElem lt,Option.getD_some]
        exact List.getElem_ofFn lt
      change entry R.book R.address (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read ((DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words 1).toArray.getD R.address []))=true at paid
      rw [back,orig] at paid
      cases price : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.integerRow R.book R.address with
      | none => simp [entry,R.source,isTight,price] at paid
      | some p =>
        have pass : (accounting K.w ∧ twoOwners K.w) ∧ check (SharedSide.Cycle.goal false) K.w p.2 (phases K.w)=true := by
          simpa [entry,R.source,isTight,price] using paid
        have count : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.countTwo K.sep=false := by simp [DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.countTwo,sep]
        have measured:=SharedSide.Cycle.measured K M hn coarse cap R.orientation pass.1.1 pass.1.2
          (SharedSide.Cycle.closed (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.countTwo K.sep))
        have area : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Measured K (SharedSide.Cycle.goal false) := by simpa only [count] using measured
        exact (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.excludes K _ area p.2 (phases K.w) pass.2 M.covering cap).elim
    · exact isPatch
  have all := check_selected (fun book : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source =>
    (List.range book.index.size).all (fun j=>(DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.lookup book j).any
      (fun p=>if p.1=.patch then (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.patches book j).any (fun v=>v.size=84) else true))) src payloads
  have row:=List.all_eq_true.mp all R.address (List.mem_range.mpr bound)
  cases input : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.patches R.book R.address with
  | none => simp [R.source,isPatch,input] at row
  | some v => exact ⟨⟨R,sep,isPatch,v,input,by simpa [R.source,isPatch,input] using row⟩⟩

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight
