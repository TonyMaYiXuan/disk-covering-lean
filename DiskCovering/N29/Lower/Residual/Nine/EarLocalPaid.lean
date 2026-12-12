module

public import DiskCovering.N29.Lower.Residual.Nine.EarLocalPrice
public import DiskCovering.N29.Lower.Residual.Nine.EarLocalPatch
public import DiskCovering.N29.Lower.Residual.Nine.EarLocalPaidFast
public import DiskCovering.N29.Lower.Residual.Nine.EarLocalPaidBlocks.One00
public import DiskCovering.N29.Lower.Residual.Nine.EarLocalPaidBlocks.One01
public import DiskCovering.N29.Lower.Residual.Nine.EarLocalPaidBlocks.One02
public import DiskCovering.N29.Lower.Residual.Nine.EarLocalPaidBlocks.One03
public import DiskCovering.N29.Lower.Residual.Nine.EarLocalPaidBlocks.One04
public import DiskCovering.N29.Lower.Residual.Nine.EarLocalPaidBlocks.One05
public import DiskCovering.N29.Lower.Residual.Nine.EarLocalPaidBlocks.One06
public import DiskCovering.N29.Lower.Residual.Nine.EarLocalPaidBlocks.One07
meta import DiskCovering.N29.Lower.Residual.Nine.EarLocalPrice
meta import DiskCovering.N29.Lower.Residual.Nine.EarLocalPatch
meta import DiskCovering.N29.Lower.Residual.Nine.EarLocalPaidFast
meta import DiskCovering.N29.Lower.Residual.Nine.EarLocalPaidBlocks.One00
meta import DiskCovering.N29.Lower.Residual.Nine.EarLocalPaidBlocks.One01
meta import DiskCovering.N29.Lower.Residual.Nine.EarLocalPaidBlocks.One02
meta import DiskCovering.N29.Lower.Residual.Nine.EarLocalPaidBlocks.One03
meta import DiskCovering.N29.Lower.Residual.Nine.EarLocalPaidBlocks.One04
meta import DiskCovering.N29.Lower.Residual.Nine.EarLocalPaidBlocks.One05
meta import DiskCovering.N29.Lower.Residual.Nine.EarLocalPaidBlocks.One06
meta import DiskCovering.N29.Lower.Residual.Nine.EarLocalPaidBlocks.One07

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.LocalPatch
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf (rows selected)
open Bridge.Receiver.BridgeLeaf (Slot)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Classification.OriginalArea DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide
open scoped Classical
noncomputable section

attribute [local irreducible] DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.lookup DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.patches DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Complex.accounting twoOwners border active each in
private theorem bound_patch {b : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source} {j : ℕ} {w : Slot→ℕ} {raw : Array Lean.Json}
    {rows : Array DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Patch} (kind : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.lookup b j=some (.patch,raw))
    (selected : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.patches b j=some rows) (verified : exhaust b j w=true) :
    (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Complex.accounting w ∧ twoOwners w ∧ border w) ∧ active.toList.all (each rows w)=true := by
  unfold exhaust at verified
  rw [kind,Option.any_some,ite_eq_left (rfl : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Kind.patch=DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Kind.patch),selected,Option.any_some] at verified
  obtain ⟨facts,checked⟩ := Bool.and_eq_true_iff.mp verified
  exact ⟨of_decide_eq_true facts,checked⟩

theorem complete : Book.One.source.any bank=true :=
  DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.option_bookAll_of_shards (s := 1) (f := exhaust) (fFast := exhaustFast)
    (fun _ _ _ h => exhaust_of_fast h)
    (fun ⟨j, hj⟩ => match j with
    | 0 => EarLocalPaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Area.LocalPatch.One0.checked
    | 1 => EarLocalPaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Area.LocalPatch.One1.checked
    | 2 => EarLocalPaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Area.LocalPatch.One2.checked
    | 3 => EarLocalPaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Area.LocalPatch.One3.checked
    | 4 => EarLocalPaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Area.LocalPatch.One4.checked
    | 5 => EarLocalPaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Area.LocalPatch.One5.checked
    | 6 => EarLocalPaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Area.LocalPatch.One6.checked
    | 7 => EarLocalPaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Area.LocalPatch.One7.checked
    | n + 8 => False.elim (Nat.not_le_of_gt hj (Nat.le_add_left 8 n)))

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {P : ShellPatch (positiveOwners d) Q D.labels.1} {hb : (positiveOwners d).card=17}
variable {hs : P.size=9} {B : Placed D Q hb P hs}

attribute [local irreducible] DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words Book.One.source DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.lookup DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.patches DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Complex.accounting twoOwners border active pick «matches» paid in
set_option maxHeartbeats 450000 in
theorem impossible (K : Canonical B) (M : CappedMinimum 29 n r d) (hn : n=29)
    (full : Q=Finset.univ \ positiveOwners d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (R : Receipt K) : False := by
  have src : Book.One.source=some R.book := by
    simpa [DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Pure.originalBook,R.separation] using R.original
  obtain ⟨book,selected,pass⟩ := (Option.any_eq_true bank Book.One.source).mp complete
  have same : book=R.book := Option.some.inj (selected.symm.trans src)
  rw [same] at pass
  change (List.range (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words 1).toArray.size).all
    (fun i=>exhaust R.book i (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read ((DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words 1).toArray.getD i [])))=true at pass
  have id : (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words 1)[R.address]?=some (List.ofFn K.w) := by simpa [DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.count,R.separation] using R.word
  obtain ⟨bound,_⟩:=List.getElem?_eq_some_iff.mp id
  have activeAddress : R.address∈List.range (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words 1).toArray.size := by
    exact List.mem_range.mpr (by simpa only [List.size_toArray] using bound)
  have row:=List.all_eq_true.mp pass R.address activeAddress
  have back : (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words 1).toArray.getD R.address []=List.ofFn K.w := by
    simp only [Array.getD_eq_getD_getElem?,List.getElem?_toArray,id,Option.getD_some]
  have orig : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read (List.ofFn K.w)=K.w := by
    funext i
    have lt : i.val<(List.ofFn K.w).length := by simpa only [List.length_ofFn] using i.isLt
    rw [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read,List.getElem?_eq_getElem lt,Option.getD_some]
    exact List.getElem_ofFn lt
  change exhaust R.book R.address (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read ((DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words 1).toArray.getD R.address []))=true at row
  rw [back,orig] at row
  have out : (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Complex.accounting K.w ∧ twoOwners K.w ∧ border K.w) ∧
      active.toList.all (each R.rows K.w)=true := by
    have kind : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.lookup R.book R.address=some (.patch,R.payload) := by
      rw [←R.patch]
      exact R.source
    exact bound_patch kind R.actual_rows row
  let p:=R.localPatch
  have sub:=List.all_eq_true.mp out.2 p.key (Finset.mem_toList.mpr p.valid)
  cases v : pick p.key R.rows with
  | none => simp only [each,v,Option.any_none,Bool.false_eq_true] at sub
  | some prices =>
    have used : «matches» p.key prices=true ∧ paid p.key K.w prices.prices=true := by
      simpa only [each,v,Option.any_some,Bool.and_eq_true] using sub
    have measured:=SharedSide.Cycle.measured K M hn coarse cap R.orientation out.1.1 out.1.2.1 (SharedSide.Cycle.closed _)
    have sep : K.sep=0 := R.separation
    rw [sep] at measured
    exact excludes K R.orientation full hn M.covering cap out.1.1 out.1.2.2
      (by simpa [DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.countTwo,SharedSide.Cycle.goal] using measured) p prices.prices used.2

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.LocalPatch
