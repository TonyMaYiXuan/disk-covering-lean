module

public import DiskCovering.N29.Lower.Residual.Nine.EarClippedMeasured
public import DiskCovering.N29.Lower.Residual.Nine.EarAreaMeasured
public import DiskCovering.N29.Lower.Residual.Nine.EarClippedBankFast
public import DiskCovering.N29.Lower.Residual.Nine.EarClippedBankBlocks.One00
public import DiskCovering.N29.Lower.Residual.Nine.EarClippedBankBlocks.One01
public import DiskCovering.N29.Lower.Residual.Nine.EarClippedBankBlocks.One02
public import DiskCovering.N29.Lower.Residual.Nine.EarClippedBankBlocks.One03
public import DiskCovering.N29.Lower.Residual.Nine.EarClippedBankBlocks.One04
public import DiskCovering.N29.Lower.Residual.Nine.EarClippedBankBlocks.One05
public import DiskCovering.N29.Lower.Residual.Nine.EarClippedBankBlocks.One06
public import DiskCovering.N29.Lower.Residual.Nine.EarClippedBankBlocks.One07
public import DiskCovering.N29.Lower.Residual.Nine.EarClippedBankBlocks.Two00
public import DiskCovering.N29.Lower.Residual.Nine.EarClippedBankBlocks.Two01
public import DiskCovering.N29.Lower.Residual.Nine.EarClippedBankBlocks.Two02
public import DiskCovering.N29.Lower.Residual.Nine.EarClippedBankBlocks.Two03
public import DiskCovering.N29.Lower.Residual.Nine.EarClippedBankBlocks.Two04
public import DiskCovering.N29.Lower.Residual.Nine.EarClippedBankBlocks.Two05
public import DiskCovering.N29.Lower.Residual.Nine.EarClippedBankBlocks.Two06
public import DiskCovering.N29.Lower.Residual.Nine.EarClippedBankBlocks.Two07
meta import DiskCovering.N29.Lower.Residual.Nine.EarClippedMeasured
meta import DiskCovering.N29.Lower.Residual.Nine.EarAreaMeasured
meta import DiskCovering.N29.Lower.Residual.Nine.EarClippedBankFast
meta import DiskCovering.N29.Lower.Residual.Nine.EarClippedBankBlocks.One00
meta import DiskCovering.N29.Lower.Residual.Nine.EarClippedBankBlocks.One01
meta import DiskCovering.N29.Lower.Residual.Nine.EarClippedBankBlocks.One02
meta import DiskCovering.N29.Lower.Residual.Nine.EarClippedBankBlocks.One03
meta import DiskCovering.N29.Lower.Residual.Nine.EarClippedBankBlocks.One04
meta import DiskCovering.N29.Lower.Residual.Nine.EarClippedBankBlocks.One05
meta import DiskCovering.N29.Lower.Residual.Nine.EarClippedBankBlocks.One06
meta import DiskCovering.N29.Lower.Residual.Nine.EarClippedBankBlocks.One07
meta import DiskCovering.N29.Lower.Residual.Nine.EarClippedBankBlocks.Two00
meta import DiskCovering.N29.Lower.Residual.Nine.EarClippedBankBlocks.Two01
meta import DiskCovering.N29.Lower.Residual.Nine.EarClippedBankBlocks.Two02
meta import DiskCovering.N29.Lower.Residual.Nine.EarClippedBankBlocks.Two03
meta import DiskCovering.N29.Lower.Residual.Nine.EarClippedBankBlocks.Two04
meta import DiskCovering.N29.Lower.Residual.Nine.EarClippedBankBlocks.Two05
meta import DiskCovering.N29.Lower.Residual.Nine.EarClippedBankBlocks.Two06
meta import DiskCovering.N29.Lower.Residual.Nine.EarClippedBankBlocks.Two07

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Classification.OriginalArea DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area Area.Complex
open scoped BigOperators Classical
noncomputable section

theorem one : Book.One.source.any (all false)=true :=
  DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.option_bookAll_of_shards (s := count false) (f := entry false) (fFast := entryFast false)
    (fun _ _ _ h => entry_of_fast h)
    (fun ⟨j, hj⟩ => match j with
    | 0 => EarClippedBankBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.One0.checked
    | 1 => EarClippedBankBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.One1.checked
    | 2 => EarClippedBankBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.One2.checked
    | 3 => EarClippedBankBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.One3.checked
    | 4 => EarClippedBankBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.One4.checked
    | 5 => EarClippedBankBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.One5.checked
    | 6 => EarClippedBankBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.One6.checked
    | 7 => EarClippedBankBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.One7.checked
    | n + 8 => False.elim (Nat.not_le_of_gt hj (Nat.le_add_left 8 n)))

theorem two : Book.Two.source.any (all true)=true :=
  DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.option_bookAll_of_shards (s := count true) (f := entry true) (fFast := entryFast true)
    (fun _ _ _ h => entry_of_fast h)
    (fun ⟨j, hj⟩ => match j with
    | 0 => EarClippedBankBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.Two0.checked
    | 1 => EarClippedBankBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.Two1.checked
    | 2 => EarClippedBankBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.Two2.checked
    | 3 => EarClippedBankBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.Two3.checked
    | 4 => EarClippedBankBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.Two4.checked
    | 5 => EarClippedBankBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.Two5.checked
    | 6 => EarClippedBankBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.Two6.checked
    | 7 => EarClippedBankBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.Two7.checked
    | n + 8 => False.elim (Nat.not_le_of_gt hj (Nat.le_add_left 8 n)))

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {A : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {P : ShellPatch (positiveOwners d) Q A.labels.1}
variable {hs : P.size=9} {B : Placed A Q hb P hs}

structure Outstanding (K : Canonical B) extends Area.Complex.Unpaid K where
  clipped : kind=.area → ∃ v,DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.integerRow book address=some (.area,v) ∧ wallet (allowance (countTwo K.sep)) K.w v standard=false

theorem remaining (K : Canonical B) (M : CappedMinimum 29 n r d) (hn : n=29) (coarse : 10/49≤r)
    (cap : r≤(Root.cap:ℝ)) : Nonempty (Outstanding K) := by
  obtain ⟨R⟩:=Area.Complex.unpaid K M hn coarse cap
  obtain ⟨T,_⟩:=R.subset_bound
  have run : (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Pure.originalBook K.sep).any (all (countTwo K.sep))=true := by
    by_cases z : K.sep=0
    · simpa [DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Pure.originalBook,countTwo,z] using one
    · simpa [DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Pure.originalBook,countTwo,z] using two
  rw [R.original] at run
  refine ⟨⟨R,?_⟩⟩;intro actual
  obtain ⟨v,price,old⟩:=R.unpaid actual
  refine ⟨v,price,?_⟩;by_contra! yes
  have paid : wallet (allowance (countTwo K.sep)) K.w v standard=true := by simpa using yes
  let L:=DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words (count (countTwo K.sep))
  have countEq : count (countTwo K.sep)=DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.count K.sep := (by decide : ∀ s : Fin 9,count (countTwo s)=DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.count s) K.sep
  have hit : L[R.address]?=some (List.ofFn K.w) := by simpa [L,countEq] using R.word
  obtain ⟨bound,_⟩:=List.getElem?_eq_some_iff.mp hit
  have row:=List.all_eq_true.mp run R.address (List.mem_range.mpr (by simpa only [List.size_toArray] using bound))
  have back : L.toArray.getD R.address []=List.ofFn K.w := by
    simp only [Array.getD_eq_getD_getElem?,List.getElem?_toArray,hit,Option.getD_some]
  have read : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read (List.ofFn K.w)=K.w := by
    funext i
    have lt : i.val<(List.ofFn K.w).length := by simpa only [List.length_ofFn] using i.isLt
    rw [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read,List.getElem?_eq_getElem lt,Option.getD_some]
    exact List.getElem_ofFn lt
  change entry (countTwo K.sep) R.book R.address (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read (L.toArray.getD R.address []))=true at row
  rw [back,read] at row
  have ok : (accounting K.w ∧ beforeStrip K.w) ∧ check (allowance (countTwo K.sep)) K.w v standard=true := by
    simpa [entry,R.source,actual,price,old,paid] using row
  exact DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.excludes K _ (measured K M hn coarse cap T ok.1.1 ok.1.2) v standard ok.2 M.covering cap

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped
