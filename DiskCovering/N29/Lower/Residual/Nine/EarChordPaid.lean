module

public import DiskCovering.N29.Lower.Residual.Nine.EarChordRoot
public import DiskCovering.N29.Lower.Residual.Nine.EarChordAccount
public import DiskCovering.N29.Lower.Residual.Nine.EarChordPaidFast
public import DiskCovering.N29.Lower.Residual.Nine.EarChordPaidBlocks.One00
public import DiskCovering.N29.Lower.Residual.Nine.EarChordPaidBlocks.One01
public import DiskCovering.N29.Lower.Residual.Nine.EarChordPaidBlocks.One02
public import DiskCovering.N29.Lower.Residual.Nine.EarChordPaidBlocks.One03
public import DiskCovering.N29.Lower.Residual.Nine.EarChordPaidBlocks.One04
public import DiskCovering.N29.Lower.Residual.Nine.EarChordPaidBlocks.One05
public import DiskCovering.N29.Lower.Residual.Nine.EarChordPaidBlocks.One06
public import DiskCovering.N29.Lower.Residual.Nine.EarChordPaidBlocks.One07
public import DiskCovering.N29.Lower.Residual.Nine.EarChordPaidBlocks.Two00
public import DiskCovering.N29.Lower.Residual.Nine.EarChordPaidBlocks.Two01
public import DiskCovering.N29.Lower.Residual.Nine.EarChordPaidBlocks.Two02
public import DiskCovering.N29.Lower.Residual.Nine.EarChordPaidBlocks.Two03
public import DiskCovering.N29.Lower.Residual.Nine.EarChordPaidBlocks.Two04
public import DiskCovering.N29.Lower.Residual.Nine.EarChordPaidBlocks.Two05
public import DiskCovering.N29.Lower.Residual.Nine.EarChordPaidBlocks.Two06
public import DiskCovering.N29.Lower.Residual.Nine.EarChordPaidBlocks.Two07
meta import DiskCovering.N29.Lower.Residual.Nine.EarChordRoot
meta import DiskCovering.N29.Lower.Residual.Nine.EarChordAccount
meta import DiskCovering.N29.Lower.Residual.Nine.EarChordPaidFast
meta import DiskCovering.N29.Lower.Residual.Nine.EarChordPaidBlocks.One00
meta import DiskCovering.N29.Lower.Residual.Nine.EarChordPaidBlocks.One01
meta import DiskCovering.N29.Lower.Residual.Nine.EarChordPaidBlocks.One02
meta import DiskCovering.N29.Lower.Residual.Nine.EarChordPaidBlocks.One03
meta import DiskCovering.N29.Lower.Residual.Nine.EarChordPaidBlocks.One04
meta import DiskCovering.N29.Lower.Residual.Nine.EarChordPaidBlocks.One05
meta import DiskCovering.N29.Lower.Residual.Nine.EarChordPaidBlocks.One06
meta import DiskCovering.N29.Lower.Residual.Nine.EarChordPaidBlocks.One07
meta import DiskCovering.N29.Lower.Residual.Nine.EarChordPaidBlocks.Two00
meta import DiskCovering.N29.Lower.Residual.Nine.EarChordPaidBlocks.Two01
meta import DiskCovering.N29.Lower.Residual.Nine.EarChordPaidBlocks.Two02
meta import DiskCovering.N29.Lower.Residual.Nine.EarChordPaidBlocks.Two03
meta import DiskCovering.N29.Lower.Residual.Nine.EarChordPaidBlocks.Two04
meta import DiskCovering.N29.Lower.Residual.Nine.EarChordPaidBlocks.Two05
meta import DiskCovering.N29.Lower.Residual.Nine.EarChordPaidBlocks.Two06
meta import DiskCovering.N29.Lower.Residual.Nine.EarChordPaidBlocks.Two07

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Classification.OriginalArea DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area Area.Complex
open scoped Classical BigOperators
noncomputable section

theorem one_paid : Book.One.source.any (all false)=true :=
  DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.option_bookAll_of_shards (s := DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.count false) (f := entry false) (fFast := entryFast false)
    (fun _ _ _ h => entry_of_fast h)
    (fun ⟨j, hj⟩ => match j with
    | 0 => EarChordPaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle.One0.checked
    | 1 => EarChordPaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle.One1.checked
    | 2 => EarChordPaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle.One2.checked
    | 3 => EarChordPaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle.One3.checked
    | 4 => EarChordPaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle.One4.checked
    | 5 => EarChordPaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle.One5.checked
    | 6 => EarChordPaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle.One6.checked
    | 7 => EarChordPaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle.One7.checked
    | n + 8 => False.elim (Nat.not_le_of_gt hj (Nat.le_add_left 8 n)))

theorem two_paid : Book.Two.source.any (all true)=true :=
  DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.option_bookAll_of_shards (s := DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.count true) (f := entry true) (fFast := entryFast true)
    (fun _ _ _ h => entry_of_fast h)
    (fun ⟨j, hj⟩ => match j with
    | 0 => EarChordPaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle.Two0.checked
    | 1 => EarChordPaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle.Two1.checked
    | 2 => EarChordPaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle.Two2.checked
    | 3 => EarChordPaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle.Two3.checked
    | 4 => EarChordPaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle.Two4.checked
    | 5 => EarChordPaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle.Two5.checked
    | 6 => EarChordPaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle.Two6.checked
    | 7 => EarChordPaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle.Two7.checked
    | n + 8 => False.elim (Nat.not_le_of_gt hj (Nat.le_add_left 8 n)))

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {P : ShellPatch (positiveOwners d) Q D.labels.1} {hb : (positiveOwners d).card=17}
variable {hs : P.size=9} {B : Placed D Q hb P hs}

structure Special (K : Canonical B) extends DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Account K where
  special : kind=.tight ∨ kind=.patch

theorem special (K : Canonical B) (M : CappedMinimum 29 n r d) (hn : n=29) (coarse : 10/49≤r)
    (cap : r≤(Root.cap:ℝ)) : Nonempty (Special K) := by
  obtain ⟨R⟩:=DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.account K M hn coarse cap
  let two:=DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.countTwo K.sep
  have run : (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Pure.originalBook K.sep).any (all two)=true := by
    by_cases z : K.sep=0
    · simpa [two,DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Pure.originalBook,DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.countTwo,z] using one_paid
    · simpa [two,DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Pure.originalBook,DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.countTwo,z] using two_paid
  rw [R.original] at run
  refine ⟨⟨R,?_⟩⟩
  rcases R.mode with op|special
  · obtain ⟨v,original,unpaid⟩:=R.clipped op
    let L:=DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.count two)
    have countEq : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.count two=DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.count K.sep := (by decide : ∀ s : Fin 9,DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.count (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.countTwo s)=DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.count s) K.sep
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
    change entry two R.book R.address (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read (L.toArray.getD R.address []))=true at row
    rw [back,read] at row
    have pass : (accounting K.w ∧ twoOwners K.w) ∧ check (goal two) K.w v standard=true := by
      simpa [entry,R.source,op,original,unpaid,two] using row
    have area:=measured K M hn coarse cap R.orientation pass.1.1 pass.1.2 (closed two)
    exact (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.excludes K _ area v standard pass.2 M.covering cap).elim
  · exact special

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle
