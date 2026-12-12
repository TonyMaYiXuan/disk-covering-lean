module

public import DiskCovering.N29.Lower.Residual.Nine.EarAreaSubset
public import DiskCovering.N29.Lower.Residual.Nine.EarAreaBank
public import DiskCovering.N29.Lower.Residual.Nine.EarBankFast
meta import DiskCovering.N29.Lower.Residual.Nine.EarAreaSubset
meta import DiskCovering.N29.Lower.Residual.Nine.EarAreaBank
meta import DiskCovering.N29.Lower.Residual.Nine.EarBankFast

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Complex
open Bridge.Receiver.BridgeLeaf (Slot)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Classification.OriginalArea DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {marking : Fin n→Rim} {A : PhysicalDiagram d marking r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {P : ShellPatch (positiveOwners d) Q A.labels.1}
variable {hs : P.size=9} {B : Placed A Q hb P hs}

def needed (b : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source) (j : ℕ) (w : Slot→ℕ) : Bool :=
  match DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.lookup b j with
  | none => false
  | some (k,_) => if k=.area then (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.integerRow b j).any (fun p =>
      if wallet DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Loss.allowance w p.2 standard then decide (accounting w) else true) else true

def full (e : ℕ) (b : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source) : Bool :=
  let l:=(DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words e).toArray
  (List.range l.size).all (fun j => needed b j (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read (l.getD j [])))

@[no_expose] private def lossAllowQ : Lower.NativeKernel.Q :=
  Lower.Classification.NativeBridge.ofRat DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Loss.allowance

@[no_expose] private def neededFast (b : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source) (j : ℕ) (w : Slot→ℕ) : Bool :=
  match DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.lookup b j with
  | none => false
  | some (k,_) => if k=.area then (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.integerRow b j).any (fun p =>
      if DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.walletFast lossAllowQ p.2 DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.standardPhInt then decide (accounting w) else true) else true

@[no_expose] private def fullFast (e : ℕ) (b : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source) : Bool :=
  let l:=(DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words e).toArray
  (List.range l.size).all (fun j => neededFast b j (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read (l.getD j [])))

private theorem needed_of_fast {b : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source} {j : ℕ} {w : Slot→ℕ}
    (h : neededFast b j w = true) : needed b j w = true := by
  unfold neededFast at h
  unfold needed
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
        rw [DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.walletFast_eq lossAllowQ DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Loss.allowance
          (Lower.Classification.NativeBridge.ofRat_den_pos _)
          (Lower.Classification.NativeBridge.toRat_ofRat _) w p.2 DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.standard
          DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.standardPhInt DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.standardPhInt_den_pos DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.standardPhInt_toRat] at h
        exact h
    · simp only [hk, ite_false] at h ⊢

private theorem full_of_fast {e : ℕ} {b : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source} (h : fullFast e b = true) : full e b = true := by
  unfold fullFast at h
  unfold full
  rw [List.all_eq_true] at h ⊢
  intro j hj
  exact needed_of_fast (h j hj)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem one_complex_fast : Book.One.source.any (fullFast 1)=true := by native_decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem two_complex_fast : Book.Two.source.any (fullFast 2)=true := by native_decide

theorem one_complex : Book.One.source.any (full 1)=true :=
  DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.option_any_imp (fun _ h => full_of_fast h) one_complex_fast
theorem two_complex : Book.Two.source.any (full 2)=true :=
  DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.option_any_imp (fun _ h => full_of_fast h) two_complex_fast

structure Unpaid (K : Canonical B) extends DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Row K where
  unpaid : kind=.area → ∃ v,DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.integerRow book address=some (.area,v) ∧ wallet DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Loss.allowance K.w v standard=false

theorem unpaid (K : Canonical B) (M : CappedMinimum 29 n r d) (hn : n=29) (coarse : 10/49≤r)
    (cap : r≤(Root.cap:ℝ)) : Nonempty (Unpaid K) := by
  obtain ⟨R⟩ := classify K M hn coarse cap
  obtain ⟨T,subset⟩ := R.subset_bound
  have run : (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Pure.originalBook K.sep).any (full (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.count K.sep))=true := by
    by_cases z : K.sep=0
    · simpa [DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Pure.originalBook,DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.count,z] using one_complex
    · simpa [DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Pure.originalBook,DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.count,z] using two_complex
  rw [R.original] at run
  refine ⟨⟨R,?_⟩⟩
  intro isArea
  obtain ⟨v,price,alternative⟩ := R.ordinary isArea
  refine ⟨v,price,?_⟩
  by_contra! paid
  have positive : wallet DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Loss.allowance K.w v standard=true := by simpa using paid
  let L:=DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.count K.sep)
  have id : L[R.address]?=some (List.ofFn K.w) := R.word
  obtain ⟨bound,_⟩:=List.getElem?_eq_some_iff.mp id
  have good:=List.all_eq_true.mp run R.address (List.mem_range.mpr (by simpa only [List.size_toArray] using bound))
  have back : L.toArray.getD R.address []=List.ofFn K.w := by
    simp only [Array.getD_eq_getD_getElem?,List.getElem?_toArray,id,Option.getD_some]
  have read : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read (List.ofFn K.w)=K.w := by
    funext i
    have lt : i.val<(List.ofFn K.w).length := by simpa only [List.length_ofFn] using i.isLt
    rw [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read,List.getElem?_eq_getElem lt,Option.getD_some]
    exact List.getElem_ofFn lt
  change needed R.book R.address (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read (L.toArray.getD R.address []))=true at good
  rw [back,read] at good
  have check : accounting K.w := by simpa [needed,R.source,isArea,price,positive] using good
  exact alternative.elim (fun no => Bool.noConfusion (no.symm.trans positive)) (fun no => no (measured K _ hn T subset check))

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Complex
