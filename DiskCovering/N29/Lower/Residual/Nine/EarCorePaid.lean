module

public import DiskCovering.N29.Lower.Residual.Nine.EarCorePrice
public import DiskCovering.N29.Lower.Residual.Nine.EarTightPaid
public import DiskCovering.N29.Lower.Residual.Nine.EarCorePaidFast
public import DiskCovering.N29.Lower.Residual.Nine.EarCorePaidBlocks.One00
public import DiskCovering.N29.Lower.Residual.Nine.EarCorePaidBlocks.One01
public import DiskCovering.N29.Lower.Residual.Nine.EarCorePaidBlocks.One02
public import DiskCovering.N29.Lower.Residual.Nine.EarCorePaidBlocks.One03
public import DiskCovering.N29.Lower.Residual.Nine.EarCorePaidBlocks.One04
public import DiskCovering.N29.Lower.Residual.Nine.EarCorePaidBlocks.One05
public import DiskCovering.N29.Lower.Residual.Nine.EarCorePaidBlocks.One06
public import DiskCovering.N29.Lower.Residual.Nine.EarCorePaidBlocks.One07
meta import DiskCovering.N29.Lower.Residual.Nine.EarCorePrice
meta import DiskCovering.N29.Lower.Residual.Nine.EarTightPaid
meta import DiskCovering.N29.Lower.Residual.Nine.EarCorePaidFast
meta import DiskCovering.N29.Lower.Residual.Nine.EarCorePaidBlocks.One00
meta import DiskCovering.N29.Lower.Residual.Nine.EarCorePaidBlocks.One01
meta import DiskCovering.N29.Lower.Residual.Nine.EarCorePaidBlocks.One02
meta import DiskCovering.N29.Lower.Residual.Nine.EarCorePaidBlocks.One03
meta import DiskCovering.N29.Lower.Residual.Nine.EarCorePaidBlocks.One04
meta import DiskCovering.N29.Lower.Residual.Nine.EarCorePaidBlocks.One05
meta import DiskCovering.N29.Lower.Residual.Nine.EarCorePaidBlocks.One06
meta import DiskCovering.N29.Lower.Residual.Nine.EarCorePaidBlocks.One07

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.PatchPrice
open DiskCovering.N29.Lower.Residual.Receiver (shellDegree)
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf (rows selected)
open Bridge.Receiver.BridgeLeaf (Slot)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Classification.OriginalArea DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Complex DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide
open scoped Classical
noncomputable section

private theorem bound_patch {b : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source} {j : ℕ} {w : Slot→ℕ} {raw : Array Lean.Json}
    {rows : Array DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Patch} (kind : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.lookup b j=some (.patch,raw))
    (selected : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.patches b j=some rows) (verified : entry b j w=true) :
    patchCheck w rows=true := by
  simpa only [entry,kind,selected,Option.any_some,ite_eq_left (rfl : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Kind.patch=DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Kind.patch),ite_true] using verified

theorem paid : Book.One.source.any bank=true :=
  DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.option_bookAll_of_shards (s := 1) (f := entry) (fFast := entryFast)
    (fun _ _ _ h => entry_of_fast h)
    (fun ⟨j, hj⟩ => match j with
    | 0 => EarCorePaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Area.PatchPrice.One0.checked
    | 1 => EarCorePaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Area.PatchPrice.One1.checked
    | 2 => EarCorePaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Area.PatchPrice.One2.checked
    | 3 => EarCorePaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Area.PatchPrice.One3.checked
    | 4 => EarCorePaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Area.PatchPrice.One4.checked
    | 5 => EarCorePaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Area.PatchPrice.One5.checked
    | 6 => EarCorePaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Area.PatchPrice.One6.checked
    | 7 => EarCorePaidBlocks.Receiver.BridgeLeaf.Twelve.EarRing.Area.PatchPrice.One7.checked
    | n + 8 => False.elim (Nat.not_le_of_gt hj (Nat.le_add_left 8 n)))

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {P : ShellPatch (positiveOwners d) Q D.labels.1} {hb : (positiveOwners d).card=17}
variable {hs : P.size=9} {B : Placed D Q hb P hs}

structure Low (K : Canonical B) extends DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.PatchRow K where
  low : ∃ z∈Q \ Finset.univ.image P.vertices,DiskCovering.N29.Lower.Residual.Receiver.shellDegree D.labels z≤5

attribute [local irreducible] DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words Book.One.source DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.patches accounting twoOwners check in
set_option maxHeartbeats 450000 in
theorem remaining (K : Canonical B) (M : CappedMinimum 29 n r d) (hn : n=29)
    (full : Q=Finset.univ \ positiveOwners d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) : Nonempty (Low K) := by
  obtain ⟨R⟩:=DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.remaining K M hn coarse cap
  refine ⟨⟨R,?_⟩⟩
  by_contra! allHigh
  obtain ⟨G⟩:=regular_core K hn full (fun i hi=>by have H:=allHigh i hi;omega)
  have src : Book.One.source=some R.book := by
    simpa only [DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Pure.originalBook,ite_eq_left R.separation] using R.original
  obtain ⟨selected,bind,pass⟩ := (Option.any_eq_true bank Book.One.source).mp paid
  have same : selected=R.book := Option.some.inj (bind.symm.trans src)
  rw [same] at pass
  change (List.range (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words 1).toArray.size).all
    (fun j=>entry R.book j (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read ((DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words 1).toArray.getD j [])))=true at pass
  have id : (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words 1)[R.address]?=some (List.ofFn K.w) := by simpa [DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.count,R.separation] using R.word
  obtain ⟨bound,_⟩:=List.getElem?_eq_some_iff.mp id
  have address : R.address∈List.range (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words 1).toArray.size :=
    List.mem_range.mpr (by simpa only [List.size_toArray] using bound)
  have row:=List.all_eq_true.mp pass R.address address
  have back : (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words 1).toArray.getD R.address []=List.ofFn K.w := by
    simp only [Array.getD_eq_getD_getElem?,List.getElem?_toArray,id,Option.getD_some]
  have orig : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read (List.ofFn K.w)=K.w := by
    funext i
    have lt : i.val<(List.ofFn K.w).length := by simpa only [List.length_ofFn] using i.isLt
    rw [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read,List.getElem?_eq_getElem lt,Option.getD_some]
    exact List.getElem_ofFn lt
  change entry R.book R.address (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read ((DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words 1).toArray.getD R.address []))=true at row
  rw [back,orig] at row
  have out : (accounting K.w ∧ twoOwners K.w) ∧ (List.finRange 3).all (fun i=>(coreAt R.rows i).any
      (fun p=>p.kind=="core" && p.marks==#[i.val] && check K.w i p.prices))=true := by
    have kind : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.lookup R.book R.address=some (.patch,R.payload) := by
      rw [←R.patch]
      exact R.source
    have accepted := bound_patch kind R.actual_rows row
    unfold patchCheck at accepted
    obtain ⟨facts,verified⟩ := Bool.and_eq_true_iff.mp accepted
    exact ⟨of_decide_eq_true facts,verified⟩
  have small:=List.all_eq_true.mp out.2 G.phase (List.mem_finRange _)
  cases pick : coreAt R.rows G.phase with
  | none => simp [pick] at small
  | some p =>
    have test : check K.w G.phase p.prices=true := by
      simp only [pick,Option.any_some] at small
      exact (Bool.and_eq_true_iff.mp small).2
    have flag : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.countTwo K.sep=false := by simp [DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.countTwo,R.separation]
    have measured:=SharedSide.Cycle.measured K M hn coarse cap R.orientation out.1.1 out.1.2
      (SharedSide.Cycle.closed (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.countTwo K.sep))
    have area : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Measured K (1013/500) := by simpa only [flag,SharedSide.Cycle.goal,ite_false,Bool.false_eq_true] using measured
    exact excludes K G area p.prices test M.covering cap

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.PatchPrice
