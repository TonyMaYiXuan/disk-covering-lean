module

public import DiskCovering.N29.Lower.Residual.Nine.EarPure
public import DiskCovering.N29.Lower.Residual.Nine.EarBookOne
public import DiskCovering.N29.Lower.Residual.Nine.EarBookTwo
meta import DiskCovering.N29.Lower.Residual.Nine.EarPure
meta import DiskCovering.N29.Lower.Residual.Nine.EarBookOne
meta import DiskCovering.N29.Lower.Residual.Nine.EarBookTwo

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Pure
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf (original)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Residual.Receiver00 DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular
open scoped Classical
noncomputable section

def originalBook (s : Fin 9) := if s=0 then Book.One.source else Book.Two.source

private theorem all_of_any_fast (e : ℕ) (o : Option DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source) (h : o.any (allFast e) = true) :
    o.any (all e) = true := by
  cases o with
  | none => simp at h
  | some b =>
    simp only [Option.any_some] at h ⊢
    exact all_of_fast e b h

private theorem exists_of_any_eq_true {α : Type _} {p : α → Bool} (o : Option α)
    (h : o.any p = true) : ∃ b, o = some b ∧ p b = true := by
  cases o with
  | none => simp at h
  | some b => exact ⟨b, rfl, by simpa only [Option.any_some] using h⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem one_pure_fast : Book.One.source.any (allFast 1) = true := by native_decide

theorem one_pure : Book.One.source.any (all 1)=true :=
  all_of_any_fast 1 Book.One.source one_pure_fast

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem two_pure_fast : Book.Two.source.any (allFast 2) = true := by native_decide

theorem two_pure : Book.Two.source.any (all 2)=true :=
  all_of_any_fast 2 Book.Two.source two_pure_fast

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {hs : P.size=9} {B : Placed D Q hb P hs}

/-- The residual source row is bound to this same physically read ear separation, address,
word and body in the baseline book. The remaining source kinds use common area or patch data. -/
structure AreaRow (K : Canonical B) where
  book : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source
  original : originalBook K.sep=some book
  address : ℕ
  word : (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.count K.sep))[address]?=some (List.ofFn K.w)
  kind : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Kind
  payload : Array Lean.Json
  source : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.lookup book address=some (kind,payload)
  mode : kind=.area ∨ kind=.tight ∨ kind=.patch

theorem remaining (K : Canonical B) (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) : Nonempty (AreaRow K) := by
  have root : (originalBook K.sep).any (all (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.count K.sep))=true := by
    by_cases z : K.sep=0
    · simpa [originalBook,DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.count,z] using one_pure
    · simpa [originalBook,DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.count,z] using two_pure
  obtain ⟨b, input, hroot⟩ := exists_of_any_eq_true (originalBook K.sep) root
  obtain ⟨j,k,v,id,entry,mode⟩ := area_or_patch K b hroot hc hu
  exact ⟨⟨b,input,j,id,k,v,entry,mode⟩⟩

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Pure
