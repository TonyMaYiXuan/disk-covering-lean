module

public import DiskCovering.N29.Lower.B17.K10.MarkedDispatch
meta import DiskCovering.N29.Lower.B17.K10.MarkedDispatch

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear B17Unit22.SwitchMatrix
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress
open scoped Classical Fin.NatCast
noncomputable section

def compose (p h : Central.Classification.SeventeenCentral.Catalog.Pose) : Central.Classification.SeventeenCentral.Catalog.Pose := (act p h.1,Bool.xor p.2.1 h.2.1,Bool.xor p.2.2 h.2.2)
theorem composition : (∀ (p h : Central.Classification.SeventeenCentral.Catalog.Pose) (i : Fin 12),Central.Classification.SeventeenCentral.Catalog.permute (compose p h) i=
    Central.Classification.SeventeenCentral.Catalog.permute p (Central.Classification.SeventeenCentral.Catalog.permute h i)) ∧ (∀ (p h : Central.Classification.SeventeenCentral.Catalog.Pose) (i : Fin 10),act (compose p h) i=act p (act h i)) := by native_decide

def ear (src : Central.Classification.SeventeenCentral.Catalog.Root) : Central.Classification.SeventeenCentral.Annular.ShellSlot:=⟨src.ear%10,by omega⟩
def oriented {S : Finset Slot} {F : Central.Classification.SeventeenCentral.Annular.Frame} (C : Central.Classification.SeventeenCentral.Annular.Course S F) (p : Central.Classification.SeventeenCentral.Catalog.Pose) := decide (C.flip≠p.2.1)
def centerIndex (a : Slot) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (mirrored : Bool) (v : Fin 29) : Fin 29 :=
  if h : v.val<17 then Central.Classification.SeventeenCentral.Annular.o (a+(if mirrored then 2-(⟨v.val,h⟩:Slot) else ⟨v.val,h⟩))
  else Central.Classification.SeventeenCentral.Annular.inner (Central.Classification.SeventeenCentral.Catalog.permute p ⟨v.val-17,by have z:=v.isLt;omega⟩)
def indexing (a : Slot) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (b : Bool) : Fin 29 ↪ Fin 29:=
  ⟨centerIndex a p b,(by native_decide : ∀ (a : Slot) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (b : Bool),Function.Injective (centerIndex a p b)) a p b⟩
def raised (e : Central.Classification.SeventeenCentral.Annular.ShellSlot) (v : Fin 29) : Fin 29 :=
  if 17≤v.val ∧ v.val<27 then Central.Classification.SeventeenCentral.Annular.sh (e+((v.val-17:Nat):Central.Classification.SeventeenCentral.Annular.ShellSlot)) else v

theorem laws :
    (∀ (a : Slot) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (b : Bool) (i : Fin 12),
      indexing a p b (Central.Classification.SeventeenCentral.Annular.inner i)=Central.Classification.SeventeenCentral.Annular.inner (Central.Classification.SeventeenCentral.Catalog.permute p i)) ∧
    (∀ (a : Slot) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (e : Central.Classification.SeventeenCentral.Annular.ShellSlot) (old : Bool) (v : Fin 29),v.val<27 →
      indexing a p (decide (old≠p.2.1)) (raised e v)=
        relabeling a (act p e) old (if decide (old≠p.2.1) then DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.embedding v else v)) ∧
    (∀ (b : Bool) (v : Fin 29),v.val<27 → swapDeep b v=v ∧ (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.embedding v).val<27) := by native_decide

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

theorem marked_pose (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (E : EarOffset (origins D hb) C.frame C.cumulative)
    {src : Central.Classification.SeventeenCentral.Catalog.Root} (hit : src∈entries C.key (actualIndex C E)) :
    ∃ p : Central.Classification.SeventeenCentral.Catalog.Pose,act p (ear src)=Central.Classification.SeventeenCentral.Annular.cell C.cumulative E.marked ∧ Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key p := by
  obtain ⟨_,_,_,h,fix,mark⟩:=original_orbit hit
  let group:=compose C.pose h
  refine ⟨group,?_,?_⟩
  · change act (compose C.pose h) (ear src)=_
    rw [composition.2,show act h (ear src)=actualIndex C E from mark]
    exact (inverse C.pose (Central.Classification.SeventeenCentral.Annular.cell C.cumulative E.marked) 0).1
  · have maps : Central.Classification.SeventeenCentral.Catalog.embedding group=(Central.Classification.SeventeenCentral.Catalog.embedding h).trans (Central.Classification.SeventeenCentral.Catalog.embedding C.pose):=by
      apply Function.Embedding.ext
      intro i
      change Central.Classification.SeventeenCentral.Catalog.permute (compose C.pose h) i = Central.Classification.SeventeenCentral.Catalog.permute C.pose (Central.Classification.SeventeenCentral.Catalog.permute h i)
      exact composition.1 C.pose h i
    change Central.Classification.SeventeenCentral.Catalog.moved (Central.Classification.SeventeenCentral.Network.wordAt C.key) group=C.labels.faces
    have stableGraph : Central.Classification.SeventeenCentral.Catalog.moved (Central.Classification.SeventeenCentral.Network.wordAt C.key) h=Central.Classification.SeventeenCentral.Catalog.unpack (Central.Classification.SeventeenCentral.Network.wordAt C.key):=of_decide_eq_true fix
    have move : Central.Classification.SeventeenCentral.Catalog.moved (Central.Classification.SeventeenCentral.Network.wordAt C.key) group=(Central.Classification.SeventeenCentral.Catalog.moved (Central.Classification.SeventeenCentral.Network.wordAt C.key) h).image (fun f=>f.map (Central.Classification.SeventeenCentral.Catalog.embedding C.pose)):=by
      simp only [Central.Classification.SeventeenCentral.Catalog.moved,Finset.image_image]
      apply Finset.image_congr
      intro f _
      rw [maps,Function.comp_apply,Finset.map_map]
    rw [move,stableGraph];exact C.agrees

def labels (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (E : EarOffset (origins D hb) C.frame C.cumulative) (p : Central.Classification.SeventeenCentral.Catalog.Pose) :=
  (indexing E.origin p (oriented C.cumulative p)).trans C.labels.centers
def outerLabel (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (E : EarOffset (origins D hb) C.frame C.cumulative)
    (mirrored : Bool) := if mirrored then DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.source C E else sourceLabels C E

theorem true_prefix_label (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (E : EarOffset (origins D hb) C.frame C.cumulative)
    (e : Central.Classification.SeventeenCentral.Annular.ShellSlot) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (loc : act p e=Central.Classification.SeventeenCentral.Annular.cell C.cumulative E.marked)
    (v : Fin 29) (lo : v.val<27) :
    labels C E p (raised e v)=outerLabel C E (oriented C.cumulative p) v := by
  have same:=(laws.2.1 E.origin p e C.cumulative.flip v lo)
  rw [loc] at same
  change C.labels.centers (indexing _ _ _ (raised e v))=_
  rw [show indexing E.origin p (oriented C.cumulative p) (raised e v)=_ from same]
  cases b : oriented C.cumulative p with
  | false=>
    change decide (C.cumulative.flip≠p.2.1)=false at b
    simp only [b,ite_false,Bool.false_eq_true,outerLabel,sourceLabels,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.labels,Function.Embedding.trans_apply,
      (laws.2.2 _ v lo).1]
  | true=>
    change decide (C.cumulative.flip≠p.2.1)=true at b
    simp only [b,ite_true,outerLabel,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.source,sourceLabels,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.labels,Function.Embedding.trans_apply,
      (laws.2.2 _ (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.embedding v) (laws.2.2 false v lo).2).1]

theorem true_inner_label (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (E : EarOffset (origins D hb) C.frame C.cumulative)
    (p : Central.Classification.SeventeenCentral.Catalog.Pose) (i : Fin 12) : labels C E p (Central.Classification.SeventeenCentral.Annular.inner i)=Central.Classification.SeventeenCentral.Catalog.sites C.labels p i := by
  change C.labels.centers (indexing _ _ _ (Central.Classification.SeventeenCentral.Annular.inner i))=_
  rw [laws.1];exact C.labels.inner_at _

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource
