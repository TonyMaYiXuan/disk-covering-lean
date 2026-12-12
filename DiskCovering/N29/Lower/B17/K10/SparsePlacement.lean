module

public import DiskCovering.N29.Lower.B17.K10.SparseRows

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource
open DiskCovering.N29.Lower.Classification (CappedMinimum Listed PhysicalDiagram Rim StrictArcFamily TurnBox positiveOwners)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress
open scoped Classical
noncomputable section

def usedWord (b : Bool) (w : List Int) := if b then DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.reverseWord w else w
def centers {n : ℕ} (b : Bool) (d : Fin n→Point) := if b then DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.sites d else d
def marks {n : ℕ} (b : Bool) (m : Fin n→Rim) := if b then DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.rim ∘ m else m
def border {n : ℕ} (b : Bool) (s : Finset (Fin n×Fin n)) := if b then s.image Prod.swap else s
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

theorem actual_diagram (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (b : Bool) :
    ∃ H : PhysicalDiagram (centers b d) (marks b mark) r,H.labels.1=D.labels.1 ∧ H.labels.2=border b D.labels.2 := by
  cases b with
  | false=>exact ⟨D,rfl,rfl⟩
  | true =>
    obtain ⟨H, eq⟩ := DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.diagram D L cap
    refine ⟨H, ?_, ?_⟩
    · rw [eq]
      rfl
    · rw [eq]
      rfl

theorem boundary (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (E : EarOffset (origins D hb) C.frame C.cumulative) (b : Bool) :
    ∃ u : TurnBox 17,Listed (positiveOwners (centers b d)) (border b D.labels.2) (rimOrder (outerLabel C E b)) ∧
      StrictArcFamily (rimOrder (outerLabel C E b)) (centers b d) u := by
  obtain ⟨t,order,arcs,anchors⟩:=actual_arcs C E
  cases b with
  | false=>
    change ∃ t : TurnBox 17,Listed (positiveOwners d) D.labels.2 (rimOrder (sourceLabels C E)) ∧ StrictArcFamily (rimOrder (sourceLabels C E)) d t
    rw [source_rim];exact ⟨t,order,arcs⟩
  | true=>
    obtain ⟨u,family,_⟩:=rotated_arcs arcs 3
    change ∃ t : TurnBox 17,Listed (positiveOwners (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.sites d)) (D.labels.2.image Prod.swap) (rimOrder (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.source C E)) ∧ StrictArcFamily (rimOrder (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.source C E)) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.sites d) t
    rw [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.order_sync]
    exact ⟨DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.reverseTurns u,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.order (shift_listed order 3),DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.arcs family⟩

theorem boundary_labels (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (E : EarOffset (origins D hb) C.frame C.cumulative)
    (e : Central.Classification.SeventeenCentral.Annular.ShellSlot) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (loc : act p e=Central.Classification.SeventeenCentral.Annular.cell C.cumulative E.marked) :
    rimOrder (labels C E p)=rimOrder (outerLabel C E (oriented C.cumulative p)) := by
  funext i
  have a:=(by decide : ∀ (e : Central.Classification.SeventeenCentral.Annular.ShellSlot) (i : Slot),raised e (site i.val)=site i.val ∧ (site i.val).val<27) e i
  simpa only [rimOrder, a.1] using true_prefix_label C E e p loc (site i.val) a.2

theorem outer_face (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (E : EarOffset (origins D hb) C.frame C.cumulative)
    (member : word E∈DiskCovering.N29.Lower.B17.B17Unit22.words) (e : Central.Classification.SeventeenCentral.Annular.ShellSlot) (p : Central.Classification.SeventeenCentral.Catalog.Pose)
    (loc : act p e=Central.Classification.SeventeenCentral.Annular.cell C.cumulative E.marked) (i : Fin 27) :
    let b:=oriented C.cumulative p;let w:=usedWord b (word E)
    (Central.Classification.SeventeenCentral.SourceRods.row (packet C.key e w) ⟨i.val,by have z:=i.isLt;omega⟩).map (labels C E p)∈D.labels.1 := by
  let b:=oriented C.cumulative p;let w:=usedWord b (word E);let a:=relative e i
  have both:=occupied E member
  have enough : Occupied w:=by cases h : b with
    | false=>simpa [w,usedWord,h] using both.1
    | true=>simpa [w,usedWord,h] using both.2
  obtain ⟨row,lo⟩:=row_prefix C.key e w enough i
  have actual : labelledTriangle (outerLabel C E b) (raw w a.val)∈D.labels.1:=by
    cases h : b with
    | false=>simpa [w,usedWord,h,outerLabel] using actual_prefix C E a
    | true=>simpa [w,usedWord,h,outerLabel] using DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.outer C E member a
  change (Central.Classification.SeventeenCentral.SourceRods.row (packet C.key e w) _).map (labels C E p)∈_
  rw [row]
  have eq : (outerSet e (raw w a.val)).map (labels C E p)=(DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.triangle (raw w a.val)).image (outerLabel C E b):=by
    rw [outerSet,Finset.map_eq_image,Finset.image_image]
    apply Finset.image_congr;intro v m;exact true_prefix_label C E e p loc v (lo v m)
  rw [eq];simpa only [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.triangle,Finset.image_image,Function.comp_def,labelledTriangle] using actual

theorem central_face (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (E : EarOffset (origins D hb) C.frame C.cumulative)
    (e : Central.Classification.SeventeenCentral.Annular.ShellSlot) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (identity : Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key p) (w : List Int) (i : Fin 12) :
    (Central.Classification.SeventeenCentral.SourceRods.row (packet C.key e w) ⟨27+i.val,by have z:=i.isLt;omega⟩).map (labels C E p)∈D.labels.1 := by
  have h : Central.Classification.SeventeenCentral.Network.faceAt C.key i∈Central.Classification.SeventeenCentral.Catalog.unpack (Central.Classification.SeventeenCentral.Network.wordAt C.key):=by
    rw [←(Central.Classification.SeventeenCentral.Network.original_faces C.key).2];exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have fin:=(Finset.mem_image_of_mem (fun f : Finset (Fin 12)=>f.map (Central.Classification.SeventeenCentral.Catalog.sites C.labels p)) h)
  rw [Central.Classification.SeventeenCentral.Network.wordAt, Central.Classification.SeventeenCentral.Catalog.transport C.labels C.key p identity] at fin
  rw [row_center,Finset.map_eq_image,Finset.image_image]
  have eq : (fun x=>labels C E p (Central.Classification.SeventeenCentral.Annular.inner x))=Central.Classification.SeventeenCentral.Catalog.sites C.labels p:=funext (true_inner_label C E p)
  change (Central.Classification.SeventeenCentral.Network.faceAt C.key (facePosition.get i)).image (fun x=>labels C E p (Central.Classification.SeventeenCentral.Annular.inner x))∈_
  rw [eq,source_order,←Finset.map_eq_image]
  exact (Finset.mem_filter.mp fin).1

structure Placed (D : PhysicalDiagram d mark r) (src : Central.Classification.SeventeenCentral.Catalog.Root) where
  pattern : Fin 471
  original_shape : src.pattern=pattern.val
  word : List Int
  allowed : word∈DiskCovering.N29.Lower.B17.B17Unit22.words
  label : Fin 29 ↪ Fin n
  turns : TurnBox 17
  order : Listed (positiveOwners d) D.labels.2 (rimOrder label)
  arcs : StrictArcFamily (rimOrder label) d turns
  faces : ∀ j : Fin 39,(Central.Classification.SeventeenCentral.SourceRods.row (packet pattern (ear src) word) j).map label∈D.labels.1

theorem placed_at (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (E : EarOffset (origins D hb) C.frame C.cumulative)
    (member : word E∈DiskCovering.N29.Lower.B17.B17Unit22.words) {src : Central.Classification.SeventeenCentral.Catalog.Root} (hit : src∈entries C.key (actualIndex C E))
    (p : Central.Classification.SeventeenCentral.Catalog.Pose) (markAt : act p (ear src)=Central.Classification.SeventeenCentral.Annular.cell C.cumulative E.marked)
    (geometry : Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key p) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) :
    let b:=oriented C.cumulative p
    ∃ (H : PhysicalDiagram (centers b d) (marks b mark) r),
      H.labels.1=D.labels.1 ∧ H.labels.2=border b D.labels.2 ∧ ∃ T : Placed H src,T.word=usedWord b (word E) := by
  let b:=oriented C.cumulative p;let w:=usedWord b (word E)
  have good : w∈DiskCovering.N29.Lower.B17.B17Unit22.words:=by cases h : b <;> simp [w,usedWord,h,member,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.belongs member]
  obtain ⟨H,faces,edges⟩:=actual_diagram D L cap b
  obtain ⟨t,listed,family⟩:=boundary C E b
  have sync:=boundary_labels C E (ear src) p markAt
  refine ⟨H,faces,edges,⟨C.key,(original_orbit hit).2.1,w,good,labels C E p,t,?_,?_,?_⟩,rfl⟩
  · rw [sync,edges];exact listed
  · rw [sync];exact family
  · intro j;rw [faces]
    by_cases low : j.val<27
    · exact outer_face C E member (ear src) p markAt ⟨j.val,low⟩
    · let i : Fin 12:=⟨j.val-27,by have z:=j.isLt;omega⟩
      have equal : (⟨27+i.val,by have z:=i.isLt;omega⟩:Fin 39)=j:=Fin.ext (by dsimp [i];omega)
      rw [←equal];exact central_face C E (ear src) p geometry w i

theorem placed (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (E : EarOffset (origins D hb) C.frame C.cumulative)
    (member : word E∈DiskCovering.N29.Lower.B17.B17Unit22.words) {src : Central.Classification.SeventeenCentral.Catalog.Root} (hit : src∈entries C.key (actualIndex C E))
    (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) : ∃ (b : Bool) (H : PhysicalDiagram (centers b d) (marks b mark) r),
      H.labels.1=D.labels.1 ∧ H.labels.2=border b D.labels.2 ∧ ∃ T : Placed H src,T.word=usedWord b (word E) := by
  obtain ⟨p,markAt,geometry⟩:=marked_pose C E hit
  exact ⟨oriented C.cumulative p,placed_at C E member hit p markAt geometry L cap⟩

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource
