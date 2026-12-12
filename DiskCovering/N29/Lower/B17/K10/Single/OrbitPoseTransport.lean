module

public import DiskCovering.N29.Lower.B17.K10.Single.OrbitSupply
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitWindow
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitSupply

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.PoseTransport
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (EarOffset word)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (inner)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.Geometry.Circle (mirror)

open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Central.Classification.SeventeenCentral K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress

def inversePose (p:Central.Classification.SeventeenCentral.Catalog.Pose):Central.Classification.SeventeenCentral.Catalog.Pose:=(recover p 0,p.2.1,p.2.2)
def between (p t:Central.Classification.SeventeenCentral.Catalog.Pose):Central.Classification.SeventeenCentral.Catalog.Pose:=compose (inversePose p) t
def actWord (h:Central.Classification.SeventeenCentral.Catalog.Pose) (w:List Int):List Int:=if h.2.1 then DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.reverseWord w else w
def actCode (h:Central.Classification.SeventeenCentral.Catalog.Pose) (c:Nat):Nat:=packed (actWord h (restored c))
def acted (h:Central.Classification.SeventeenCentral.Catalog.Pose) (s:Central.Classification.SeventeenCentral.SourceRods.Word):Central.Classification.SeventeenCentral.SourceRods.Word:=
  packet s.shape (recover h s.ear) (actWord h s.cuts.toList)
def stabilizer (k:Fin 471) (e:Fin 10):List Central.Classification.SeventeenCentral.Catalog.Pose:=(group k).filter (fun h=>act h e==e)

/-- Maps each of the 29 labels of the second chart to the identical site in the first chart. -/
def relabel (h:Central.Classification.SeventeenCentral.Catalog.Pose) (v:Fin 29):Fin 29:=
  if hv:v.val<17 then Central.Classification.SeventeenCentral.Annular.o (if h.2.1 then 2-(⟨v.val,hv⟩:Fin 17) else ⟨v.val,hv⟩)
  else Central.Classification.SeventeenCentral.Annular.inner (Central.Classification.SeventeenCentral.Catalog.permute h ⟨v.val-17,by have hi:=v.isLt;omega⟩)

theorem group_laws :
    (∀ p t:Central.Classification.SeventeenCentral.Catalog.Pose,compose p (between p t)=t) ∧
    (∀ (p h:Central.Classification.SeventeenCentral.Catalog.Pose) (i:Fin 10),recover (compose p h) i=recover h (recover p i)) ∧
    (∀ (h:Central.Classification.SeventeenCentral.Catalog.Pose) (i:Fin 10),recover h i=i ↔ act h i=i) ∧
    (∀ h:Central.Classification.SeventeenCentral.Catalog.Pose,h∈poses) ∧
    (∀ h:Central.Classification.SeventeenCentral.Catalog.Pose,relabel h (Central.Classification.SeventeenCentral.Annular.o 1)=Central.Classification.SeventeenCentral.Annular.o 1 ∧
      relabel h (Central.Classification.SeventeenCentral.Annular.inner 10)=Central.Classification.SeventeenCentral.Annular.inner (if h.2.2 then 11 else 10) ∧
      relabel h (Central.Classification.SeventeenCentral.Annular.inner 11)=Central.Classification.SeventeenCentral.Annular.inner (if h.2.2 then 10 else 11)):=by native_decide

theorem physical_indices : ∀ (a:Fin 17) (p h:Central.Classification.SeventeenCentral.Catalog.Pose) (flip:Bool) (v:Fin 29),
    indexing a (compose p h) (decide (flip≠(compose p h).2.1)) v=
      indexing a p (decide (flip≠p.2.1)) (relabel h v):=by native_decide

theorem pose_map (code:Nat) (p h:Central.Classification.SeventeenCentral.Catalog.Pose):
    Central.Classification.SeventeenCentral.Catalog.moved code (compose p h)=(Central.Classification.SeventeenCentral.Catalog.moved code h).image (fun f=>f.map (Central.Classification.SeventeenCentral.Catalog.embedding p)):=by
  have maps:Central.Classification.SeventeenCentral.Catalog.embedding (compose p h)=(Central.Classification.SeventeenCentral.Catalog.embedding h).trans (Central.Classification.SeventeenCentral.Catalog.embedding p):=by
    apply Function.Embedding.ext
    intro i
    exact composition.1 p h i
  simp only [Central.Classification.SeventeenCentral.Catalog.moved,Finset.image_image,maps]
  apply Finset.image_congr
  intro f _
  exact (Finset.map_map (Central.Classification.SeventeenCentral.Catalog.embedding h) (Central.Classification.SeventeenCentral.Catalog.embedding p) f).symm

set_option maxRecDepth 1000000 in
theorem word_receipt : DiskCovering.N29.Lower.B17.B17Unit22.words.all (fun w=>decide (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.reverseWord (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.reverseWord w)=w ∧ packed w<4^11))=true:=by
  native_decide

theorem valid_word (h:Central.Classification.SeventeenCentral.Catalog.Pose) {w:List Int} (good:w∈DiskCovering.N29.Lower.B17.B17Unit22.words):actWord h w∈DiskCovering.N29.Lower.B17.B17Unit22.words:=by
  unfold actWord
  split
  · exact DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.belongs good
  · exact good

theorem reflected_word {w:List Int} (good:w∈DiskCovering.N29.Lower.B17.B17Unit22.words) (b:Bool) (h:Central.Classification.SeventeenCentral.Catalog.Pose):
    usedWord (Bool.xor b h.2.1) w=actWord h (usedWord b w):=by
  have twice:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.reverseWord (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.reverseWord w)=w:=(of_decide_eq_true (List.all_eq_true.mp word_receipt w good)).1
  cases b <;> cases mirror:h.2.1 <;> simp [actWord,usedWord,mirror,twice]

theorem packed_action (h:Central.Classification.SeventeenCentral.Catalog.Pose) {w:List Int} (ok:w∈DiskCovering.N29.Lower.B17.B17Unit22.words):
    restored (actCode h (packed w))=actWord h w:=by
  rw [actCode,of_decide_eq_true (List.all_eq_true.mp faithful w ok)]
  exact of_decide_eq_true (List.all_eq_true.mp faithful _ (valid_word h ok))

def number (e:Fin 10) (w:Nat):Nat:=4^11*e.val+w
theorem decode_number (e:Fin 10) {w:List Int} (ok:w∈DiskCovering.N29.Lower.B17.B17Unit22.words):
    number e (packed w)/4^11=e.val ∧ number e (packed w)%4^11=packed w:=by
  have below:packed w<4^11:=(of_decide_eq_true (List.all_eq_true.mp word_receipt w ok)).2
  simp only [number,Nat.mul_add_div (by decide : 0<4^11),Nat.div_eq_of_lt below,Nat.add_zero,
    Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt below,true_and]

def catalogGroups:Vector (List Central.Classification.SeventeenCentral.Catalog.Pose) 471:=Vector.ofFn group
theorem group_at (k:Fin 471):catalogGroups.get k=group k:=by
  change (Vector.ofFn group)[k.val]=group k
  simp only [Vector.getElem_ofFn]
attribute [irreducible] catalogGroups
def candidates (k:Fin 471) (e:Fin 10) (w:Nat):List Nat:=
  (catalogGroups.get k).map (fun h=>number (recover h e) (actCode h w))
def canonical (k:Fin 471) (e:Fin 10) (w:Nat):Nat:=(candidates k e w).min?.getD 0

noncomputable section
variable {n:Nat} {d:Fin n→Point} {r:ℝ} {m:Fin n→Rim} {D:PhysicalDiagram d m r}
variable {Q:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cv:covers n d r}
variable {C:Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cv}

theorem agrees_iff (p h:Central.Classification.SeventeenCentral.Catalog.Pose) (same:Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key p):
    Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key (compose p h) ↔ h∈group C.key:=by
  let code:=Central.Classification.SeventeenCentral.Catalog.patterns[C.key.val]?.getD 0
  have base:Central.Classification.SeventeenCentral.Catalog.moved code p=C.labels.faces:=same
  change Central.Classification.SeventeenCentral.Catalog.moved code (compose p h)=C.labels.faces ↔ _
  rw [←base,pose_map]
  change (Central.Classification.SeventeenCentral.Catalog.moved code h).image (fun f=>f.map (Central.Classification.SeventeenCentral.Catalog.embedding p))=
    (Central.Classification.SeventeenCentral.Catalog.unpack code).image (fun f=>f.map (Central.Classification.SeventeenCentral.Catalog.embedding p)) ↔ _
  rw [(Finset.image_injective (Finset.map_injective (Central.Classification.SeventeenCentral.Catalog.embedding p))).eq_iff]
  constructor
  · intro fixed;exact List.mem_filter.mpr ⟨group_laws.2.2.2.1 h,decide_eq_true fixed⟩
  · intro hit;exact of_decide_eq_true (List.mem_filter.mp hit).2

theorem between_agrees (p t:Central.Classification.SeventeenCentral.Catalog.Pose) (a:Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key p) (b:Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key t):
    between p t∈group C.key:=(agrees_iff p _ a).mp (by simpa only [group_laws.1] using b)

theorem address (E:EarOffset (origins D hb) C.frame C.cumulative) (p h:Central.Classification.SeventeenCentral.Catalog.Pose):
    DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.address C E (compose p h)=recover h (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.address C E p):=group_laws.2.1 _ _ _

theorem true_labels (E:EarOffset (origins D hb) C.frame C.cumulative) (p h:Central.Classification.SeventeenCentral.Catalog.Pose) (v:Fin 29):
    DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.labels C E (compose p h) v=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.labels C E p (relabel h v):=by
  exact congrArg C.labels.centers (physical_indices E.origin p h C.cumulative.flip v)

theorem word_at (E:EarOffset (origins D hb) C.frame C.cumulative) (ok:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.word E∈DiskCovering.N29.Lower.B17.B17Unit22.words)
    (p h:Central.Classification.SeventeenCentral.Catalog.Pose):usedWord (oriented C.cumulative (compose p h)) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.word E)=
      actWord h (usedWord (oriented C.cumulative p) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.word E)):=by
  have orientation:oriented C.cumulative (compose p h)=Bool.xor (oriented C.cumulative p) h.2.1:=by
    cases f:C.cumulative.flip <;> cases g:p.2.1 <;> cases t:h.2.1 <;> simp [oriented,compose,f,g,t]
  rw [orientation];exact reflected_word ok _ _

theorem sheet (E:EarOffset (origins D hb) C.frame C.cumulative) (ok:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.word E∈DiskCovering.N29.Lower.B17.B17Unit22.words)
    (p h:Central.Classification.SeventeenCentral.Catalog.Pose):DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.sheetAt C E (compose p h)=acted h (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.sheetAt C E p):=by
  simp only [acted,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.sheetAt,packet,List.toList_toArray,address E p h,word_at E ok p h]

theorem other_pose (X:Chart C) (p t:Central.Classification.SeventeenCentral.Catalog.Pose) (a:Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key p) (b:Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key t):
    let h:=between p t
    h∈group C.key ∧ DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.sheetAt C X.ear t=acted h (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.sheetAt C X.ear p) ∧
      (∀ v,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.labels C X.ear t v=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.labels C X.ear p (relabel h v)) ∧
      (∃ i:Fin book.size,(DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.sheetAt C X.ear t).cuts=(restored book[i.val]).toArray):=by
  refine ⟨between_agrees p t a b,?_,?_,actual_slot C X.ear X.allowed t⟩
  · simpa only [group_laws.1] using sheet X.ear X.allowed p (between p t)
  · intro v;simpa only [group_laws.1] using true_labels X.ear p (between p t) v

def originalWord (X:Chart C) (p:Central.Classification.SeventeenCentral.Catalog.Pose):List Int:=usedWord (oriented C.cumulative p) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.word X.ear)
def originalCode (X:Chart C) (p:Central.Classification.SeventeenCentral.Catalog.Pose):Nat:=packed (originalWord X p)
theorem original_member (X:Chart C) (p:Central.Classification.SeventeenCentral.Catalog.Pose):originalWord X p∈DiskCovering.N29.Lower.B17.B17Unit22.words:=by
  cases eq:oriented C.cumulative p <;> simp [originalWord,usedWord,eq,X.allowed,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.belongs X.allowed]

theorem assigned (X:Chart C) (p h:Central.Classification.SeventeenCentral.Catalog.Pose):
    originalCode X (compose p h)=actCode h (originalCode X p):=by
  have law : restored (packed (originalWord X p))=originalWord X p :=
    of_decide_eq_true (List.all_eq_true.mp faithful _ (original_member X p))
  change packed (usedWord _ (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.word X.ear))=packed (actWord h (restored (packed (originalWord X p))))
  rw [law]
  exact congrArg packed (word_at X.ear X.allowed p h)

/-- Every number visited by the compact dispatcher is the ear and packed word of a genuine original pose. -/
theorem visits (X:Chart C) (p:Central.Classification.SeventeenCentral.Catalog.Pose) (a:Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key p) (slot:Nat):
    slot∈candidates C.key (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.address C X.ear p) (originalCode X p) ↔
    ∃ t:Central.Classification.SeventeenCentral.Catalog.Pose,Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key t ∧
      number (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.address C X.ear t) (originalCode X t)=slot:=by
  simp only [candidates,group_at]
  constructor
  · intro hit
    obtain ⟨h,mem,id⟩:=List.mem_map.mp hit
    exact ⟨compose p h,(agrees_iff p h a).mpr mem,by simpa only [address,assigned] using id⟩
  · rintro ⟨t,b,id⟩
    let h:=between p t
    refine List.mem_map.mpr ⟨h,between_agrees p t a b,?_⟩
    have law:=congrArg₂ number (address X.ear p h) (assigned X p h)
    rw [show compose p h=t from group_laws.1 p t,id] at law
    exact law.symm

/-- The least address is attained in the original physical family, and so is independent of the starting pose. -/
theorem canonical_pose (X:Chart C) (p:Central.Classification.SeventeenCentral.Catalog.Pose) (a:Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key p):
    let c:=canonical C.key (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.address C X.ear p) (originalCode X p)
    (∃ t:Central.Classification.SeventeenCentral.Catalog.Pose,Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key t ∧ number (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.address C X.ear t) (originalCode X t)=c) ∧
    ∀ t:Central.Classification.SeventeenCentral.Catalog.Pose,Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key t → c≤number (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.address C X.ear t) (originalCode X t):=by
  let ds:=candidates C.key (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.address C X.ear p) (originalCode X p)
  have mem:number (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.address C X.ear p) (originalCode X p)∈ds:=(visits X p a _).mpr ⟨p,a,rfl⟩
  obtain ⟨z,found⟩:=Option.isSome_iff_exists.mp (List.isSome_min?_of_mem mem)
  have eq:canonical C.key (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.address C X.ear p) (originalCode X p)=z:=by
    change ds.min?.getD 0=z;simp only [found,Option.getD_some]
  dsimp only;rw [eq]
  have best:=List.min?_eq_some_iff.mp found
  exact ⟨(visits X p a _).mp best.1,fun t b=>best.2 _ ((visits X p a _).mpr ⟨t,b,rfl⟩)⟩

theorem canonical_invariant (X:Chart C) (p t:Central.Classification.SeventeenCentral.Catalog.Pose) (a:Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key p)
    (b:Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key t):
    canonical C.key (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.address C X.ear p) (originalCode X p)=
      canonical C.key (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.address C X.ear t) (originalCode X t):=by
  have left:=canonical_pose X p a
  have right:=canonical_pose X t b
  obtain ⟨u,fit,id⟩:=left.1
  obtain ⟨v,agree,eq⟩:=right.1
  have lower := left.2 v agree
  have upper := right.2 u fit
  rw [eq] at lower
  rw [id] at upper
  exact le_antisymm lower upper

theorem canonical_at (X:Chart C) (p:Central.Classification.SeventeenCentral.Catalog.Pose) (a:Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key p):
    let c:=canonical C.key (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.address C X.ear p) (originalCode X p)
    ∃ t:Central.Classification.SeventeenCentral.Catalog.Pose,Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key t ∧
      c/4^11=(DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.address C X.ear t).val ∧ c%4^11=originalCode X t:=by
  obtain ⟨t,b,id⟩:=(canonical_pose X p a).1
  dsimp only
  refine ⟨t,b,?_⟩
  rw [←id]
  exact decode_number (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.address C X.ear t) (w:=originalWord X t) (original_member X t)

/-- The 39 face labels agree as physical triples, with a unique new index for each original face. -/
theorem faces (X:Chart C) (p t:Central.Classification.SeventeenCentral.Catalog.Pose) (a:Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key p) (b:Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key t)
    (j:Fin 39):∃! k:Fin 39,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Frontier.originalFace C X.ear t k=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Frontier.originalFace C X.ear p j:=by
  obtain ⟨_,_,_,left,_⟩:=X.each p a
  obtain ⟨_,_,_,right,_⟩:=X.each t b
  have found:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Frontier.originalFace C X.ear p j∈Finset.univ.image (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Frontier.originalFace C X.ear t):=by
    rw [right,←left];exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  obtain ⟨k,_,hit⟩:=Finset.mem_image.mp found
  have inject:Function.Injective (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Frontier.originalFace C X.ear t):=
    (Finset.map_injective (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.labels C X.ear t)).comp (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Frontier.rows_injective (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.sheetAt C X.ear t) rfl)
  exact ⟨k,hit,fun q eq=>inject (eq.trans hit.symm)⟩

theorem stabilizer_address (E:EarOffset (origins D hb) C.frame C.cumulative) (p h:Central.Classification.SeventeenCentral.Catalog.Pose)
    (inGroup:h∈stabilizer C.key (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.address C E p)):
    h∈group C.key ∧ DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.address C E (compose p h)=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.address C E p:=by
  obtain ⟨mem,fix⟩:=List.mem_filter.mp inGroup
  exact ⟨mem,(address E p h).trans ((group_laws.2.2.1 _ _).mpr (beq_iff_eq.mp fix))⟩

/-- Reuse a sign-sensitive original Schur rectangle at the transported ear and exact owner word. -/
theorem window (X:Chart C) (M:CappedMinimum 29 n r d) (cap:r≤(Root.cap:ℝ)) (p h:Central.Classification.SeventeenCentral.Catalog.Pose)
    (same:Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key p) (inGroup:h∈group C.key) (c:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Record)
    (valid:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.checked c=true) (shape:C.key=c.key) (ear:recover h (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.address C X.ear p)=c.earIndex)
    (cuts:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.inside c.data.box (actWord h (usedWord (oriented C.cumulative p) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.word X.ear)))):False:=by
  apply DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Window.excluded C M cap X.ear X.allowed (compose p h) ((agrees_iff p h same).mpr inGroup) c valid shape
  · exact (address X.ear p h).trans ear
  · simpa only [word_at X.ear X.allowed p h] using cuts

/-- A decoded integer matrix likewise applies in the second chart of the very same original diagram. -/
theorem direct (X:Chart C) (M:CappedMinimum 29 n r d) (cap:r≤(Root.cap:ℝ)) (p h:Central.Classification.SeventeenCentral.Catalog.Pose)
    (same:Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key p) (inGroup:h∈group C.key) (c:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Direct.Record) (valid:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Direct.checked c=true)
    (shape:c.key=C.key) (ear:c.earIndex=(acted h (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.sheetAt C X.ear p)).ear)
    (cuts:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Direct.word c=(acted h (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.sheetAt C X.ear p)).cuts):False:=by
  apply DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Direct.excluded C M cap X.ear X.allowed (compose p h) ((agrees_iff p h same).mpr inGroup) c valid shape
  · simpa only [sheet X.ear X.allowed p h] using ear
  · simpa only [sheet X.ear X.allowed p h] using cuts
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.PoseTransport
