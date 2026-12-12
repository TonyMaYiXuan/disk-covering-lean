module

public import DiskCovering.N29.Lower.B17.K10.SecondAtlasBank

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster Zero.Classification.SeventeenTen.FanLength.ZeroSource
open DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.SecondFrontier
open scoped Classical Fin.NatCast

noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {S : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

def realizedFace (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (i : Fin 22) : {f // f∈D.labels.1} :=
  if i.val<12 then coreFace C (i.val:Nat) else outsideFace C (i.val-12:Nat)
def bit (F : Frame D S) (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (f : Face) :=
  decide (length (F.center (coreFace C f))<B17Unit22.SecondFrontier.boundary)
def actualFlags (F : Frame D S) (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) :=
  (pureFaces C.key).map (bit F C)

theorem central_label (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (f : Face) (v : Face)
    (m : v∈corners C.key f) : sites C v∈(coreFace C f).val := by
  rcases (by simpa only [corners,verts,Finset.mem_insert,Finset.mem_singleton] using m :
    v=(corner C.key f).1 ∨ v=(corner C.key f).2.1 ∨ v=(corner C.key f).2.2) with h|h|h
  all_goals subst v;simp [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.central,verts,lift3]

theorem bits (F : Frame D S) (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (inner : Inner D S) (f : Face) :
    hot C.key (actualFlags F C) f=bit F C f := by
  by_cases hit : f∈pureFaces C.key
  · have lt:=List.idxOf_lt_length_of_mem hit
    simp [hot,List.getD_eq_getElem?_getD,actualFlags,List.getElem?_eq_getElem lt,List.getElem_idxOf lt]
  · have high : 10∈corners C.key f ∨ 11∈corners C.key f := by
      by_contra! miss
      exact hit (List.mem_filter.mpr ⟨by simp,decide_eq_true miss⟩)
    have member (j : Face) (big : 10≤j.val) (mem : j∈corners C.key f) :=
      F.near_core (coreFace C f) (sites C j) (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.actual_degree C inner j big).1 (central_label C f j mem)
    have good : bit F C f=true := by
      apply decide_eq_true
      rcases high with h|h
      · exact member 10 (by decide) h
      · exact member 11 (by decide) h
    rw [good]
    simp [hot,actualFlags,List.idxOf_eq_length hit,List.getD_eq_getElem?_getD]

theorem outside_cold (F : Frame D S) (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (j : RimIndex) :
    B17Unit22.SecondFrontier.boundary≤length (F.center (outsideFace C j)) := by
  let o:=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose j
  have inside : o∈(outsideFace C j).val:=by simp [verts,side,o]
  have inRim : o∈positiveOwners d := by
    unfold o Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner;rw [owner_at_pose]
    exact (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  exact (F.near_owner _ o inRim inside).le

theorem side_label (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (j : Fin 22) (a : RimIndex)
    (m : Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex a∈sideCorners j C.key) : shellPoint C a∈(realizedFace C j).val := by
  by_cases inside : j.val<12
  · exact (by simpa [realizedFace,inside,shellPoint] using
      central_label C (j.val:Nat) (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex a) (by simpa [sideCorners,inside] using m))
  · let s : RimIndex:=(j.val-12:Nat)
    have eq : Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex a=Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex s ∨ Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex a=Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex (s+1) := by
      simpa [sideCorners,inside,s] using m
    have inj : Function.Injective Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex := by decide
    rcases eq with h|h
    all_goals rw [inj h];simp [realizedFace,inside,side,verts,shellPoint,s]

structure Realized (F : Frame D S) (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) where
  row : Row
  catalogued : ∃ b∈books,b.key=C.key ∧ row∈b.rows
  size : 5≤row.walk.length ∧ row.walk.length≤10
  chain_valid : chain C.key row=true
  ranges_valid : ranges C.key row=true
  simple : (row.walk.map Step.a).Nodup
  joined : row.walk.map Step.b=(row.walk.map Step.a).rotate 1
  next : ∀ j, (row.walk.get j).b = (row.walk.get (finRotate row.walk.length j)).a
  pairId : ∀ i j : Fin row.walk.length,
    ({(row.walk.get i).a,(row.walk.get i).b}:Finset RimIndex)={(row.walk.get j).a,(row.walk.get j).b} → i=j
  distinct : ∀ e∈row.walk,e.a≠e.b
  contact : ∀ e∈row.walk,length (F.center (coreFace C e.inner))<B17Unit22.SecondFrontier.boundary ∧
    B17Unit22.SecondFrontier.boundary≤length (F.center (realizedFace C e.outer)) ∧
    ∀ i∈[shellPoint C e.a,shellPoint C e.b],i∈(coreFace C e.inner).val ∧ i∈(realizedFace C e.outer).val

theorem Realized.actual {F : Frame D S} {C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover} (R : Realized F C) :
    ∀ e∈R.row.walk,cuts F (coreFace C e.inner) (realizedFace C e.outer) (shellPoint C e.a) (shellPoint C e.b) := by
  intro e mem
  obtain ⟨lo,hi,ends⟩:=R.contact e mem
  exact crossing F _ _ lo hi ends

/-- Every chosen edge comes from the original nearest-point segments on this diagram. -/
theorem original (F : Frame D S) (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (inner : Inner D S)
    (link : decide (∃ f∈Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.model C.key,10∈f ∧ 11∈f)=true) : Nonempty (Realized F C) := by
  let pred : Book → Bool := fun book => decide (book.key=C.key)
  have hasBook : books.any pred = true := complete C.key link
  obtain ⟨book,mem,key⟩:=List.any_eq_true.mp hasBook
  have eq : book.key=C.key := of_decide_eq_true (show decide (book.key=C.key)=true from key)
  obtain ⟨row,rowMem,flags,validRow⟩:=select book (List.all_eq_true.mp paid book mem) (actualFlags F C)
    (by simp [actualFlags,eq])
  unfold valid at validRow
  obtain ⟨lo,hi,chainOk,rangeOk,simple,joins,next,pairId,distinct,clean⟩:=of_decide_eq_true validRow
  rw [eq,flags] at clean
  rw [eq] at chainOk rangeOk
  refine ⟨⟨row,⟨book,mem,eq,rowMem⟩,⟨lo,hi⟩,chainOk,rangeOk,simple,joins,next,pairId,distinct,?_⟩⟩
  intro e step
  obtain ⟨near,far,ends⟩:=clean e step
  rw [bits F C inner] at near
  have outerCost : B17Unit22.SecondFrontier.boundary≤length (F.center (realizedFace C e.outer)) := by
    by_cases h : e.outer.val<12
    · have h0 : bit F C (e.outer.val:Nat)=false := by simpa [cold,h,bits F C inner] using far
      simpa [realizedFace,h] using le_of_not_gt (of_decide_eq_false h0)
    · simpa [realizedFace,h] using outside_cold F C (e.outer.val-12:Nat)
  refine ⟨of_decide_eq_true near,outerCost,?_⟩
  intro i atEnd
  have each (k : RimIndex) (hm : k∈[e.a,e.b]) : shellPoint C k∈(coreFace C e.inner).val ∧ shellPoint C k∈(realizedFace C e.outer).val :=
    ⟨central_label C e.inner (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex k) (ends k hm).1,side_label C e.outer k (ends k hm).2⟩
  rcases List.mem_cons.mp atEnd with rfl|rest
  · exact each e.a (by simp)
  · obtain rfl:=List.mem_singleton.mp rest
    exact each e.b (by simp)
end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas
