module

public import DiskCovering.N29.Lower.B17.K10.Single.ChordTable
public import DiskCovering.N29.Lower.B17.K10.Single.EightAngles

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.Physical
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (innerRows inside_count)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Central.Classification.SeventeenCentral Zero.Classification.SeventeenTen.FanLength.ZeroSource Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter Fan.B17Unit22.FanScalar
open scoped BigOperators Classical Fin.NatCast

def vertices (t:Ticket) (j:Face) := Finset.univ.image (tv t j)
def widen (i:Fin 12) : Node:=(i.val:Node)
def coreId (j:Face) : Fin 12:=(j.val:Fin 12)
def rimId (j:Face) : Fin 10:=(j.val-12:Nat)
def named (t:Ticket) (j:Face) : Finset Node:=
  if j.val<12 then (verts (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.corner (tk t) (coreId j))).image widen else
    let v:=rimId j;{widen (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex (v+1)),widen (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex v),((12+v.val:Nat):Node)}
def findSlot (t:Ticket) (j:Face):Face:=((List.finRange 22).find? (fun s=>decide (vertices t j=named t s))).getD 0
def edgeAt (t:Ticket) (j:Face) (h:Fin 3):Node×Node:=let a:=tv t j (h+1);let b:=tv t j (h+2);(min a b,max a b)
def shape (t:Ticket):=decide (Function.Bijective (findSlot t) ∧
    (∀ j,vertices t j=named t (findSlot t j)) ∧
    (∀ b:Bool,((Finset.univ : Finset Face).filter (fun j=>(if b then 11 else 10:Node)∈vertices t j)).card=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.degree (tk t) (if b then 11 else 10)) ∧
    (∀ e:Node×Node,(∑ j,∑ h:Fin 3,if edgeAt t j h=e then tw t j h else 0)=if e=(10,11) then -rate t else 0))
def check (t:Ticket):=good t && shape t
abbrev Model:={t:Ticket // check t=true}
@[no_expose] def checkFace (w d : Fin 3 → ℚ) (cap : ℚ) : Bool :=
  SingleChord.checkedPhase w d cap

@[csimp] theorem checked_eq_phase :
    DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleEight.checked =
      checkFace := by
  funext w d cap
  exact (SingleChord.checkedPhase_eq w d cap).symm

def fees (t:Ticket):=(List.finRange 22).all (fun j=>DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleEight.checked (tw t j) (tf t j) (tc t j)) && shape t
abbrev FeeModel:={t:Ticket // fees t=true}
def forget (k:Model):FeeModel :=
  ⟨k.val,Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp k.property).1).2,
    (Bool.and_eq_true_iff.mp k.property).2⟩⟩
instance : Coe Model FeeModel:=⟨forget⟩
abbrev vertex (k:FeeModel):=tv k.val
abbrev w (k:FeeModel):=tw k.val
abbrev d (k:FeeModel):=tf k.val
abbrev deep (k:FeeModel):=td k.val
abbrev key (k:FeeModel):=tk k.val
abbrev ceiling (k:FeeModel):=tc k.val
abbrev edge (k:FeeModel):=edgeAt k.val
abbrev template (k:FeeModel):=named k.val
abbrev vertsAt (k:FeeModel):=vertices k.val
abbrev slot (k:FeeModel):=findSlot k.val
theorem ok (k:FeeModel) :
    Function.Bijective (slot k) ∧
    (∀ j,vertsAt k j=template k (slot k j)) ∧
    (∀ b:Bool,((Finset.univ : Finset Face).filter (fun j=>(if b then 11 else 10:Node)∈vertsAt k j)).card=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.degree (key k) (if b then 11 else 10)) ∧
    (∀ e:Node×Node,(∑ j,∑ h:Fin 3,if edge k j h=e then w k j h else 0)=if e=(10,11) then -rate k.val else 0) := of_decide_eq_true (Bool.and_eq_true_iff.mp k.property).2
theorem billed (k:Model) : (k.val.size=159 ∧ 0≤rate k.val ∧ 0≤bound k.val ∧
    (∑ j,tc k.val j)+2*(td k.val false+td k.val true)*(if 0≤td k.val false+td k.val true then Exact.Interval.ScalarTrigInterval.piBounds.hi else Exact.Interval.ScalarTrigInterval.piBounds.lo)+rate k.val*(bound k.val)^2<1161/50) := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp k.property).1).1
theorem paid (k:FeeModel) (j:Face):DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleEight.checked (w k j) (d k j) (ceiling k j)=true:=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp k.property).1 j (List.mem_finRange _)
theorem atlas : (∀ k:FeeModel,Function.Bijective (slot k) ∧ ∀ j,vertsAt k j=template k (slot k j)) ∧
    (∀ i:Fin 12,(widen i).val<12 ∧ ((widen i).val:Fin 12)=i) ∧
    (∀ i:Fin 10,12≤((12+i.val:Nat):Node).val ∧ ((((12+i.val:Nat):Node).val-12:Nat):Fin 10)=i) ∧
    (∀ (k:FeeModel) (b:Bool),((Finset.univ : Finset Face).filter (fun j=>(if b then 11 else 10:Node)∈vertsAt k j)).card=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.degree (key k) (if b then 11 else 10)):=by
  exact ⟨fun k=>⟨(ok k).1,(ok k).2.1⟩,by decide,by decide,fun k=>(ok k).2.2.1⟩

noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {Q:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cover:covers n d r}
def site (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (i:Node):Fin n:=
  if i.val<12 then DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C (i.val:Fin 12) else Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose (i.val-12:Nat)
def ordered (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (j:Face):Finset (Fin n):=
  if j.val<12 then verts (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.central C (coreId j)) else verts (side C (rimId j))
def imageFace (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (k:FeeModel) (j:Face):=(vertsAt k j).image (site C)

theorem decode (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (k:FeeModel) (agree:key k=C.key) (j:Face) :
    imageFace C k j=ordered C (slot k j) := by
  have wid (i:Fin 12) : site C (widen i)=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C i := by rw [site,ite_eq_left (atlas.2.1 i).1,(atlas.2.1 i).2]
  have tip (i:Fin 10) : site C ((12+i.val:Nat):Node)=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose i := by
    rw [site,ite_eq_right (not_lt.mpr (atlas.2.2.1 i).1),(atlas.2.2.1 i).2]
  unfold imageFace;rw [(atlas.1 k).2 j];unfold ordered template named
  split
  · simp [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.central,verts,lift3,wid,agree]
  · simp only [verts,side,Finset.image_insert,Finset.image_singleton,wid,tip]

theorem real (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (k:FeeModel) (agree:key k=C.key) (j:Face) : imageFace C k j∈D.labels.1 := by
  rw [decode C k agree,ordered];split
  · exact (Finset.mem_filter.mp (central_real C _)).1
  · exact side_real C _

theorem corners (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (k:FeeModel) (agree:key k=C.key) (j:Face) :
    Function.Injective (site C∘vertex k j) := by
  have num:=(D.incidences.faces _ (real C k agree j)).1
  change ((Finset.univ.image (vertex k j)).image (site C)).card=3 at num
  rw [Finset.image_image] at num
  have f:=Finset.card_image_iff.mp (show (Finset.univ.image (site C∘vertex k j)).card=Finset.univ.card by simpa using num)
  intro i h eq;exact f (Finset.mem_univ i) (Finset.mem_univ h) eq

theorem «universe» (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (k:FeeModel) (agree:key k=C.key) (A:Autonomous d m r D.labels Q)
    (M:CappedMinimum 29 n r d) (hn:n=29) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ)) :
    Function.Injective (imageFace C k) ∧ Finset.univ.image (imageFace C k)=innerRows D:=by
  obtain ⟨ac,bs,ab,within⟩:=distinct C A
  have inj : Function.Injective (ordered C):=by
    intro i j same
    dsimp only [ordered] at same;split_ifs at same with ai aj aj
    · have z:=congrArg Fin.val (ac same);change i.val%12=j.val%12 at z
      rw [Nat.mod_eq_of_lt ai,Nat.mod_eq_of_lt aj] at z;exact Fin.ext z
    · exact (ab _ _ same).elim
    · exact (ab _ _ same.symm).elim
    · have z:=congrArg Fin.val (bs same);change (i.val-12)%10=(j.val-12)%10 at z
      have ii:=i.isLt;have jj:=j.isLt;rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at z;apply Fin.ext;omega
  have injection : Function.Injective (imageFace C k):=by intro i j eq;rw [decode C k agree,decode C k agree] at eq;exact (atlas.1 k).1.1 (inj eq)
  refine ⟨injection,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro f mem;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp mem;rw [decode C k agree,ordered];split
    · have core:=Finset.mem_filter.mp (central_real C (coreId (slot k j)))
      have dis : Disjoint (verts (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.central C (coreId (slot k j)))) (positiveOwners d) :=
        Finset.disjoint_left.mpr (fun _ h=>Finset.disjoint_left.mp A.nonowners (core.2 h))
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨core.1,by rw [Finset.disjoint_iff_inter_eq_empty.mp dis];rfl⟩)
    · exact Finset.mem_union_right _ (within _)
  · have short : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.BridgeEars.short D hb:=fun _ _ e=>DiskCovering.N29.Lower.B17.Classification.SeventeenThreeChord.short D hb M coarse cap hn.le e
    rw [inside_count A C.patch hb hn short,Finset.card_image_of_injective _ injection];decide

theorem owner_site (C:Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (A:Autonomous d m r D.labels Q) (v:Node) :
    site C v∈positiveOwners d ↔ 12≤v.val:=by
  unfold site;split
  · have mem : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C (v.val:Fin 12)∈Q := by
      have hit : C.labels.core (Central.Classification.SeventeenCentral.Catalog.permute C.pose (v.val:Fin 12)) ∈
          Finset.univ.image C.labels.core := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      rw [C.labels.core_set] at hit
      exact hit
    simp [Finset.disjoint_left.mp A.nonowners mem,show ¬12≤v.val by omega]
  · rw [Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner,owner_at_pose]
    have yes (i:Slot) : ownerAt D hb i∈positiveOwners d:=(rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
    simp [yes,show 12≤v.val by omega]

theorem deep_site (C:Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (A:Autonomous d m r D.labels Q) (v:Node) (u:Fin 12) :
    site C v=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C u ↔ v=widen u := by
  have m : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C u∈Q := by
    have hit : C.labels.core (Central.Classification.SeventeenCentral.Catalog.permute C.pose u) ∈
        Finset.univ.image C.labels.core := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [C.labels.core_set] at hit
    exact hit
  have dep:=Finset.disjoint_left.mp A.nonowners m
  by_cases h:v.val<12
  · rw [site,ite_eq_left h,(DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C).injective.eq_iff]
    constructor
    · intro id;have num:=congrArg Fin.val id;change v.val%12=u.val at num
      rw [Nat.mod_eq_of_lt h] at num;apply Fin.ext;simpa [widen,Nat.mod_eq_of_lt (by have:=u.isLt;omega : u.val<22)] using num
    · rintro rfl;exact (atlas.2.1 u).2
  · have owned:=(owner_site C A v).mpr (by omega);constructor
    · intro eq;exact (dep (eq ▸ owned)).elim
    · rintro rfl;exact (h (atlas.2.1 u).1).elim
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.Physical
