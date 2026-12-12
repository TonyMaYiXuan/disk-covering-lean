module

public import DiskCovering.N29.Lower.Residual.Routing
public import DiskCovering.N29.Lower.Residual.Bridge.Boundary
meta import DiskCovering.N29.Lower.Residual.Routing
meta import DiskCovering.N29.Lower.Residual.Bridge.Boundary

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Receiver.Fingerprint
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Residual.Receiver00
open scoped Classical
noncomputable section

abbrev Site := Fin 29
abbrev Slot := Fin 17
abbrev View := Vector ℕ 17

/-- Record only equality, direct adjacency and the existence of a common
neighbor with an ordered boundary owner. All longer distances receive 3. -/
def distance {n : ℕ} (A : Fin n→Fin n→Bool) (x o : Fin n) : ℕ :=
  if x=o then 0 else if A x o=true then 1 else if ∃ y,A x y=true ∧ A y o=true then 2 else 3

def view {n : ℕ} (A : Fin n→Fin n→Bool) (o : Slot→Fin n) (x : Fin n) : View :=
  Vector.ofFn (fun i => distance A x (o i))

private theorem get_fn {α : Type*} {k : ℕ} (f : Fin k→α) (i : Fin k) :
    (Vector.ofFn f).get i=f i := by
  change (Vector.ofFn f)[i.val]=f i
  simp only [Vector.getElem_ofFn]

def close (p q : View) : Prop := ∀ i,p.get i≤q.get i+1 ∧ q.get i≤p.get i+1

instance (p q : View) : Decidable (close p q) := by unfold close; infer_instance

private theorem one_step {n : ℕ} (A : Fin n→Fin n→Bool) (x y o : Fin n) (xy : A x y=true) :
    distance A x o≤distance A y o+1 := by
  by_cases h : y=o
  · subst o
    by_cases eq : x=y <;> simp [distance,eq,xy]
  · by_cases yo : A y o=true
    · have path : ∃ k,A x k=true ∧ A k o=true := ⟨y,xy,yo⟩
      simp only [distance,h,ite_false,yo,ite_true,path]
      split_ifs <;> omega
    · have lb : 2 ≤ distance A y o := by
        unfold distance
        rw [ite_eq_right h, ite_eq_right yo]
        split <;> decide
      have ub : distance A x o ≤ 3 := by
        unfold distance
        split_ifs <;> omega
      omega

def adjacent {n : ℕ} (E : FaceSet n) (x y : Fin n) : Bool := decide (({x,y}:Finset (Fin n))∈E)

private theorem neighbors_close {n : ℕ} (E : FaceSet n) (o : Slot→Fin n) (x y : Fin n)
    (edge : ({x,y}:Finset (Fin n))∈E) : close (view (adjacent E) o x) (view (adjacent E) o y) := by
  intro i
  rw [show (view (adjacent E) o x).get i=distance (adjacent E) x (o i) from get_fn _ _,
    show (view (adjacent E) o y).get i=distance (adjacent E) y (o i) from get_fn _ _]
  exact ⟨one_step (adjacent E) x y (o i) (decide_eq_true edge),
    one_step (adjacent E) y x (o i) (decide_eq_true (by rwa [Finset.pair_comm y x]))⟩

def sourceFaces (m : Mark) : FaceSet 29 := Finset.univ.image (slots m)

/-- The finite table is rebuilt from the same marked source triangles.
Adjacency is cached once before taking the two-step boundary views. -/
def sourceViews (m : Mark) : Vector View 29 :=
  let E := diskEdges (sourceFaces m)
  let G := Vector.ofFn (fun x : Site => Vector.ofFn (fun y : Site => adjacent E x y))
  Vector.ofFn (fun x => view (fun a b => (G.get a).get b) ownerSlot x)

private def cert (m : Mark) : Bool :=
  let C := sourceViews m
  let K := Vector.ofFn (fun a : Site => Vector.ofFn (fun b : Site => decide (close (C.get a) (C.get b))))
  let F := sourceFaces m
  decide (F.card=39 ∧ (∀ a b,C.get a=C.get b → a=b) ∧
    (∀ i,((C.get (ownerSlot i)).get i)=0) ∧
    ∀ a b c : Site,a<b → b<c →
      (K.get a).get b=true → (K.get b).get c=true → (K.get c).get a=true → ({a,b,c}:Finset Site)∈F)

private theorem complete_tables : ∀ m,cert m=true := by native_decide

private theorem facts (m : Mark) : (sourceFaces m).card=39 ∧ Function.Injective (sourceViews m).get ∧
    (∀ i,((sourceViews m).get (ownerSlot i)).get i=0) ∧
    ∀ a b c : Site,a<b → b<c →
      close ((sourceViews m).get a) ((sourceViews m).get b) →
      close ((sourceViews m).get b) ((sourceViews m).get c) →
      close ((sourceViews m).get c) ((sourceViews m).get a) → ({a,b,c}:Finset Site)∈sourceFaces m := by
  have h := complete_tables m
  simp only [cert,get_fn,decide_eq_true_eq] at h
  exact ⟨h.1,fun _ _ => h.2.1 _ _,h.2.2⟩

private theorem close_symm {x y : View} (h : close x y) : close y x := fun i => (h i).symm

private theorem triple (m : Mark) {a b c : Site} (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (i : close ((sourceViews m).get a) ((sourceViews m).get b))
    (j : close ((sourceViews m).get b) ((sourceViews m).get c))
    (k : close ((sourceViews m).get c) ((sourceViews m).get a)) :
    ({a,b,c}:Finset Site)∈sourceFaces m := by
  have T := (facts m).2.2.2
  have orders : (a<b ∧ b<c) ∨ (a<c ∧ c<b) ∨ (b<a ∧ a<c) ∨
      (b<c ∧ c<a) ∨ (c<a ∧ a<b) ∨ (c<b ∧ b<a) := by
    have hab : a.val ≠ b.val := fun e => ab (Fin.ext e)
    have hac : a.val ≠ c.val := fun e => ac (Fin.ext e)
    have hbc : b.val ≠ c.val := fun e => bc (Fin.ext e)
    simp only [Fin.lt_def]
    omega
  rcases orders with h|h|h|h|h|h
  · exact T _ _ _ h.1 h.2 i j k
  · rw [show ({a,b,c} : Finset Site) = {a,c,b} by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]
    exact T _ _ _ h.1 h.2 (close_symm k) (close_symm j) (close_symm i)
  · rw [show ({a,b,c} : Finset Site) = {b,a,c} by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]
    exact T _ _ _ h.1 h.2 (close_symm i) (close_symm k) (close_symm j)
  · rw [show ({a,b,c} : Finset Site) = {b,c,a} by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]
    exact T _ _ _ h.1 h.2 j k i
  · rw [show ({a,b,c} : Finset Site) = {c,a,b} by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]
    exact T _ _ _ h.1 h.2 k i j
  · rw [show ({a,b,c} : Finset Site) = {c,b,a} by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]
    exact T _ _ _ h.1 h.2 (close_symm j) (close_symm i) (close_symm k)

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}

def owners (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (start i : Slot) :=
  Bridge.Receiver.BridgeLeaf.ownerAt D hb (start+i)

def observed (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (start : Slot) : Finset View :=
  Finset.univ.image (view (adjacent (diskEdges D.labels.1)) (owners D hb start))

def Hit (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) : Prop :=
  ∃ m : Mark,∃ start : Slot,observed D hb start=Finset.univ.image (sourceViews m).get

/-- The input compares only an unordered set of distance profiles on the
original 29 vertices. All physical labels, the directed rim identity,
and the 39 face incidences are recovered from this observation. -/
theorem match_of_views (D : PhysicalDiagram d mark r) (hn : n=29) (hb : (positiveOwners d).card=17)
    (m : Mark) (start : Slot) (same : observed D hb start=Finset.univ.image (sourceViews m).get) :
    ∃ l : Site ≃ Fin n,MarkMatch m D.labels l.toEmbedding := by
  let E := diskEdges D.labels.1
  let O := owners D hb start
  let V := view (adjacent E) O
  have findLabel (a : Site) : ∃ x : Fin n,V x=(sourceViews m).get a := by
    have mem : (sourceViews m).get a∈observed D hb start := same.symm ▸ Finset.mem_image_of_mem (sourceViews m).get (Finset.mem_univ a)
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp mem
    exact ⟨x,hx⟩
  choose L lab using findLabel
  have li : Function.Injective L := fun a b h => (facts m).2.1 ((lab a).symm.trans ((congrArg V h).trans (lab b)))
  have onto : Function.Surjective L := by
    have cover : Finset.univ.image L=Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_image_of_injective _ li]; simp [hn])
    intro x
    have h : x∈Finset.univ.image L := cover ▸ Finset.mem_univ x
    obtain ⟨a,_,eq⟩ := Finset.mem_image.mp h
    exact ⟨a,eq⟩
  let l := Equiv.ofBijective L ⟨li,onto⟩
  have walk (i : Slot) : l (ownerSlot i)=O i := by
    have z := (congrArg (fun p : View => p.get i) (lab (ownerSlot i))).trans ((facts m).2.2.1 i)
    have zz : distance (adjacent E) (l (ownerSlot i)) (O i)=0 := by
      have hL : l (ownerSlot i) = L (ownerSlot i) := rfl
      rw [hL]
      simpa only [V,view,get_fn] using z
    by_contra ne
    simp only [distance,ne,ite_false] at zz
    split_ifs at zz
  have mapped : D.labels.1=(sourceFaces m).image (fun t => t.image l) := by
    apply Finset.eq_of_subset_of_card_le
    · intro f h
      obtain ⟨x,y,z,xy,xz,yz,eq⟩ := Finset.card_eq_three.mp (D.incidences.faces _ h).1
      let a := l.symm x
      let b := l.symm y
      let c := l.symm z
      have la : l a=x := l.apply_symm_apply x
      have lb : l b=y := l.apply_symm_apply y
      have lc : l c=z := l.apply_symm_apply z
      have step (p q : Site) (ne : l p≠l q) (hp : l p∈f) (hq : l q∈f) :
          close ((sourceViews m).get p) ((sourceViews m).get q) := by
        have ed : ({l p,l q}:Finset (Fin n))∈E := Finset.mem_biUnion.mpr ⟨f,h,
          Finset.mem_powersetCard.mpr ⟨by simp [Finset.insert_subset_iff,hp,hq],by simp [ne]⟩⟩
        rw [←lab p,←lab q]
        exact neighbors_close E O _ _ ed
      have aa : a≠b := fun e => xy (by simpa only [la,lb] using congrArg l e)
      have bb : b≠c := fun e => yz (by simpa only [lb,lc] using congrArg l e)
      have cc : a≠c := fun e => xz (by simpa only [la,lc] using congrArg l e)
      have I := step a b (by simpa only [la,lb] using xy) (by simp [eq,la]) (by simp [eq,lb])
      have J := step b c (by simpa only [lb,lc] using yz) (by simp [eq,lb]) (by simp [eq,lc])
      have K := step c a (by simpa only [lc,la] using xz.symm) (by simp [eq,lc]) (by simp [eq,la])
      exact Finset.mem_image.mpr ⟨_,triple m aa cc bb I J K,by simp [eq,la,lb,lc]⟩
    · have count := D.incidences.recurs.face_count
      have rhs : 2*n = 58 := by rw [hn]
      rw [rhs,hb] at count
      have fc := (facts m).1
      have size : ((sourceFaces m).image (fun t => t.image l)).card≤(sourceFaces m).card := Finset.card_image_le
      omega
  refine ⟨l,fun i => ?_,fun f => ?_⟩
  · change (l (ownerSlot i),l (ownerSlot (next i)))∈D.labels.2
    rw [walk,walk,(Bridge.Receiver.BridgeLeaf.rim17 D hb).2.2]
    exact Finset.mem_image.mpr ⟨start+i,Finset.mem_univ _,by
      dsimp [O,owners,Bridge.Receiver.BridgeLeaf.nextOwner,next]
      congr 2; abel⟩
  · rw [mapped_slots,mapped]
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ f))

private theorem pair_iff {k : ℕ} (F : FaceSet k) (a b : Fin k) :
    ({a,b}:Finset (Fin k))∈diskEdges F ↔ a≠b ∧ ∃ f∈F,a∈f ∧ b∈f := by
  by_cases eq : a=b
  · subst b; simp [diskEdges,Finset.mem_powersetCard]
  · simp only [diskEdges,Finset.mem_biUnion,Finset.mem_powersetCard,Finset.insert_subset_iff,
      Finset.singleton_subset_iff,Finset.card_pair eq,and_true]
    exact ⟨fun h => ⟨eq, h⟩, And.right⟩

private theorem align (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (l : Site ≃ Fin n)
    (h : ∀ i,(l (ownerSlot i),l (ownerSlot (next i)))∈D.labels.2) :
    ∃ s,∀ i,l (ownerSlot i)=owners D hb s i := by
  have get (i : Slot) : ∃ t,Bridge.Receiver.BridgeLeaf.ownerAt D hb t=l (ownerSlot i) ∧
      Bridge.Receiver.BridgeLeaf.ownerAt D hb (Bridge.Receiver.BridgeLeaf.nextOwner t)=l (ownerSlot (next i)) := by
    have H := h i
    rw [(Bridge.Receiver.BridgeLeaf.rim17 D hb).2.2] at H
    obtain ⟨t,_,eq⟩ := Finset.mem_image.mp H
    exact ⟨t,congrArg Prod.fst eq,congrArg Prod.snd eq⟩
  choose t lab step using get
  have go (i) : t (next i)=Bridge.Receiver.BridgeLeaf.nextOwner (t i) :=
    (Bridge.Receiver.BridgeLeaf.rim17 D hb).1 ((lab (next i)).trans (step i).symm)
  have walk (i : Slot) : t i=t 0+i := by
    induction i using Fin.induction with
    | zero => simp
    | succ j ih =>
      have e := (by decide : ∀ j : Fin 16,next j.castSucc=j.succ) j
      rw [←e,go,ih]
      unfold Bridge.Receiver.BridgeLeaf.nextOwner next
      abel
  exact ⟨t 0,fun i => by simpa only [walk i,owners] using (lab i).symm⟩

/-- Conversely every actual directed physical match is recognized, for
some rotation of the fixed original rim. The two-step observation thus
gives a complete test of the 45 marked source configurations. -/
theorem views_of_match (D : PhysicalDiagram d mark r) (hn : n=29) (hb : (positiveOwners d).card=17)
    (m : Mark) (l : Site ≃ Fin n) (H : MarkMatch m D.labels l.toEmbedding) :
    ∃ start,observed D hb start=Finset.univ.image (sourceViews m).get := by
  obtain ⟨start,ownersEq⟩ := align D hb l H.rim
  let F := sourceFaces m
  have faces : F.image (fun f => f.image l)=D.labels.1 := by
    apply Finset.eq_of_subset_of_card_le
    · intro f hf
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hs
      have hj := H.triangles j
      rw [mapped_slots] at hj
      have coe : (l.toEmbedding : Site → Fin n) = l := rfl
      rwa [coe] at hj
    · rw [Finset.card_image_of_injective _ (Finset.image_injective l.injective)]
      have card := D.incidences.recurs.face_count
      have rhs : 2*n = 58 := by rw [hn]
      rw [rhs,hb] at card
      have : F.card=39 := (facts m).1
      omega
  let A := adjacent (diskEdges D.labels.1)
  let B := adjacent (diskEdges F)
  have edgeEq (u v : Site) : A (l u) (l v)=B u v := by
    have h : ({l u,l v}:Finset (Fin n))∈diskEdges D.labels.1 ↔ ({u,v}:Finset Site)∈diskEdges F := by
      rw [pair_iff,pair_iff,←faces]
      have im (f : Finset Site) (j : Site) : l j∈f.image l ↔ j∈f := by
        constructor
        · intro h
          obtain ⟨k,mem,e⟩ := Finset.mem_image.mp h
          exact l.injective e ▸ mem
        · exact Finset.mem_image_of_mem _
      simp only [ne_eq,l.injective.eq_iff,Finset.exists_mem_image,im]
    simp only [A,B,adjacent,h]
  have id (x : Site) (i : Slot) : distance A (l x) (l (ownerSlot i))=distance B x (ownerSlot i) := by
    let y := ownerSlot i
    have two : (∃ z,A (l x) z=true ∧ A z (l y)=true) ↔ (∃ a,B x a=true ∧ B a y=true) := by
      constructor
      · rintro ⟨z,p,q⟩
        obtain ⟨a,rfl⟩ := l.surjective z
        exact ⟨a,edgeEq _ _ ▸ p,edgeEq _ _ ▸ q⟩
      · rintro ⟨a,p,q⟩
        exact ⟨l a,(edgeEq _ _).symm ▸ p,(edgeEq _ _).symm ▸ q⟩
    change distance A (l x) (l y)=distance B x y
    simp only [distance,l.injective.eq_iff,edgeEq,two]
  have matchView (x : Site) : view A (owners D hb start) (l x)=(sourceViews m).get x := by
    apply Vector.ext
    intro j hj
    simp only [sourceViews,get_fn,view,Vector.getElem_ofFn]
    change distance A (l x) (owners D hb start ⟨j,hj⟩)=distance B x (ownerSlot ⟨j,hj⟩)
    rw [←ownersEq]
    exact id _ _
  refine ⟨start,?_⟩
  ext v
  constructor
  · intro h
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨a,rfl⟩ := l.surjective x
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,(matchView a).symm⟩
  · intro h
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨l a,Finset.mem_univ _,matchView a⟩

theorem candidate_of_hit (D : PhysicalDiagram d mark r) (hn : n=29) (hb : (positiveOwners d).card=17)
    (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) (h : Hit D hb) :
    Nonempty (CandidatePlacement d r) := by
  obtain ⟨m,start,row⟩ := h
  obtain ⟨l,H⟩ := match_of_views D hn hb m start row
  exact candidate_of_classified_mark D.incidences.recurs hc hu H

end
end DiskCovering.N29.Lower.Residual.Receiver.Fingerprint
