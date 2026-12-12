module

public import DiskCovering.N29.Lower.B17.K10.BridgeChain
meta import DiskCovering.N29.Lower.B17.K10.BridgeChain

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Bridge.Receiver.BridgeLeaf K10.Classification.SeventeenTen.BridgeChain
open scoped Classical
noncomputable section

abbrev I := Fin 5
abbrev V := Fin 7
def owner (i : I) : V := i.castAdd 2
def cycle (i : Fin 6) : V := if i.val<5 then ⟨i.val,by omega⟩ else 6
def cutSide (i : Fin 6) : Finset V := {cycle i,cycle (i+1)}
def cut := Finset.univ.image cutSide
def rimSides := (Finset.univ.filter (fun i : Fin 6 => i.val<4)).image cutSide
def allowed (c : Finset I) : Prop :=
  0∈c ∧ 4∈c ∧ ∀ i∉c,i-1∈c ∧ i+1∈c
instance (c : Finset I) : Decidable (allowed c) := by unfold allowed;infer_instance
def links (c : Finset I) : Finset (I×I) := Finset.univ.filter fun v =>
  v.1∈c ∧ v.2∈c ∧ (v.2.val=v.1.val+1 ∨ (v.2.val=v.1.val+2 ∧ v.1+1∉c))
def leaf (v : I×I) : Finset V := {5,owner v.1,owner v.2}
def ear (k : I) : Finset V := {owner (k-1),owner k,owner (k+1)}
def caps : Finset (Finset V) := {{5,6,0},{5,6,4}}
def faces (c : Finset I) := (links c).image leaf ∪ (Finset.univ \ c).image ear ∪ caps
def seed (c : Finset I) := (faces c).filter (fun f => ∃ e∈rimSides,e⊆f)
def frontier (c : Finset I) (s : Finset (Finset V)) := s∪(faces c).filter
  (fun g => ∃ f∈s,f≠g ∧ 2≤(f∩g).card ∧ f∩g∉cut)
def grow (c : Finset I) : ℕ → Finset (Finset V)
  | 0 => seed c
  | k+1 => frontier c (grow c k)

theorem bank : ∀ c : Finset I,allowed c → (faces c).card=6 ∧ grow c 6=faces c ∧
    (∀ f∈faces c,f.card=3) ∧ ∀ f∈faces c,∀ g∈faces c,f≠g → (f∩g).card≤2 := by native_decide

theorem lookup : Function.Injective cycle ∧ (∀ i : Fin 6,cutSide i∈cut) ∧
    (∀ e∈rimSides,e∈cut ∧ ∃ i : I,i.val<4 ∧ e={owner i,owner (i+1)}) ∧
    (∀ c : Finset I,allowed c → ∀ j∉c,(j-1,j+1)∈links c) := by native_decide

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {hb : (positiveOwners d).card=17}

def slot (a : Slot) (j : I) : Slot := a + ⟨j.val, j.isLt.trans (by decide : 5 < 17)⟩
def label (o : Slot→Fin n) (z p : Fin n) (a : Slot) (j : V) :=
  if h : j.val<5 then o (slot a ⟨j.val,h⟩) else if j=5 then z else p
private theorem identities (o : Slot→Fin n) (z p : Fin n) (a : Slot) :
    (∀ j,label o z p a (owner j)=o (slot a j)) ∧ label o z p a 5=z ∧ label o z p a 6=p := by
  refine ⟨?_,by simp [label],by simp [label]⟩
  intro j;simp [label,owner,j.isLt]

theorem label_inj (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    {z p : Fin n} (zo : z∉positiveOwners d) (po : p∉positiveOwners d) (zp : z≠p) (a : Slot) :
    Function.Injective (label (ownerAt D hb) z p a) := by
  have own (j : Slot) : ownerAt D hb j∈positiveOwners d :=
    (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have key (i : Slot) : Function.Injective (slot i) := by
    intro u v h
    unfold slot at h
    have eq : (⟨u.val, u.isLt.trans (by decide : 5 < 17)⟩ : Slot) =
        ⟨v.val, v.isLt.trans (by decide : 5 < 17)⟩ := add_left_cancel h
    exact Fin.ext (congrArg (fun s : Slot => s.val) eq)
  intro i j eq
  simp only [label] at eq
  split_ifs at eq with x y h k <;> first
    | exact Fin.ext (congrArg (fun u : I => u.val) (key a ((rim17 D hb).1 eq)))
    | exfalso; exact zo (by rw [←eq]; apply own)
    | exfalso; exact po (by rw [←eq]; apply own)
    | exfalso; exact zo (by rw [eq]; apply own)
    | exfalso; exact po (by rw [eq]; apply own)
    | exact (zp eq).elim
    | exact (zp eq.symm).elim
    | subst_vars; rfl
    | apply Fin.ext; simp only [Fin.ext_iff] at *; omega

def code (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (z : Fin n) (a : Slot) : Finset I :=
  Finset.univ.filter (fun j => slot a j∈ownerSlots D hb z)

private theorem shapeKeys : ∀ a : Slot,
    (∀ j : I,slot a j∈window a 4) ∧ slot a 0=a ∧ slot a 4=finish a 4 ∧
    (∀ j : I,j≠0 → prevOwner (slot a j)=slot a (j-1)) ∧
    (∀ j : I,j≠4 → nextOwner (slot a j)=slot a (j+1)) ∧
    ∀ i j : I,j.val=i.val+2 → next2 (slot a i)=slot a j := by native_decide

theorem valid (D : PhysicalDiagram d mark r) {z : Fin n} {a : Slot} (F : Fits (ownerSlots D hb z) a 4) :
    allowed (code D hb z a) := by
  have K := shapeKeys a
  have inside (j : I) : j∈code D hb z a ↔ slot a j∈ownerSlots D hb z := by simp [code]
  have fst := (inside 0).mpr (K.2.1.symm ▸ F.2.1)
  have last := (inside 4).mpr (K.2.2.1.symm ▸ F.2.2.1)
  refine ⟨fst,last,?_⟩
  intro j jm
  have n0 : j≠0 := fun e => jm (e.symm ▸ fst)
  have n4 : j≠4 := fun e => jm (e.symm ▸ last)
  have win := F.2.2.2.2.2.2.1 _ (Finset.mem_sdiff.mpr ⟨K.1 _,fun h => jm ((inside _).mpr h)⟩)
  exact ⟨(inside _).mpr (K.2.2.2.1 j n0 ▸ win.1),(inside _).mpr (K.2.2.2.2.1 j n4 ▸ win.2)⟩

theorem real (D : PhysicalDiagram d mark r) {z p : Fin n} {a : Slot}
    (F : Fits (ownerSlots D hb z) a 4)
    (actual : sideFaces D.labels.1 (positiveOwners d) z=(sides (ownerSlots D hb z)).image (siteFace D hb z))
    (left : ({z,p,ownerAt D hb a}:Finset (Fin n))∈D.labels.1)
    (right : ({z,p,ownerAt D hb (finish a 4)}:Finset (Fin n))∈D.labels.1) :
    let lab := label (ownerAt D hb) z p a
    ∀ f∈faces (code D hb z a),f.image lab∈D.labels.1 := by
  let o := ownerAt D hb
  let lab := label o z p a
  let s := ownerSlots D hb z
  let c := code D hb z a
  obtain ⟨I0,Z,P⟩ := identities o z p a
  have K := shapeKeys a
  have inside (j : I) : j∈c ↔ slot a j∈s := by simp [c,code,s]
  have shifted : ∀ i j : I,j.val=i.val+1 → j=i+1 ∧ i≠4 := by decide
  have below : ∀ i j : I,j.val=i.val+2 → i≠4 := by decide
  have link {v : I×I} (h : v∈links c) : (leaf v).image lab∈D.labels.1 := by
    obtain ⟨i,j⟩ := v
    obtain ⟨_,ic,jc,walk⟩ := Finset.mem_filter.mp h
    have reach : ({slot a i,slot a j}:Finset Slot)∈sides s := by
      apply Finset.mem_biUnion.mpr
      refine ⟨slot a i,(inside i).mp ic,?_⟩
      rcases walk with simple|⟨step,skip⟩
      · obtain ⟨rfl,ok⟩ := shifted i j simple
        simp [stepsFrom,K.2.2.2.2.1 i ok,(inside _).mp jc]
      · have missing : nextOwner (slot a i)∉s := by rw [K.2.2.2.2.1 i (below i j step)];exact fun m => skip ((inside _).mpr m)
        simp [stepsFrom,missing,K.2.2.2.2.2 i j step,(inside _).mp jc]
    have f := Finset.mem_image_of_mem (siteFace D hb z) reach
    have row := (Finset.mem_filter.mp (actual.symm ▸ f)).1
    simpa only [leaf,lab,Finset.image_insert,Finset.image_singleton,I0,Z,siteFace] using row
  change ∀ f∈faces c,f.image lab∈D.labels.1
  intro f hf
  rcases Finset.mem_union.mp hf with ann|cap
  · rcases Finset.mem_union.mp ann with led|tip
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp led;exact link hv
    · obtain ⟨j,jout,rfl⟩ := Finset.mem_image.mp tip
      have miss := (Finset.mem_sdiff.mp jout).2
      have row := link (lookup.2.2.2 c (valid D F) j miss)
      have r : ({z,o (slot a (j-1)),o (slot a (j+1))}:Finset (Fin n))∈D.labels.1 := by
        simpa only [leaf,lab,Finset.image_insert,Finset.image_singleton,I0,Z] using row
      have j0 : j≠0 := fun eq => miss (eq.symm ▸ (valid D F).1)
      have j4 : j≠4 := fun eq => miss (eq.symm ▸ (valid D F).2.1)
      have ix := (by decide : ∀ a : Slot,∀ j : I,j≠0 → j≠4 → slot a (j-1)≠slot a (j+1) ∧
        nextOwner (slot a (j-1))=slot a j ∧ nextOwner (slot a j)=slot a (j+1)) a j j0 j4
      have rod (k : Slot) : o (nextOwner k)∈neighbors D.labels.1 (o k) := mem_neighbors.mpr
        ((D.incidences.recurs.filled_labels (by omega)).rim_subset (rim_edge D hb k))
      have L := ix.2.1 ▸ rod (slot a (j-1));have H := ix.2.2 ▸ rod (slot a j)
      have diag : o (slot a (j+1))∈neighbors D.labels.1 (o (slot a (j-1))) :=
        adjacent_of_face r ((rim17 D hb).1.ne ix.1) (by simp) (by simp)
      simpa only [ear,lab,Finset.image_insert,Finset.image_singleton,I0] using original_three D L H (neighbor_symm diag)
  · simp only [caps,Finset.mem_insert,Finset.mem_singleton] at cap
    rcases cap with rfl|rfl
    · simpa [slot,lab,label] using left
    · simpa [slot,lab,label,finish] using right

end
end DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch
