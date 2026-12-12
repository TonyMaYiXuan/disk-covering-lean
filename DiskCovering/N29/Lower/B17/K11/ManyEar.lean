module

public import DiskCovering.N29.Lower.B17.K11.EarCount
meta import DiskCovering.N29.Lower.B17.K11.EarCount

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Ear.Many
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners rimEdges)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}

def kept (S : Finset Slot) : Finset Slot := Finset.univ \ S.image tip
def next (S : Finset Slot) (i : Slot) := if i∈S then nextOwner (tip i) else tip i
def ends (S : Finset Slot) (i : Slot) : Finset Slot := {i,next S i}
def Ordinary (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) :=
  owners D=(origins D hb).image (triangle D hb)

def arc (i : Slot) (cut : Bool) : Finset Slot := {i,if cut then nextOwner (tip i) else tip i}
theorem keys : Function.Injective tip ∧ Function.Injective start ∧
    (∀ i j : Slot,∀ p q : Bool,arc i p=arc j q → i=j ∧ p=q) ∧
    (∀ i : Slot,∀ p : Bool,(arc i p).card=2) ∧
    (∀ i j : Slot,arc i true ⊆ start j ↔ i=j) ∧
    (∀ i j : Slot,arc i false ⊆ start j ↔ (i=j ∨ i=tip j)) := by native_decide

theorem starts_injective : Function.Injective start := keys.2.1
theorem ends_injective (S : Finset Slot) : Function.Injective (ends S) := by
  have e (i) : ends S i=arc i (decide (i∈S)) := by by_cases h : i∈S <;> simp [ends,next,arc,h]
  intro i j h
  rw [e i,e j] at h
  exact (keys.2.2.1 _ _ _ _ h).1

theorem size (S : Finset Slot) : (kept S).card+S.card=17 := by
  have c := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (S.image tip))
  rw [Finset.card_image_of_injective _ keys.1,Finset.card_univ,Fintype.card_fin] at c
  exact c

theorem starts_kept (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) :
    origins D hb⊆kept (origins D hb) := by
  intro i m
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
  intro dropped
  obtain ⟨j,js,rfl⟩ := Finset.mem_image.mp dropped
  let k := nextOwner (nextOwner (tip j))
  have f := (Finset.mem_filter.mp m).2
  let o := ownerAt D hb
  have oi := (rim17 D hb).1
  have distinct := (by decide : ∀ j : Slot,nextOwner (nextOwner (tip j))≠tip j ∧
    nextOwner (nextOwner (tip j))≠j ∧ nextOwner (nextOwner (tip j))≠nextOwner (tip j)) j
  have adj : o k∈neighbors D.labels.1 (o (tip j)) :=
    adjacent_of_face f (oi.ne distinct.1.symm) (Finset.mem_image_of_mem _ (by simp [start]))
      (Finset.mem_image_of_mem _ (by simp [start,tip,k]))
  rcases isolated_tip D js _ adj with u|v
  · exact distinct.2.1 (oi u)
  · exact distinct.2.2 (oi v)

structure Packet (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) where
  w : Slot→Fin n
  non : ∀ i∈kept (origins D hb),w i∉positiveOwners d
  actual : ∀ i∈kept (origins D hb),insert (w i) ((ends (origins D hb) i).image (ownerAt D hb))∈D.labels.1

theorem packet (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (all : Ordinary D hb) :
    Nonempty (Packet D hb) := by
  let o := ownerAt D hb
  let S := origins D hb
  have oi := (rim17 D hb).1
  let U := fun i => (ends S i).image o
  have shape (i) : ends S i=arc i (decide (i∈S)) := by by_cases c : i∈S <;> simp [ends,next,arc,c]
  have two (i) : (U i).card=2 :=
    (Finset.card_image_of_injective _ oi).trans ((shape i).symm ▸ keys.2.2.2.1 i _)
  have row (i : Slot) (hit : i∈kept S) : ∃ z,z∉positiveOwners d ∧ insert z (U i)∈D.labels.1 := by
    have source : ∃ f∈D.labels.1,U i⊆f ∧ f∉owners D := by
      by_cases jump : i∈S
      · have e : ends S i=arc i true := by simp [ends,next,arc,jump]
        have mem := (Finset.mem_filter.mp jump).2
        have sub : U i⊆triangle D hb i := Finset.image_subset_image (show ends S i⊆start i from e.symm ▸ (keys.2.2.2.2.1 i i).mpr rfl)
        have old : U i∉rimEdges D.labels.2 := by
          intro bad
          rw [rimEdges,(rim17 D hb).2.2] at bad
          obtain ⟨⟨a,b⟩,inside,eq⟩ := Finset.mem_image.mp bad
          obtain ⟨k,_,ab⟩ := Finset.mem_image.mp inside
          have nat : (arc i true).image o=(arc k false).image o := by
            rw [←e];simp only [arc,Bool.false_eq_true,ite_false,Finset.image_insert,Finset.image_singleton]
            exact eq.symm.trans (congrArg (fun z : Fin n×Fin n => ({z.1,z.2}:Finset (Fin n))) ab.symm)
          have wrong : true=false := (keys.2.2.1 _ _ _ _ (Finset.image_injective oi nat)).2
          cases wrong
        have c := D.incidences.recurs.edge_incidence mem (show U i⊆triangle D hb i from sub) (two i)
        change (D.labels.1.filter (fun f => U i⊆f)).card=(if U i∈rimEdges D.labels.2 then 1 else 2) at c
        rw [ite_eq_right old] at c
        obtain ⟨a,ha,b,hb',ab⟩ := Finset.one_lt_card.mp (by omega : 1<(D.labels.1.filter (fun f => U i⊆f)).card)
        have unique {f : Finset (Fin n)} (ho : f∈owners D) (sf : U i⊆f) : f=triangle D hb i := by
          obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp (all ▸ ho)
          have key : arc i true⊆start k := by
            rw [←e];intro v m
            obtain ⟨w,wk,eq⟩ := Finset.mem_image.mp (sf (Finset.mem_image_of_mem o m))
            exact oi eq ▸ wk
          rw [(keys.2.2.2.2.1 i k).mp key]
        by_cases aO : a∈owners D
        · refine ⟨b,(Finset.mem_filter.mp hb').1,(Finset.mem_filter.mp hb').2,fun bO => ?_⟩
          exact ab ((unique aO (Finset.mem_filter.mp ha).2).trans (unique bO (Finset.mem_filter.mp hb').2).symm)
        · exact ⟨a,(Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2,aO⟩
      · have e : ends S i=arc i false := by simp [ends,next,arc,jump]
        have rim : U i∈rimEdges D.labels.2 := by simpa [U,e,arc,tip,o] using rim_edge D hb i
        obtain ⟨f,hf,sf⟩ := Finset.mem_biUnion.mp ((D.incidences.recurs.filled_labels (by omega)).rim_subset rim)
        have sub := (Finset.mem_powersetCard.mp sf).1
        refine ⟨f,hf,sub,?_⟩
        intro ho
        obtain ⟨k,ks,rfl⟩ := Finset.mem_image.mp (all ▸ ho)
        have key : arc i false⊆start k := by
          rw [←e];intro v m
          obtain ⟨w,wk,eq⟩ := Finset.mem_image.mp (sub (Finset.mem_image_of_mem o m))
          exact oi eq ▸ wk
        rcases (keys.2.2.2.2.2 i k).mp key with h|h
        · exact jump (h.symm ▸ ks)
        · exact (Finset.mem_sdiff.mp hit).2 (h.symm ▸ Finset.mem_image_of_mem _ ks)
    obtain ⟨f,actual,sub,notOwner⟩ := source
    obtain ⟨s,si,non⟩ := Finset.not_subset.mp (show ¬f⊆positiveOwners d from
      fun q => notOwner (Finset.mem_filter.mpr ⟨actual,q⟩))
    have se : s∉U i := by
      rintro m;obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp m
      exact non ((rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ t))
    have eq : insert s (U i)=f := Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨si,sub⟩)
      (by rw [Finset.card_insert_of_notMem se,two,(D.incidences.faces _ actual).1])
    exact ⟨s,non,eq.symm ▸ actual⟩
  let w := fun i => if h : i∈kept S then Classical.choose (row i h) else o i
  refine ⟨⟨w,fun i hi => ?_,fun i hi => ?_⟩⟩
  · change i∈kept S at hi
    simp only [w,dite_eq_left hi]
    exact (Classical.choose_spec (row i hi)).1
  · change i∈kept S at hi
    simp only [w,dite_eq_left hi]
    exact (Classical.choose_spec (row i hi)).2

end
end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Ear.Many
