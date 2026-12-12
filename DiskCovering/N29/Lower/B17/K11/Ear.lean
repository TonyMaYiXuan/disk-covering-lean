module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Ear
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners rimEdges)
open Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

/-- Slot 15 of the retained 16-cycle pays the jump. Slot i+1 on the original
17-cycle is precisely its removed ear tip. -/
def slot (i : Slot) (j : Fin 16) : Slot := i+2+⟨j.val,by omega⟩
def tip (i : Slot) := nextOwner i
def start (i : Slot) : Finset Slot := {i,tip i,nextOwner (tip i)}
def edge (i : Slot) (j : Fin 16) : Finset Slot := {slot i j,slot i (finRotate 16 j)}
def triangle (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (i : Slot) :=
  (start i).image (ownerAt D hb)
def owners (D : PhysicalDiagram d mark r) := D.labels.1.filter (·⊆positiveOwners d)
def Single (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (i : Slot) :=
  owners D={triangle D hb i}

theorem slots : ∀ i : Slot, Function.Injective (slot i) ∧ (Finset.univ.image (slot i))=Finset.univ.erase (tip i) ∧
    Function.Injective (edge i) ∧ (∀ j,(edge i j).card=2) ∧
    (∀ j : Fin 16,j≠15 → slot i (finRotate 16 j)=nextOwner (slot i j) ∧ ¬edge i j⊆start i) ∧
    edge i 15 ⊆ start i ∧ (∀ k : Slot,edge i 15≠{k,nextOwner k}) ∧
    slot i 15=i ∧ slot i (finRotate 16 15)=nextOwner (tip i) ∧
    steps i (nextOwner (tip i))=2 ∧ ((start i).card=3) := by native_decide

structure Rows (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (i : Slot) where
  w : Fin 16→Fin n
  non : ∀ j,w j∉positiveOwners d
  actual : ∀ j,insert (w j) ((edge i j).image (ownerAt D hb))∈D.labels.1
  genuine : triangle D hb i∈D.labels.1
  isolated : ∀ u∈neighbors D.labels.1 (ownerAt D hb (tip i)),u=ownerAt D hb i ∨ u=ownerAt D hb (nextOwner (tip i))

theorem rows (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) {i : Slot}
    (case' : Single D hb i) : Nonempty (Rows D hb i) := by
  let o := ownerAt D hb
  have oj := (rim17 D hb).1
  obtain ⟨_,_,_,card,ordinary,contained,noRim,z,zz,dist,_⟩ := slots i
  have gen : triangle D hb i∈D.labels.1 := (Finset.mem_filter.mp (case'.symm ▸ Finset.mem_singleton_self _)).1
  let E := fun j : Fin 16 => (edge i j).image o
  have eSize (j) : (E j).card=2 := (Finset.card_image_of_injective _ oj).trans (card j)
  have both : E 15⊆triangle D hb i := Finset.image_subset_image contained
  have old : E 15∉rimEdges D.labels.2 := by
    intro bad
    rw [rimEdges,(rim17 D hb).2.2] at bad
    obtain ⟨⟨a,b⟩,inside,eq⟩ := Finset.mem_image.mp bad
    obtain ⟨t,_,ab⟩ := Finset.mem_image.mp inside
    have nat : (edge i 15).image o=({t,nextOwner t}:Finset Slot).image o := by
      rw [Finset.image_insert,Finset.image_singleton]
      exact eq.symm.trans (congrArg (fun e : Fin n×Fin n => ({e.1,e.2}:Finset (Fin n))) ab.symm)
    exact noRim t (Finset.image_injective oj nat)
  have source (j : Fin 16) : ∃ f∈D.labels.1,E j⊆f ∧ f≠triangle D hb i := by
    by_cases cut : j=15
    · subst j
      have c := D.incidences.recurs.edge_incidence gen both (eSize 15)
      change (D.labels.1.filter (fun f => E 15⊆f)).card=(if E 15∈rimEdges D.labels.2 then 1 else 2) at c
      rw [ite_eq_right old] at c
      obtain ⟨a,ha,b,hb',ab⟩ := Finset.one_lt_card.mp (by omega : 1<(D.labels.1.filter (fun f => E 15⊆f)).card)
      by_cases ea : a=triangle D hb i
      · exact ⟨b,(Finset.mem_filter.mp hb').1,(Finset.mem_filter.mp hb').2,fun eb => ab (ea.trans eb.symm)⟩
      · exact ⟨a,(Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2,ea⟩
    · obtain ⟨same,miss⟩ := ordinary j cut
      have rim : E j∈rimEdges D.labels.2 := by
        change ({slot i j,slot i (finRotate 16 j)}:Finset Slot).image o∈rimEdges D.labels.2
        rw [same,Finset.image_insert,Finset.image_singleton]
        exact rim_edge D hb (slot i j)
      obtain ⟨f,hf,both⟩ := Finset.mem_biUnion.mp ((D.incidences.recurs.filled_labels (by omega)).rim_subset rim)
      have sub := (Finset.mem_powersetCard.mp both).1
      refine ⟨f,hf,sub,?_⟩
      intro eq
      apply miss
      intro u hu
      have mem : o u∈(start i).image o := by
        change o u∈triangle D hb i
        rw [←eq]
        exact sub (Finset.mem_image_of_mem o hu)
      obtain ⟨v,m,e⟩ := Finset.mem_image.mp mem
      exact oj e ▸ m
  have work (j : Fin 16) : ∃ s,s∉positiveOwners d ∧ insert s (E j)∈D.labels.1 := by
    obtain ⟨f,inF,sub,ne⟩ := source j
    have notSub : ¬f⊆positiveOwners d := fun h => ne (Finset.mem_singleton.mp (case' ▸ Finset.mem_filter.mpr ⟨inF,h⟩))
    obtain ⟨s,si,non⟩ := Finset.not_subset.mp notSub
    have se : s∉E j := by
      rintro m;obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp m
      exact non ((rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have eq : insert s (E j)=f := Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨si,sub⟩)
      (by rw [Finset.card_insert_of_notMem se,eSize,(D.incidences.faces _ inF).1])
    exact ⟨s,non,eq.symm ▸ inF⟩
  choose w non paid using work
  have ij : i≠nextOwner (tip i) := fun h => by rw [←h] at dist; simp [steps] at dist
  have adj : o (nextOwner (tip i))∈neighbors D.labels.1 (o i) :=
    adjacent_of_face gen (oj.ne ij) (Finset.mem_image_of_mem o (by simp [start])) (Finset.mem_image_of_mem o (by simp [start]))
  have tipNext : tip i=i+1 := (show ∀ a : Slot,tip a=a+1 by decide) i
  exact ⟨⟨w,non,paid,gen,tipNext.symm ▸ Residual.Receiver.BridgeLeaf.Cut.ear_tip D hb adj dist⟩⟩

end
end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Ear
