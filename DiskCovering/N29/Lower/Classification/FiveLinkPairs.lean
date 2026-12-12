module

public import DiskCovering.N29.Lower.Classification.OriginalFiveLink
public import DiskCovering.N29.Lower.B18.FanRoles
meta import DiskCovering.N29.Lower.Classification.OriginalFiveLink
meta import DiskCovering.N29.Lower.B18.FanRoles

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.FiveLink
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {z : Fin n} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

def edge (J : Ordered D.labels.1 z) (i : Fin 5) : Finset (Fin n) := {J.label i,J.label (i+1)}
def starFace (J : Ordered D.labels.1 z) (i : Fin 5) := insert z (edge J i)

private theorem pair_self : ∀ i : Fin 5,i≠i+1 := by decide
private theorem edge_code : Function.Injective (fun i : Fin 5 => ({i,i+1}:Finset (Fin 5))) := by
  intro i j
  exact (by decide : ∀ i j : Fin 5,({i,i+1}:Finset (Fin 5))={j,j+1} → i=j) i j

theorem edge_inj (J : Ordered D.labels.1 z) : Function.Injective (edge J) := by
  intro i j h
  apply edge_code
  apply Finset.image_injective J.label.injective
  simpa [edge] using h

theorem edge_card (J : Ordered D.labels.1 z) (i : Fin 5) : (edge J i).card=2 := by
  simp [edge,J.label.injective.ne (pair_self i)]

def step (a b : Fin 9) : Prop := b=a+1 ∨ a=b+1
def close (a b : Fin 9) : Prop := b=slot a 1 ∨ a=slot b 1 ∨ b=slot a 2 ∨ a=slot b 2

private theorem step_of_ring_edge : ∀ t a b : Fin 9,
    ({t,finRotate 9 t} : Finset (Fin 9))={a,b} → step a b := by
  unfold step
  decide +kernel

private theorem five_slots : ∀ a b c d e : Fin 9,
    let w : Fin 5→Fin 9 := ![a,b,c,d,e]
    Function.Injective w → (∀ i,close (w i) (w (i+1))) →
    ∃ i j : Fin 5,i≠j ∧ ¬step (w i) (w (i+1)) ∧ ¬step (w j) (w (j+1)) := by
  unfold Function.Injective close step
  native_decide

private theorem five_on_nine : ∀ w : Fin 5→Fin 9, Function.Injective w →
    (∀ i,close (w i) (w (i+1))) →
    ∃ i j : Fin 5,i≠j ∧ ¬step (w i) (w (i+1)) ∧ ¬step (w j) (w (j+1)) := by
  intro w
  have same : w=![w 0,w 1,w 2,w 3,w 4] := by funext i;fin_cases i <;> rfl
  have h := five_slots (w 0) (w 1) (w 2) (w 3) (w 4)
  dsimp only at h
  rwa [←same] at h

private theorem seen {v : Fin 9→Fin n} {a b : Fin n}
    (h : ({a,b}:Finset (Fin n))∈cyclicEdges v) : (∃ j,a=v j) ∧ (∃ j,b=v j) := by
  obtain ⟨k,_,he⟩ := Finset.mem_image.mp h
  have mem (x) (hx : x∈({a,b}:Finset (Fin n))) : x=v k ∨ x=v (finRotate 9 k) := by
    rw [←he] at hx
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hx
  constructor
  · rcases mem a (by simp) with h|h <;> exact ⟨_,h⟩
  · rcases mem b (by simp) with h|h <;> exact ⟨_,h⟩

theorem two_internal (J : Ordered D.labels.1 z) {v o : Fin 9→Fin n} {α : Lifts 9}
    (M : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (hb : (positiveOwners d).card≤18)
    (L : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v α) :
    ∃ i j : Fin 5,i≠j ∧ edge J i∉cyclicEdges v ∧ edge J j∉cyclicEdges v := by
  classical
  by_cases all : ∀ i,∃ s : Fin 9,J.label i=v s
  · choose w labels using all
    have wi : Function.Injective w := fun i j same =>
      J.label.injective ((labels i).trans ((congrArg v same).trans (labels j).symm))
    have short (i) : close (w i) (w (i+1)) := by
      apply shell_edge_span D M W hu hb L G
      rw [←labels i,←labels (i+1)]
      exact adjacent_of_face (J.face i) (J.label.injective.ne (pair_self i)) (by simp) (by simp)
    obtain ⟨i,j,ne,ni,nj⟩ := five_on_nine w wi short
    have paid (k) (h : edge J k∈cyclicEdges v) : step (w k) (w (k+1)) := by
      obtain ⟨t,_,eq⟩ := Finset.mem_image.mp h
      have hm : ({t,finRotate 9 t}:Finset (Fin 9)).image v=({w k,w (k+1)}:Finset (Fin 9)).image v := by
        simpa [edge,labels] using eq
      have e := Finset.image_injective L.1 hm
      exact step_of_ring_edge t _ _ e
    exact ⟨i,j,ne,fun h => ni (paid i h),fun h => nj (paid j h)⟩
  · push Not at all
    obtain ⟨i,out⟩ := all
    have back : i-1+1=i := (by decide : ∀ i : Fin 5,i-1+1=i) i
    refine ⟨i,i-1,(by decide : ∀ i : Fin 5,i≠i-1) i,?_,?_⟩
    · intro h
      obtain ⟨s,eq⟩ := (seen h).1
      exact out s eq
    · intro h
      obtain ⟨s,eq⟩ := (seen h).2
      rw [back] at eq
      exact out s eq

def Opposite (J : Ordered D.labels.1 z) (i : Fin 5) (f : Finset (Fin n)) : Prop :=
  f∈onBlock D.labels.1 Q ∧ edge J i⊆f ∧ z∉f

theorem opposite_exists (J : Ordered D.labels.1 z) {v : Fin 9→Fin n}
    (inc : B18.Classification.Eighteen.Marked.RingIncidence D.labels.1 Q v)
    (all : ∀ f∈D.labels.1,z∈f → f⊆Q) (i : Fin 5) (inner : edge J i∉cyclicEdges v) :
    ∃ f,Opposite (Q:=Q) J i f := by
  let e := edge J i
  let f := starFace J i
  have fm : f∈D.labels.1 := J.face i
  have zm : z∈f := Finset.mem_insert_self _ _
  have sub : e⊆f := Finset.subset_insert _ _
  have central : f∈onBlock D.labels.1 Q := Finset.mem_filter.mpr ⟨fm,all _ fm zm⟩
  have edgeMem : e∈onBlock (diskEdges D.labels.1) Q :=
    Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨f,fm,Finset.mem_powersetCard.mpr ⟨sub,edge_card J i⟩⟩,sub.trans (all _ fm zm)⟩
  let C := (onBlock D.labels.1 Q).filter (fun t => e⊆t)
  have ct : C.card=2 := (inc e edgeMem).trans (ite_eq_right inner)
  have first : f∈C := Finset.mem_filter.mpr ⟨central,sub⟩
  have pos : 0<(C.erase f).card := by rw [Finset.card_erase_of_mem first,ct]; decide
  obtain ⟨g,hg⟩ := Finset.card_pos.mp pos
  obtain ⟨ne,other⟩ := Finset.mem_erase.mp hg
  obtain ⟨member,covers⟩ := Finset.mem_filter.mp other
  refine ⟨g,member,covers,?_⟩
  intro zg
  have sb : f⊆g := Finset.insert_subset_iff.mpr ⟨zg,covers⟩
  exact ne (Finset.eq_of_subset_of_card_le sb (by
    rw [(D.incidences.faces g (Finset.mem_filter.mp member).1).1,(D.incidences.faces f fm).1])).symm

theorem different_opposites (J : Ordered D.labels.1 z) {i j : Fin 5} (ne : i≠j)
    {g h : Finset (Fin n)} (first : Opposite (Q:=Q) J i g) (second : Opposite (Q:=Q) J j h) : g≠h := by
  rintro rfl
  have neighbor (k : Fin 5) : edge J k⊆neighbors D.labels.1 z := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|eq
    · exact J.adjacent k
    · rw [Finset.mem_singleton.mp eq]; exact J.adjacent (k+1)
  exact DiskCovering.N29.Lower.Classification.OriginalFour.opposite_distinct D (edge_card J i) (edge_card J j) ((edge_inj J).ne ne)
    first.2.1 second.2.1 (Finset.mem_filter.mp first.1).1 first.2.2 (neighbor i) (neighbor j)

end
end DiskCovering.N29.Lower.Classification.FiveLink
