module

public import DiskCovering.N29.Lower.B17.FourChord
public import DiskCovering.N29.Lower.B17.K11.EarTopology
meta import DiskCovering.N29.Lower.B17.FourChord
meta import DiskCovering.N29.Lower.B17.K11.EarTopology

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound
open K11.Classification.SeventeenEleven.Ear (edge isolated_tip origins owners start tip triangle)
open K11.Classification.SeventeenEleven (m w)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners rimEdges)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf
open scoped BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=17}

def middle (i : Slot) (side : Bool) := if side then i+1 else i+2
def origin (i : Slot) (side : Bool) := if side then i+1 else i
def shape (i : Slot) (side : Bool) : Finset Slot := {i,middle i side,i+3}
def diag (i : Slot) : Finset Slot := {i,i+3}
def face (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (i : Slot) (s : Bool) :=
  (shape i s).image (ownerAt D hb)

private theorem keys : (∀ i j : Slot,steps i j=3 → j=i+3) ∧
    (∀ i k : Slot,k≠i → k≠i+3 → (steps i k≤3 ∨ steps k i≤3) →
      (steps (i+3) k≤3 ∨ steps k (i+3)≤3) → ∃ b : Bool,k=middle i b) ∧
    (∀ i : Slot,∀ s : Bool,origin i s∈shape i s ∧ nextOwner (tip (origin i s))∈shape i s ∧
      origin i s≠nextOwner (tip (origin i s)) ∧ tip (origin i s)=middle i (!s) ∧
      ∃ x∈diag i,x≠origin i s ∧ x≠nextOwner (tip (origin i s)) ∧ x≠tip (origin i s)) ∧
    (∀ i : Slot,(diag i).card=2 ∧ (∀ k : Slot,diag i≠{k,nextOwner k}) ∧ i≠i+3 ∧
      ∀ s : Bool,diag i⊆shape i s ∧ middle i s∈shape i s) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

open scoped Classical

theorem label {f : Finset (Fin n)} (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (hn : n≤29)
    (whole : f∈owners D) {i : Slot} (ends : (diag i).image (ownerAt D hb)⊆f) : ∃ s : Bool,f=face D hb i s := by
  let o := ownerAt D hb
  obtain ⟨mem,all⟩ := Finset.mem_filter.mp whole
  have sz := (D.incidences.faces _ mem).1
  have size : ((diag i).image o).card=2 :=
    (Finset.card_image_of_injective (diag i) (rim17 D hb).1).trans (keys.2.2.2 i).1
  obtain ⟨w,wf,third⟩ := Finset.not_subset.mp (show ¬f⊆(diag i).image o from fun sub => by
    have h := Finset.card_le_card sub
    rw [sz,size] at h
    omega)
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp ((rim17 D hb).2.1.symm ▸ all wf)
  have excluded : k∉diag i := fun h => third (Finset.mem_image_of_mem _ h)
  have contains (a : Slot) (m : a∈diag i) := ends (Finset.mem_image_of_mem o m)
  have near (a : Slot) (m : a∈diag i) : steps a k≤3 ∨ steps k a≤3 := by
    have ne : a≠k := fun e => excluded (e ▸ m)
    exact DiskCovering.N29.Lower.B17.Classification.SeventeenFourChord.short D hb M cap hn (adjacent_of_face mem ((rim17 D hb).1.ne ne) (contains a m) wf)
  obtain ⟨s,eq⟩ := keys.2.1 i k (fun e => excluded (by rw [e];simp [diag]))
    (fun e => excluded (by rw [e];simp [diag])) (near i (by simp [diag])) (near (i+3) (by simp [diag]))
  have sub : face D hb i s⊆f := by
    intro v h; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    simp only [shape,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with hx|hx|hx
    · rw [hx]
      exact contains i (by simp [diag])
    · rw [hx,←eq]
      exact wf
    · rw [hx]
      exact contains _ (by simp [diag])
  have sizes : ∀ i : Slot,∀ b : Bool,(shape i b).card=3 := by decide
  exact ⟨s,(Finset.eq_of_subset_of_card_le sub (by rw [face,Finset.card_image_of_injective _ (rim17 D hb).1,sizes,sz])).symm⟩

theorem mate (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) {i : Slot} {s : Bool}
    (actual : face D hb i s∈D.labels.1) : origin i s∈origins D hb := by
  let o := ownerAt D hb
  let a := origin i s
  obtain ⟨l,r,ne,_⟩ := keys.2.2.1 i s
  have chord : o (nextOwner (tip a))∈neighbors D.labels.1 (o a) :=
    adjacent_of_face actual ((rim17 D hb).1.ne ne) (Finset.mem_image_of_mem _ l) (Finset.mem_image_of_mem _ r)
  have rim (k : Slot) : o (tip k)∈neighbors D.labels.1 (o k) := mem_neighbors.mpr
    ((D.incidences.recurs.filled_labels (by omega)).rim_subset (rim_edge D hb k))
  have tri := B18.Classification.Eighteen.Chord.original_three D (rim a) (rim (tip a)) (neighbor_symm chord)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [triangle,start,o,a,tip] using tri⟩

theorem unique (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) {i : Slot} {p q : Bool}
    (fp : face D hb i p∈D.labels.1) (fq : face D hb i q∈D.labels.1) : p=q := by
  by_contra ne
  have flip : q=(!p) := by cases p <;> cases q <;> simp_all
  subst q
  let o := ownerAt D hb
  obtain ⟨_,_,_,which,x,xd,l,r,t⟩ := keys.2.2.1 i p
  have onFace : x∈shape i (!p) := ((keys.2.2.2 i).2.2.2 (!p)).1 xd
  have present : tip (origin i p)∈shape i (!p) := which.symm ▸ ((keys.2.2.2 i).2.2.2 (!p)).2
  have edge := adjacent_of_face fq ((rim17 D hb).1.ne t.symm)
    (Finset.mem_image_of_mem _ present) (Finset.mem_image_of_mem _ onFace)
  rcases isolated_tip D (mate D hb fp) (o x) edge with a|b
  · exact l ((rim17 D hb).1 a)
  · exact r ((rim17 D hb).1 b)

theorem opposite (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (hn : n≤29)
    {i : Slot} {b : Bool} (actual : face D hb i b∈D.labels.1) :
    ∃ v,v∉positiveOwners d ∧ insert v ((diag i).image (ownerAt D hb))∈D.labels.1 := by
  let o := ownerAt D hb
  let E := (diag i).image o
  have sub : E⊆face D hb i b := Finset.image_subset_image ((keys.2.2.2 i).2.2.2 b).1
  have size : E.card=2 := (Finset.card_image_of_injective _ (rim17 D hb).1).trans (keys.2.2.2 i).1
  have notR : E∉rimEdges D.labels.2 := by
    intro h
    rw [rimEdges,(rim17 D hb).2.2] at h
    obtain ⟨⟨x,y⟩,m,eq⟩ := Finset.mem_image.mp h
    obtain ⟨k,_,pair⟩ := Finset.mem_image.mp m
    have e : (diag i).image o=({k,nextOwner k}:Finset Slot).image o := by
      rw [Finset.image_insert,Finset.image_singleton]
      exact eq.symm.trans (congrArg (fun t : Fin n×Fin n => ({t.1,t.2}:Finset (Fin n))) pair.symm)
    exact (keys.2.2.2 i).2.1 k (Finset.image_injective (rim17 D hb).1 e)
  have counts := D.incidences.recurs.edge_incidence actual sub size
  change (D.labels.1.filter (fun f => E⊆f)).card=(if E∈rimEdges D.labels.2 then 1 else 2) at counts
  rw [ite_eq_right notR] at counts
  have other : ∃ f∈D.labels.1,E⊆f ∧ f≠face D hb i b := by
    obtain ⟨f,mf,g,mg,ne⟩ := Finset.one_lt_card.mp (by omega : 1<(D.labels.1.filter (fun f => E⊆f)).card)
    by_cases a : f=face D hb i b
    · exact ⟨g,(Finset.mem_filter.mp mg).1,(Finset.mem_filter.mp mg).2,fun h => ne (a.trans h.symm)⟩
    · exact ⟨f,(Finset.mem_filter.mp mf).1,(Finset.mem_filter.mp mf).2,a⟩
  obtain ⟨f,mem,both,diff⟩ := other
  have notAll : ¬f⊆positiveOwners d := by
    intro all
    obtain ⟨s,eq⟩ := label M cap hn (Finset.mem_filter.mpr ⟨mem,all⟩) both
    have same := unique D hb (eq ▸ mem) actual
    exact diff (same ▸ eq)
  obtain ⟨v,hv,out⟩ := Finset.not_subset.mp notAll
  have no : v∉E := by
    intro e;obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp e
    exact out ((rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k))
  have eq : insert v E=f := Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hv,both⟩)
    (by rw [Finset.card_insert_of_notMem no,size,(D.incidences.faces _ mem).1])
  exact ⟨v,out,eq.symm ▸ mem⟩

def Row (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) : Prop :=
  ∃ (i : Slot) (b : Bool),face D hb i b∈owners D ∧ origin i b∈origins D hb ∧
    (∀ u∈neighbors D.labels.1 (ownerAt D hb (tip (origin i b))),
      u=ownerAt D hb (origin i b) ∨ u=ownerAt D hb (nextOwner (tip (origin i b)))) ∧
    ∃ v,v∉positiveOwners d ∧ insert v ((diag i).image (ownerAt D hb))∈D.labels.1

theorem original (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (M : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ)) (hn : n≤29) {f : Finset (Fin n)} (mem : f∈owners D) {i j : Slot}
    (ia : ownerAt D hb i∈f) (jb : ownerAt D hb j∈f) (three : steps i j=3) : Row D hb := by
  rw [(keys.1 i j three)] at jb
  have sub : (diag i).image (ownerAt D hb)⊆f := by simpa [diag,Finset.insert_subset_iff] using And.intro ia jb
  obtain ⟨s,eq⟩ := label M cap hn mem sub
  have original := (Finset.mem_filter.mp (eq ▸ mem)).1
  have other := mate D hb original
  exact ⟨i,s,eq ▸ mem,other,isolated_tip D other,opposite D hb M cap hn original⟩
end
end DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound
