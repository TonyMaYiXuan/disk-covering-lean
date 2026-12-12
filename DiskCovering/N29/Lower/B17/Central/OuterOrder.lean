module

public import DiskCovering.N29.Lower.B17.Central.Complete
public import DiskCovering.N29.Lower.B17.Bridge.FaceMap

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter Bridge.Classification.SeventeenBridgeCorner
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}

/-- Enumeration by original owner slots. At an ear, its OOO is first,
followed at its tip by the jump SOO. All other slots are ordinary SOO. -/
def outer (E : K11.Classification.SeventeenEleven.Ear.Many.Packet D hb) (i : Slot) :=
  if i∈origins D hb then triangle D hb i
  else if i-1∈origins D hb then K11.Classification.SeventeenEleven.Ear.Many.face E (i-1) else K11.Classification.SeventeenEleven.Ear.Many.face E i

theorem outer_image (E : K11.Classification.SeventeenEleven.Ear.Many.Packet D hb) (simple : K11.Classification.SeventeenEleven.Ear.Many.Ordinary D hb) (size : (outerRows D).card=17) :
    Finset.univ.image (outer E)=outerRows D := by
  let s:=origins D hb;let K:=K11.Classification.SeventeenEleven.Ear.Many.kept s
  have shift (i : Slot) : tip i-1=i ∧ tip (i-1)=i := (by decide : ∀ i : Slot,tip i-1=i ∧ tip (i-1)=i) i
  have off (i : Slot) (h : i∈s) : tip i∉s := fun m=>
    (Finset.mem_sdiff.mp (K11.Classification.SeventeenEleven.Ear.Many.starts_kept D hb m)).2 (Finset.mem_image_of_mem tip h)
  have prev (i : Slot) : i∈K ↔ i-1∉s := by
    change i∈Finset.univ\s.image tip ↔ _
    constructor
    · intro m yes;exact (Finset.mem_sdiff.mp m).2 (Finset.mem_image.mpr ⟨i-1,yes,(shift i).2⟩)
    · intro no;refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
      rintro h;obtain ⟨j,js,rfl⟩:=Finset.mem_image.mp h
      exact no ((shift j).1.symm ▸ js)
  have eq : Finset.univ.image (outer E)=K.image (K11.Classification.SeventeenEleven.Ear.Many.face E) ∪ s.image (triangle D hb) := by
    ext f;constructor
    · rintro m;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp m
      by_cases ear : i∈s
      · rw [outer,ite_eq_left ear];exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ear)
      by_cases jump : i-1∈s
      · rw [outer,ite_eq_right ear,ite_eq_left jump];exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (K11.Classification.SeventeenEleven.Ear.Many.starts_kept D hb jump))
      · rw [outer,ite_eq_right ear,ite_eq_right jump];exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ((prev i).mpr jump))
    · intro m;rcases Finset.mem_union.mp m with low|high
      · obtain ⟨i,ki,rfl⟩:=Finset.mem_image.mp low
        by_cases ear : i∈s
        · have tipOff : tip i ∉ origins D hb := off i ear
          have start : i ∈ origins D hb := ear
          exact Finset.mem_image.mpr ⟨tip i,Finset.mem_univ _,by
            rw [outer,ite_eq_right tipOff,(shift i).1,ite_eq_left start]⟩
        · have notStart : i ∉ origins D hb := ear
          have notPrev : i-1 ∉ origins D hb := (prev i).mp ki
          exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by
            rw [outer,ite_eq_right notStart,ite_eq_right notPrev]⟩
      · obtain ⟨i,si,rfl⟩:=Finset.mem_image.mp high
        exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,ite_eq_left si⟩
  rw [eq,show K.image (K11.Classification.SeventeenEleven.Ear.Many.face E)=row D 2 from all_faces D hb E simple size,←simple]
  ext f
  simp only [row,owners,outerRows,Finset.mem_union,Finset.mem_filter]
  constructor
  · rintro (⟨m,h⟩|⟨m,h⟩)
    · exact ⟨m,by omega⟩
    · exact ⟨m,by rw [Finset.inter_eq_left.mpr h,(D.incidences.faces _ m).1];decide⟩
  · rintro ⟨m,lo⟩
    have three:=(D.incidences.faces _ m).1
    have bound:=Finset.card_le_card (show f∩positiveOwners d⊆f from Finset.inter_subset_left)
    by_cases eq : (f∩positiveOwners d).card=2
    · exact Or.inl ⟨m,eq⟩
    · exact Or.inr ⟨m,Finset.inter_eq_left.mp (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega))⟩

theorem outer_injective (E : K11.Classification.SeventeenEleven.Ear.Many.Packet D hb) (simple : K11.Classification.SeventeenEleven.Ear.Many.Ordinary D hb) (size : (outerRows D).card=17) :
    Function.Injective (outer E) := by
  have shape: Finset.univ.image (outer E)=outerRows D:=outer_image E simple size
  have same : (Finset.univ.image (outer E)).card=(Finset.univ : Finset Slot).card := by rw [shape,size];simp
  intro i j eq;exact (Finset.card_image_iff.mp same) (Finset.mem_univ i) (Finset.mem_univ j) eq

end
end DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network
