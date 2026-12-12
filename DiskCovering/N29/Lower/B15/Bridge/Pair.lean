module

public import DiskCovering.N29.Lower.B15.StripPhysical
public import DiskCovering.N29.Lower.B15.Profiles
meta import DiskCovering.N29.Lower.B15.StripPhysical
meta import DiskCovering.N29.Lower.B15.Profiles

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenStrip
open DiskCovering.N29.Lower.B15.Classification.FifteenStrip (Face NoThree Owner base labels owner)
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim diskEdges ownerShell positiveOwners rimEdges)
open DiskCovering.N29.Lower.B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Bridge.Receiver.BridgeLeaf
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

def rimFace (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=15) (x : Fin n) (i : Owner) : Finset (Fin n) :=
  {DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner D hb i,DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner D hb (i+1),x}

def marked (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=15) (x : Fin n) :=
  Finset.univ.filter (fun i : Owner => rimFace D hb x i∈D.labels.1)

private theorem owner_mem (hb : (positiveOwners d).card=15) (i : Owner) : DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner D hb i∈positiveOwners d :=
  D.listed.2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ (finCongr hb.symm i))

theorem marked_faces (hb : (positiveOwners d).card=15) {x : Fin n} (non : x∉positiveOwners d)
    (noChord : ∀ e∈diskEdges D.labels.1,e⊆positiveOwners d → e∈rimEdges D.labels.2) :
    (marked D hb x).image (rimFace D hb x)=sideFaces D.labels.1 (positiveOwners d) x ∧
      Function.Injective (rimFace D hb x) := by
  let o := DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner D hb
  have inj : Function.Injective o := D.listed.1.comp (finCongr hb.symm).injective
  let f := rimFace D hb x
  have erase (i : Owner) : (f i).erase x={o i,o (i+1)} := by
    ext j
    simp only [f,rimFace,o,Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    have a:=owner_mem (D:=D) hb i;have b:=owner_mem (D:=D) hb (i+1);grind
  constructor
  · ext g
    constructor
    · intro m
      obtain ⟨i,im,rfl⟩:=Finset.mem_image.mp m
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp im).2,by simp [rimFace],
        by rw [show (rimFace D hb x i).erase x=_ from erase i]
           simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro (owner_mem (D:=D) hb i) (owner_mem (D:=D) hb (i+1))⟩
    · intro m
      obtain ⟨hf,xg,owns⟩:=Finset.mem_filter.mp m
      have size : (g.erase x).card=2 := by rw [Finset.card_erase_of_mem xg,(D.incidences.faces _ hf).1]
      have cut:=noChord (g.erase x) (Finset.mem_biUnion.mpr ⟨g,hf,
        Finset.mem_powersetCard.mpr ⟨Finset.erase_subset _ _,size⟩⟩) owns
      rw [DiskCovering.N29.Lower.B15.Classification.FifteenOuter.rim_labels D hb] at cut
      obtain ⟨i,_,eq⟩:=Finset.mem_image.mp cut
      have same : f i=g := by
        have xs:=Finset.insert_erase xg
        rw [←eq] at xs
        change {o i,o (i+1),x}=g
        convert xs using 1; ext h; simp [o,or_comm,or_left_comm]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,show f i∈D.labels.1 by rw [same]; exact hf⟩,same⟩
  · intro i j eq
    have known : ∀ i j : Owner,({i,i+1}:Finset Owner)={j,j+1} → i=j := by decide +kernel
    apply known i j
    apply Finset.image_injective inj
    have e:=congrArg (fun g : Finset (Fin n) => g.erase x) eq
    simpa only [Finset.image_insert,Finset.image_singleton] using ((erase i).symm.trans (e.trans (erase j)))

def adjacentSlots (I : Finset Owner) := I∪I.image (fun j => j+1)

/-- On the actual cyclic list of 15 indices, a set with at most one extra
endpoint is a single interval (or the whole ring). Forbidding three
successive marked edges and requiring two leaves exactly two successive
indices. The calculation ranges over subsets of these 15 indices. -/
private theorem run_pair : ∀ I : Finset Owner,2≤I.card → (adjacentSlots I).card≤I.card+1 →
    (∀ i : Owner,¬(i∈I ∧ i+1∈I ∧ i+2∈I)) → ∃ i : Owner,I={i,i+1} := by native_decide

theorem leaf_pair (A : Autonomous d mark r D.labels Q) (hb : (positiveOwners d).card=15)
    (strip : NoThree D hb) (noChord : ∀ e∈diskEdges D.labels.1,e⊆positiveOwners d → e∈rimEdges D.labels.2)
    {x y : Fin n} (alone : rest (positiveOwners d) Q={x}) (yq : y∈Q)
    (parent : Q.filter (fun j => j∈neighbors D.labels.1 x)={y})
    (two : 2≤(sideFaces D.labels.1 (positiveOwners d) x).card)
    (degree : (sideFaces D.labels.1 (positiveOwners d) x).card+2=(neighbors D.labels.1 x).card) :
    (∃ i : Owner,marked D hb x={i,i+1}) ∧ (sideFaces D.labels.1 (positiveOwners d) x).card=2 ∧
      (neighbors D.labels.1 x).card=4 := by
  let O:=positiveOwners d
  let I:=marked D hb x
  let o:=DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner D hb
  have hx : x∈rest O Q := alone.symm ▸ Finset.mem_singleton_self x
  have non : x∉O := fun m => (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right Q m)
  obtain ⟨fs,fi⟩ := marked_faces (D:=D) hb non noChord
  have count : I.card=(sideFaces D.labels.1 O x).card := by
    rw [←fs,Finset.card_image_of_injective _ fi]
  have iny : y∈neighbors D.labels.1 x := (Finset.mem_filter.mp (parent.symm ▸ Finset.mem_singleton_self y)).2
  have sub : (adjacentSlots I).image o⊆(neighbors D.labels.1 x).erase y := by
    intro j jm
    obtain ⟨k,km,rfl⟩:=Finset.mem_image.mp jm
    have own:=owner_mem (D:=D) hb k
    refine Finset.mem_erase.mpr ⟨fun eq => Finset.disjoint_left.mp A.nonowners yq (eq ▸ own),?_⟩
    obtain im|im:=Finset.mem_union.mp km
    · exact adjacent_of_face (Finset.mem_filter.mp im).2 (fun eq => non (eq.symm ▸ own))
        (by simp [rimFace]) (by simp [rimFace,o])
    · obtain ⟨j,jI,rfl⟩:=Finset.mem_image.mp im
      exact adjacent_of_face (Finset.mem_filter.mp jI).2 (fun eq => non (eq.symm ▸ own))
        (by simp [rimFace]) (by simp [rimFace,o])
  have b:=Finset.card_le_card sub
  have injO : Function.Injective o := D.listed.1.comp (finCongr hb.symm).injective
  rw [Finset.card_image_of_injective _ injO,
    Finset.card_erase_of_mem iny] at b
  have forbidden (i : Owner) : ¬(i∈I ∧ i+1∈I ∧ i+2∈I) := by
    rintro ⟨m,h,g⟩
    apply strip i x non
    have first := (Finset.mem_filter.mp m).2
    have second := (Finset.mem_filter.mp h).2
    have third := (Finset.mem_filter.mp g).2
    have facts (f : Face) : base f+i=i+base f ∧ (base f+1)+i=(i+base f)+1 := by constructor <;> ac_rfl
    intro f
    fin_cases f
    · simpa [labels,base,rimFace,add_comm] using first
    · simpa [labels,base,rimFace,add_comm,add_left_comm,add_assoc] using second
    · simpa [labels,base,rimFace,add_comm,add_left_comm,add_assoc] using third
  change 2 ≤ (sideFaces D.labels.1 O x).card at two
  change (sideFaces D.labels.1 O x).card + 2 = (neighbors D.labels.1 x).card at degree
  obtain ⟨i,eq⟩ := run_pair I (by omega) (by omega) forbidden
  have ne : ∀ i : Owner,i≠i+1 := by decide +kernel
  have size : I.card=2 := by rw [eq,Finset.card_pair (ne _)]
  have faceCount : (sideFaces D.labels.1 O x).card = 2 := count.symm.trans size
  exact ⟨⟨i,eq⟩,faceCount,by omega⟩

def LeafCase (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=15) :=
  ∃ x y : Fin n, ∃ i : Owner, rest (positiveOwners d) Q={x} ∧ y∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1) ∧
    Q.filter (fun j => j∈neighbors D.labels.1 x)={y} ∧ marked D hb x={i,i+1} ∧
    (neighbors D.labels.1 x).card=4 ∧ (sideFaces D.labels.1 (positiveOwners d) x).card=2

theorem original_leaf (A : Autonomous d mark r D.labels Q) (hb : (positiveOwners d).card=15)
    (outer : Outside D Q) (strip : NoThree D hb)
    (noChord : ∀ e∈diskEdges D.labels.1,e⊆positiveOwners d → e∈rimEdges D.labels.2) :
    Q.card=14 ∨ LeafCase D Q hb := by
  rcases outer with ⟨q,_⟩|⟨_,x,y,alone,yq,parent,ys,_,two,degree,_⟩
  · exact Or.inl q
  · obtain ⟨⟨i,mark⟩,size,four⟩:=leaf_pair A hb strip noChord alone yq parent two degree
    exact Or.inr ⟨x,y,i,alone,ys,parent,mark,four,size⟩

end
end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenStrip
