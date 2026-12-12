module

public import DiskCovering.N29.Lower.B17.Bridge.Net

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear K10.Classification.SeventeenTen.BridgeChain DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=17}

private theorem owner_part (E : K11.Classification.SeventeenEleven.Ear.Many.Packet D hb) (i : Slot) (m : i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb)) :
    (K11.Classification.SeventeenEleven.Ear.Many.face E i)∩positiveOwners d=(K11.Classification.SeventeenEleven.Ear.Many.ends (origins D hb) i).image (ownerAt D hb) := by
  let o := ownerAt D hb
  let e := (K11.Classification.SeventeenEleven.Ear.Many.ends (origins D hb) i).image o
  have sub : e⊆positiveOwners d := by
    intro v m;obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp m
    exact (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  ext v
  change (v∈insert (E.w i) e∩positiveOwners d) ↔ v∈e
  simp only [Finset.mem_inter,Finset.mem_insert]
  constructor
  · rintro ⟨rfl|h,vo⟩
    · exact (E.non i m vo).elim
    · exact h
  · intro h;exact ⟨Or.inr h,sub h⟩

theorem face_injective (E : K11.Classification.SeventeenEleven.Ear.Many.Packet D hb) : Set.InjOn (K11.Classification.SeventeenEleven.Ear.Many.face E) (K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb)) := by
  intro i im j jm e
  have same := congrArg (fun f : Finset (Fin n) => f∩positiveOwners d) e
  rw [owner_part E i im,owner_part E j jm] at same
  exact K11.Classification.SeventeenEleven.Ear.Many.ends_injective _ (Finset.image_injective (rim17 D hb).1 same)

/-- The clipped SOO lookup exhausts *all* actual two-owner faces. -/
theorem all_faces (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (E : K11.Classification.SeventeenEleven.Ear.Many.Packet D hb)
    (ordinary : K11.Classification.SeventeenEleven.Ear.Many.Ordinary D hb) (count : (outerRows D).card=17) :
    (K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb)).image (K11.Classification.SeventeenEleven.Ear.Many.face E)=row D 2 := by
  let S := origins D hb
  let K := K11.Classification.SeventeenEleven.Ear.Many.kept S
  let O := positiveOwners d
  let F := D.labels.1
  have three : (owners D).card=S.card := by
    have inj : Function.Injective (triangle D hb) := (Finset.image_injective (rim17 D hb).1).comp K11.Classification.SeventeenEleven.Ear.Many.starts_injective
    rw [ordinary,Finset.card_image_of_injective _ inj]
  have part : outerRows D=row D 2 ∪owners D := by
    ext f;simp only [outerRows,row,owners,Finset.mem_filter,Finset.mem_union]
    have le : (f∩O).card≤f.card := Finset.card_le_card Finset.inter_subset_left
    constructor
    · rintro ⟨mf,k⟩
      change 1<(f∩O).card at k
      have sz := (D.incidences.faces _ mf).1
      by_cases eq : (f∩O).card=2
      · exact Or.inl ⟨mf,eq⟩
      · have big : f.card≤(f∩O).card := by omega
        exact Or.inr ⟨mf,Finset.inter_eq_left.mp (Finset.eq_of_subset_of_card_le Finset.inter_subset_left big)⟩
    · rintro (⟨mf,eq⟩|⟨mf,sub⟩)
      · exact ⟨mf,by rw [eq];decide⟩
      · exact ⟨mf,by rw [Finset.inter_eq_left.mpr sub,(D.incidences.faces _ mf).1];decide⟩
  have dis : Disjoint (row D 2) (owners D) := by
    refine Finset.disjoint_left.mpr ?_
    intro f fm m
    have two := (Finset.mem_filter.mp fm).2
    obtain ⟨real,own⟩ := Finset.mem_filter.mp m
    rw [Finset.inter_eq_left.mpr own,(D.incidences.faces _ real).1] at two;contradiction
  have together : K.card+S.card=17 := K11.Classification.SeventeenEleven.Ear.Many.size S
  rw [part,Finset.card_union_of_disjoint dis,three] at count
  apply Finset.eq_of_subset_of_card_le
  · intro f h;obtain ⟨i,im,rfl⟩ := Finset.mem_image.mp h
    refine Finset.mem_filter.mpr ⟨E.actual i im,?_⟩
    rw [owner_part E i im,Finset.card_image_of_injective _ (rim17 D hb).1]
    have pair := (by decide : ∀ j : Slot,j≠tip j ∧ j≠nextOwner (tip j)) i
    change (K11.Classification.SeventeenEleven.Ear.Many.ends S i).card=2
    by_cases j : i∈S <;> simp [K11.Classification.SeventeenEleven.Ear.Many.ends,K11.Classification.SeventeenEleven.Ear.Many.next,j,pair.1,pair.2]
  · rw [Finset.card_image_iff.mpr (face_injective E)]
    change (row D 2).card≤K.card
    omega

/-- Map the remaining SOO faces one-to-one onto the remainders of the original
17-cycle. A real leaf face has the same owner pair as its clipped-circle edge. -/
theorem free_faces (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (E : K11.Classification.SeventeenEleven.Ear.Many.Packet D hb)
    (ordinary : K11.Classification.SeventeenEleven.Ear.Many.Ordinary D hb) (count : (outerRows D).card=17) {z : Fin n} (zo : z∉positiveOwners d)
    {a : Slot} {t : Fin 6} (small : t.val≤3) (fit : Fits (ownerSlots D hb z) a t)
    (actual : sideFaces D.labels.1 (positiveOwners d) z=(sides (ownerSlots D hb z)).image (siteFace D hb z)) :
    (free D hb z).image (K11.Classification.SeventeenEleven.Ear.Many.face E)=row D 2\sideFaces D.labels.1 (positiveOwners d) z := by
  let O := positiveOwners d
  let o := ownerAt D hb
  let S := origins D hb
  let K := K11.Classification.SeventeenEleven.Ear.Many.kept S
  let T := ownerSlots D hb z
  let L := links T
  let H := L.image Prod.fst
  let leaf := sideFaces D.labels.1 O z
  have wi := leaf_indices D hb zo small fit actual
  have ids := (path_keys a t small T (Finset.mem_powerset.mpr fit.2.2.2.1) fit).1
  have lookup := all_faces D hb E ordinary count
  have outer (l : Link) (m : l∈L) : (siteFace D hb z (pair l))∩O=(K11.Classification.SeventeenEleven.Ear.Many.ends S l.1).image o := by
    have next : l.2=K11.Classification.SeventeenEleven.Ear.Many.next S l.1 := (wi l m).2
    have e : pair l=K11.Classification.SeventeenEleven.Ear.Many.ends S l.1 := by rw [pair,K11.Classification.SeventeenEleven.Ear.Many.ends,next]
    rw [←e]
    have sub : (pair l).image o⊆O := by
      intro v vm;obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp vm
      change ownerAt D hb k∈positiveOwners d
      rw [←(rim17 D hb).2.1]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
    ext v;change (v∈insert z ((pair l).image o)∩O) ↔ v∈(pair l).image o
    simp only [Finset.mem_inter,Finset.mem_insert]
    constructor
    · rintro ⟨rfl|h,vo⟩
      · exact (zo vo).elim
      · exact h
    · intro h;exact ⟨Or.inr h,sub h⟩
  have lit : L.image (fun l => siteFace D hb z (pair l))=leaf := by
    rw [show leaf=(sides T).image (siteFace D hb z) from actual,←ids,Finset.image_image];rfl
  have trueFace (l : Link) (lm : l∈L) : K11.Classification.SeventeenEleven.Ear.Many.face E l.1=siteFace D hb z (pair l) := by
    have row := lit ▸ Finset.mem_image_of_mem (fun l => siteFace D hb z (pair l)) lm
    have grade : siteFace D hb z (pair l)∈B15.Classification.FifteenOuter.row D 2 := by
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp row).1,?_⟩
      rw [outer l lm,Finset.card_image_of_injective _ (rim17 D hb).1]
      have distinct : l.1≠l.2 := by
        rcases (Finset.mem_filter.mp lm).2.2 with e|e <;> rw [e] <;> exact (by decide : ∀ i : Slot,∀ b : Bool,i≠dest i b) _ _
      rw [K11.Classification.SeventeenEleven.Ear.Many.ends,←(wi l lm).2];simp [distinct]
    obtain ⟨k,km,eq⟩ := Finset.mem_image.mp (lookup.symm ▸ grade)
    have owns := congrArg (fun f : Finset (Fin n) => f∩O) eq
    rw [owner_part E k km,outer l lm] at owns
    have id := K11.Classification.SeventeenEleven.Ear.Many.ends_injective S (Finset.image_injective (rim17 D hb).1 owns)
    exact id ▸ eq
  have inside (i : Slot) (im : i∈K) : K11.Classification.SeventeenEleven.Ear.Many.face E i∈leaf ↔ i∈H := by
    constructor
    · intro hit;obtain ⟨l,lm,eq⟩ := Finset.mem_image.mp (lit.symm ▸ hit)
      have ix := face_injective E (wi l lm).1 im ((trueFace l lm).trans eq)
      exact ix ▸ Finset.mem_image_of_mem Prod.fst lm
    · intro m;obtain ⟨l,lm,rfl⟩ := Finset.mem_image.mp m
      rw [trueFace l lm];exact lit ▸ Finset.mem_image_of_mem _ lm
  ext f;constructor
  · intro mem;obtain ⟨i,im,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨ik,out⟩ := Finset.mem_sdiff.mp im
    exact Finset.mem_sdiff.mpr ⟨lookup ▸ Finset.mem_image_of_mem _ ik,fun x => out ((inside i ik).mp x)⟩
  · intro mem;obtain ⟨low,out⟩ := Finset.mem_sdiff.mp mem
    obtain ⟨i,ik,rfl⟩ := Finset.mem_image.mp (lookup.symm ▸ low)
    exact Finset.mem_image.mpr ⟨i,Finset.mem_sdiff.mpr ⟨ik,fun h => out ((inside i ik).mpr h)⟩,rfl⟩

end
end DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner
