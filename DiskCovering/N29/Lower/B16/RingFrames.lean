module

public import DiskCovering.N29.Lower.Classification.FullAnnulusPhysical

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full Index shellSide side)
open DiskCovering.N29.Lower.Classification (PairLabels PhysicalDiagram Rim cycleNext diskEdges ownerShell positiveOwners rimEdges)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord
open scoped BigOperators Classical
noncomputable section

abbrev O := Fin 16
abbrev S := Fin 9
structure Frame where
  side : O→S
  port : S→O
  distinct : Function.Injective port

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : S→Fin n}

def slot (hb : (positiveOwners d).card=16) := finCongr hb.symm
def ownerAt (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=16) (i : O) := D.owner (slot hb i)

theorem slot_next {m : ℕ} (h : m=16) (i : O) : cycleNext (finCongr h.symm i)=finCongr h.symm (i+1) := by
  subst m;apply Fin.ext;rfl

structure Bound (A : Full D Q v o) (hb : (positiveOwners d).card=16) (T : Frame) : Prop where
  rim : ∀ i,A.third (slot hb i)=v (T.side i)
  shell : ∀ j,o j=ownerAt D hb (T.port j)

theorem bind (A : Full D Q v o) (hb : (positiveOwners d).card=16) (hi : Function.Injective o)
    (L : NineLabels (ownerShell Q (positiveOwners d) (diskEdges D.labels.1)) (positiveOwners d) D.labels.1 v o) :
    ∃ T : Frame,Bound A hb T := by
  have sides (i : O) := Finset.mem_image.mp (A.onShell (slot hb i))
  choose s _ hs using sides
  have support (j : S) : ∃ i : O,ownerAt D hb i=o j := by
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp (D.listed.2.1.symm ▸ L.2.2.1 j)
    exact ⟨(slot hb).symm u,by simpa [ownerAt] using hu⟩
  choose t ht using support
  refine ⟨⟨s,t,fun a b eq => hi ((ht a).symm.trans ((congrArg _ eq).trans (ht b)))⟩,?_,?_⟩
  · exact fun i => (hs i).symm
  · exact fun j => (ht j).symm

def BeforeAfter (T : Frame) (k : O) (j : S) :=
  (T.side (k-1)=j ∧ T.side k=j+1) ∨ (T.side (k-1)=j+1 ∧ T.side k=j)
def Local (T : Frame) :=
  (∀ k : O,(∀ j,T.port j≠k) → T.side (k-1)=T.side k) ∧
  ∀ j : S,BeforeAfter T (T.port j) j

/-- The count of mixed faces incident to one actual shell-owner edge.
The full annular filling excludes missing or additional mixed triangles. -/
theorem parity (A : Full D Q v o) (hb : (positiveOwners d).card=16) {T : Frame} (B : Bound A hb T)
    (L : NineLabels (ownerShell Q (positiveOwners d) (diskEdges D.labels.1)) (positiveOwners d) D.labels.1 v o)
    (dis : Disjoint Q (positiveOwners d)) (x : S) (k : O) :
    ((({k-1,k}:Finset O).filter (fun i => T.side i=x)).card+
     (Finset.univ.filter (fun j : S => T.port j=k ∧ (x=j ∨ x=j+1))).card)%2=0 := by
  let u := ownerAt D hb
  have ui : Function.Injective u := D.listed.1.comp (slot hb).injective
  have own (i) : u i∈positiveOwners d := D.listed.2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have sq (j) : v j∈Q := (Finset.mem_filter.mp (L.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ j))).1
  have different (j i) : v j≠u i := fun eq => Finset.disjoint_left.mp dis (sq j) (eq.symm ▸ own i)
  let e : Finset (Fin n) := {v x,u k}
  let out := fun i : O => DiskCovering.N29.Lower.Classification.OwnerAnnulus.side D A.third (slot hb i)
  let inn := shellSide v o
  let H := D.labels.1.filter (fun f => e⊆f)
  let R := ({k-1,k}:Finset O).filter (fun i => T.side i=x)
  let I := Finset.univ.filter (fun j : S => T.port j=k ∧ (x=j ∨ x=j+1))
  have orows (i) : out i={v (T.side i),u i,u (i+1)} := by
    change {A.third (slot hb i), D.owner (slot hb i), D.owner (cycleNext (slot hb i))} = _
    rw [B.rim i]
    change {v (T.side i), D.owner (finCongr hb.symm i), D.owner (cycleNext (finCongr hb.symm i))} = _
    rw [slot_next hb i]
    rfl
  have irows (j) : inn j={v j,v (j+1),u (T.port j)} := by
    simp only [inn,shellSide,B.shell,show ∀ j : S,finRotate 9 j=j+1 by decide +kernel];rfl
  have pred (i : O) : k=i+1 ↔ i=k-1 := by constructor <;> intro h <;> rw [h] <;> abel
  have occ (i) : e⊆out i ↔ i∈R := by
    rw [orows]
    simp only [e,R,Finset.insert_subset_iff,Finset.singleton_subset_iff,Finset.mem_insert,Finset.mem_singleton,
      Finset.mem_filter,L.1.eq_iff,ui.eq_iff,different,fun i j => (different j i).symm,pred]
    grind
  have icc (j) : e⊆inn j ↔ j∈I := by
    rw [irows]
    simp only [e,I,Finset.insert_subset_iff,Finset.singleton_subset_iff,Finset.mem_insert,Finset.mem_singleton,
      Finset.mem_filter,Finset.mem_univ,true_and,L.1.eq_iff,ui.eq_iff,different,fun i j => (different j i).symm]
    grind
  have exactSet : H=R.image out ∪ I.image inn := by
    ext f
    constructor
    · intro mem
      obtain ⟨hf,sub⟩ := Finset.mem_filter.mp mem
      rw [A.fill] at hf
      rcases Finset.mem_union.mp hf with h|h
      · rcases Finset.mem_union.mp h with block|via
        · exact (Finset.disjoint_left.mp dis ((Finset.mem_filter.mp block).2 (sub (by simp [e]))) (own k)).elim
        · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp via
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem inn ((icc j).mp sub))
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
        let a := (slot hb).symm i
        have eq : out a=DiskCovering.N29.Lower.Classification.OwnerAnnulus.side D A.third i := by simp [out,a]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a,(occ a).mp (eq.symm ▸ sub),eq⟩)
    · intro mem
      rcases Finset.mem_union.mp mem with a|b
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp a
        exact Finset.mem_filter.mpr ⟨A.rimFaces _,(occ i).mpr hi⟩
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp b
        exact Finset.mem_filter.mpr ⟨A.shellFaces _,(icc j).mpr hj⟩
  have apart : Disjoint (R.image out) (I.image inn) := by
    refine A.apart.mono ?_ (Finset.image_subset_image (Finset.subset_univ _))
    intro f hf;obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf;exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have no : e∉rimEdges D.labels.2 := by
    intro edge
    rw [←D.listed.2.2,rimEdges,PairLabels,Finset.image_image] at edge
    obtain ⟨i,_,same⟩ := Finset.mem_image.mp edge
    have edgeOwners : ({D.owner i,D.owner (cycleNext i)}:Finset (Fin n))⊆positiveOwners d := by
      have member (j : Index d) : D.owner j ∈ positiveOwners d :=
        Eq.mp (congrArg (fun owners : Finset (Fin n) => D.owner j ∈ owners) D.listed.2.1)
          (Finset.mem_image_of_mem D.owner (Finset.mem_univ j))
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨member i, member (cycleNext i)⟩
    change ({D.owner i,D.owner (cycleNext i)}:Finset (Fin n))=e at same
    exact Finset.disjoint_left.mp dis (sq x) (edgeOwners (same.symm ▸ Finset.mem_insert_self _ _))
  have even : H.card%2=0 := by
    by_cases empty : H.Nonempty
    · obtain ⟨f,hf⟩ := empty
      have h := D.incidences.recurs.edge_incidence (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hf).2
        (by simp [e,different] : e.card=2)
      change H.card=(if e∈rimEdges D.labels.2 then 1 else 2) at h
      simp [h,no]
    · simp [Finset.not_nonempty_iff_eq_empty.mp empty]
  have outInjective : Function.Injective out := A.distinctRim.comp (slot hb).injective
  have inInjective : Function.Injective inn := A.distinctShell
  rw [exactSet, Finset.card_union_of_disjoint apart, Finset.card_image_of_injective R outInjective,
      Finset.card_image_of_injective I inInjective] at even
  exact even

private theorem ends_from_parity : ∀ a b j : S,
    (∀ x : S,((if a=x then 1 else 0)+(if b=x then 1 else 0)+
       (if x=j ∨ x=j+1 then 1 else 0 : ℕ))%2=0) →
    (a=j ∧ b=j+1) ∨ (a=j+1 ∧ b=j) := by decide +kernel

theorem transitions (A : Full D Q v o) (hb : (positiveOwners d).card=16) {T : Frame} (B : Bound A hb T)
    (L : NineLabels (ownerShell Q (positiveOwners d) (diskEdges D.labels.1)) (positiveOwners d) D.labels.1 v o)
    (dis : Disjoint Q (positiveOwners d)) : Local T := by
  have pred : ∀ k : O,k-1≠k := by decide +kernel
  have occurrence (k : O) (x : S) : (({k-1,k}:Finset O).filter (fun i => T.side i=x)).card=
      (if T.side (k-1)=x then 1 else 0)+(if T.side k=x then 1 else 0) := by
    by_cases a : T.side (k-1)=x <;> by_cases b : T.side k=x <;>
      simp [Finset.filter_insert,Finset.filter_singleton,a,b,pred]
  constructor
  · intro k none
    have turn := parity A hb B L dis (T.side (k-1)) k
    rw [occurrence] at turn
    by_contra neq
    simp [none,Ne.symm neq] at turn
  · intro j
    apply ends_from_parity
    intro x
    have turn := parity A hb B L dis x (T.port j)
    rw [occurrence] at turn
    have sel : Finset.univ.filter (fun a : S => T.port a=T.port j ∧ (x=a ∨ x=a+1))=
        (if x=j ∨ x=j+1 then {j} else ∅) := by
      ext a
      split <;> simp_all [T.distinct.eq_iff]
    by_cases h : x=j ∨ x=j+1 <;> simpa [sel,h] using turn

end
end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen
