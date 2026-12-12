module

public import DiskCovering.N29.Lower.B16.Leaf.Patch

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim ShellPatch onBlock positiveOwners rimEdges)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen (ownerAt)
open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut (Slot nextOwner prevOwner rim16 knot two_rods)
open Residual.Bridge.Receiver.BridgeLeaf (steps rest site_cases sideFaces NoChord linkFaces supportTri only_shell_support parent_faces three_owners_two_sides original_owner_link_at)
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
def rimTriple (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=16)
    (w : Slot→Fin n) (i : Slot) : Finset (Fin n) :=
  {w i,ownerAt D hb i,ownerAt D hb (nextOwner i)}

/-- At all sixteen physical handovers the unique incident retained
face has a nonowner as its third vertex. Both labels of the directed
edge and the third label are on the same original diagram. -/
theorem rim_thirds_of_no_owner_face (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=16)
    (H : ∀ f∈D.labels.1,¬f⊆positiveOwners d) :
    ∃ w : Slot→Fin n,(∀ i,w i∉positiveOwners d) ∧ (∀ i,rimTriple D hb w i∈D.labels.1) ∧
      ∀ i f,f∈D.labels.1 → ownerAt D hb i∈f → ownerAt D hb (nextOwner i)∈f →
        f=rimTriple D hb w i := by
  let o := ownerAt D hb
  have owns (i : Slot) : o i∈positiveOwners d := (rim16 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have work (i : Slot) : ∃ u,u∉positiveOwners d ∧
      ({u,o i,o (nextOwner i)}:Finset (Fin n))∈D.labels.1 ∧
      ∀ f,f∈D.labels.1 → o i∈f → o (nextOwner i)∈f → f={u,o i,o (nextOwner i)} := by
    let e := ({o i,o (nextOwner i)}:Finset (Fin n))
    have ne := (rim16 D hb).1.ne ((by decide : ∀ j : Slot,j≠nextOwner j) i)
    have ec : e.card=2 := Finset.card_pair ne
    have er : e∈rimEdges D.labels.2 := DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim_side i
    obtain ⟨g,hg,edge⟩ := Finset.mem_biUnion.mp ((D.incidences.recurs.filled_labels (by omega)).rim_subset er)
    have eg := (Finset.mem_powersetCard.mp edge).1
    have count := D.incidences.recurs.edge_incidence hg eg ec
    change (D.labels.1.filter (fun f => e⊆f)).card=(if e∈rimEdges D.labels.2 then 1 else 2) at count
    rw [ite_eq_left er] at count
    obtain ⟨u,ug,uo⟩ := Finset.not_subset.mp (H g hg)
    have ue : u∉e := by
      intro m
      rcases Finset.mem_insert.mp m with eq | eq
      · exact uo (eq.symm ▸ owns i)
      · exact uo ((Finset.mem_singleton.mp eq).symm ▸ owns _)
    have eq : insert u e=g := by
      apply Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨ug,eg⟩)
      rw [(D.incidences.faces _ hg).1,Finset.card_insert_of_notMem ue,ec]
    refine ⟨u,uo,eq.symm ▸ hg,?_⟩
    intro f hf left right
    have ef : e⊆f := by simp [e,Finset.insert_subset_iff,left,right]
    exact (Finset.card_le_one.mp count.le f (Finset.mem_filter.mpr ⟨hf,ef⟩)
      g (Finset.mem_filter.mpr ⟨hg,eg⟩)).trans eq.symm
  choose w no real' unique using work
  exact ⟨w,no,real',unique⟩

structure OuterRows (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=16)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (x : Fin n) where
  y : Fin n
  parent : Q.filter (fun j => j∈neighbors D.labels.1 x)={y}
  a : Fin n
  b : Fin n
  a_owner : a∈positiveOwners d
  b_owner : b∈positiveOwners d
  distinct : a≠b
  w : Slot→Fin n
  inner : ∀ i,w i∉positiveOwners d
  actual : ∀ i,rimTriple D hb w i∈D.labels.1
  rim_unique : ∀ i f,f∈D.labels.1 → ownerAt D hb i∈f → ownerAt D hb (nextOwner i)∈f → f=rimTriple D hb w i
  bridgeA : ({x,y,a}:Finset (Fin n))∈D.labels.1
  bridgeB : ({x,y,b}:Finset (Fin n))∈D.labels.1
  all_faces : ∀ f,f∈D.labels.1 ↔ f∈onBlock D.labels.1 Q ∨ (∃ j,f=supportTri P j) ∨
    (∃ i,f=rimTriple D hb w i) ∨ f={x,y,a} ∨ f={x,y,b}

/-- All 16+9+2 exterior faces of the actual bridge block. -/
theorem outer_rows (A : Autonomous d mark r D.labels Q) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (hb : (positiveOwners d).card=16) {x y : Fin n}
    (leaf : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.Attached D Q x y) (H : NoChord D)
    (noOOO : ∀ f∈D.labels.1,¬f⊆positiveOwners d) :
    ∃ Z : OuterRows D Q hb P x,Z.y=y := by
  obtain ⟨alone,yQ,parent,_,_,_,_,a,ao,b,bo,ab,fa,fb⟩ := leaf
  obtain ⟨w,inw,real',unique⟩ := rim_thirds_of_no_owner_face D hb noOOO
  let O := positiveOwners d
  let F := D.labels.1
  have xr : x∈rest O Q := alone.symm ▸ Finset.mem_singleton_self x
  have xQ : x∉Q := fun h => (Finset.mem_sdiff.mp xr).2 (Finset.mem_union_left _ h)
  have xO : x∉O := fun h => (Finset.mem_sdiff.mp xr).2 (Finset.mem_union_right _ h)
  have yO : y∉O := Finset.disjoint_left.mp A.nonowners yQ
  have xy : x≠y := fun h => xQ (h.symm ▸ yQ)
  let ga : Finset (Fin n) := {x,y,a}
  let gb : Finset (Fin n) := {x,y,b}
  have both {f : Finset (Fin n)} (hf : f∈F) (xf : x∈f) (yf : y∈f) : f=ga ∨ f=gb := by
    let pair := F.filter (fun g => x∈g ∧ y∈g)
    have lim : pair.card≤2 := pair_at_most_two D xy
    have ma : ga∈pair := Finset.mem_filter.mpr ⟨fa,by simp [ga]⟩
    have mb : gb∈pair := Finset.mem_filter.mpr ⟨fb,by simp [gb]⟩
    have ne : ga≠gb := by
      intro same
      have am : a∈gb := same ▸ (by simp [ga] : a∈ga)
      simp [gb,show a≠x from fun eq => xO (eq ▸ ao),show a≠y from fun eq => yO (eq ▸ ao),ab] at am
    have uniq := Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff,ma,mb] : ({ga,gb}:Finset (Finset (Fin n)))⊆pair)
      (by simpa [ne] using lim)
    have mem : f∈pair := Finset.mem_filter.mpr ⟨hf,xf,yf⟩
    have sel : f∈({ga,gb}:Finset (Finset (Fin n))) := uniq.symm ▸ (mem : f∈pair)
    simpa using sel
  refine ⟨⟨y,parent,a,b,ao,bo,ab,w,inw,real',unique,fa,fb,?_⟩,rfl⟩
  intro f
  constructor
  · intro hf
    by_cases block : f⊆Q
    · exact Or.inl (Finset.mem_filter.mpr ⟨hf,block⟩)
    right
    by_cases two : 1<(f∩O).card
    · obtain ⟨p,hp,t,ht,pt⟩ := Finset.one_lt_card.mp two
      obtain ⟨pf,po⟩ := Finset.mem_inter.mp hp
      obtain ⟨tf,to'⟩ := Finset.mem_inter.mp ht
      have chord := H {p,t} (mem_neighbors.mp (adjacent_of_face hf pt pf tf)) (Finset.insert_subset_iff.mpr ⟨po,Finset.singleton_subset_iff.mpr to'⟩)
      rw [(rim16 D hb).2.2,rimEdges,Finset.image_image] at chord
      obtain ⟨i,_,e⟩ := Finset.mem_image.mp chord
      change ({ownerAt D hb i,ownerAt D hb (nextOwner i)}:Finset (Fin n))={p,t} at e
      have sub : ({ownerAt D hb i,ownerAt D hb (nextOwner i)}:Finset (Fin n))⊆f := by rw [e]; simp [Finset.insert_subset_iff,pf,tf]
      exact Or.inr (Or.inl ⟨i,unique i f hf (sub (by simp)) (sub (by simp))⟩)
    · have sz := (D.incidences.faces _ hf).1
      have parts := Finset.card_sdiff_add_card_inter f O
      obtain ⟨p,hp,t,ht,pt⟩ := Finset.one_lt_card.mp (by omega : 1<(f\O).card)
      obtain ⟨pf,pn⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨tf,tn⟩ := Finset.mem_sdiff.mp ht
      have pr : p∈Q ∨ p=x := (site_cases x alone p).imp_right (fun h => h.resolve_left pn)
      have tr : t∈Q ∨ t=x := (site_cases x alone t).imp_right (fun h => h.resolve_left tn)
      have bridge (z) (zf : z∈f) (zq : z∈Q) (xf : x∈f) : f=ga ∨ f=gb := by
        have xz : x≠z := fun h => xQ (h.symm ▸ zq)
        have zm : z∈Q.filter (fun j => j∈neighbors D.labels.1 x) :=
          Finset.mem_filter.mpr ⟨zq,adjacent_of_face hf xz xf zf⟩
        have zy := Finset.mem_singleton.mp (parent ▸ zm)
        exact both hf xf (zy ▸ zf)
      rcases pr with pq|rfl <;> rcases tr with tq|rfl
      · exact Or.inl (only_shell_support D A P pt pq tq hf pf tf block)
      · exact Or.inr (Or.inr (bridge p pf pq tf))
      · exact Or.inr (Or.inr (bridge t tf tq pf))
      · exact (pt rfl).elim
  · rintro (flow|⟨j,rfl⟩|⟨i,rfl⟩|rfl|rfl)
    · exact (Finset.mem_filter.mp flow).1
    · exact P.outside j
    · exact real' i
    · exact fa
    · exact fb

end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf
