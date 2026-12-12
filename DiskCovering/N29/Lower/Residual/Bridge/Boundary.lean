module

public import DiskCovering.N29.Lower.Residual.Bridge.Links
public import DiskCovering.N29.Lower.Residual.Bridge.OwnerCount
meta import DiskCovering.N29.Lower.Residual.Bridge.Links
meta import DiskCovering.N29.Lower.Residual.Bridge.OwnerCount

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open scoped Classical
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

def NoChord (D : PhysicalDiagram d mark r) : Prop :=
  ∀ e∈diskEdges D.labels.1,e⊆positiveOwners d → e∈rimEdges D.labels.2

private theorem rim17_aux {b : ℕ} (o : Fin b→Fin n) (hb : b=17) :
    Finset.univ.image (fun i : Slot => o (finCongr hb.symm i))=Finset.univ.image o ∧
    PairLabels o=Finset.univ.image (fun i : Slot => (o (finCongr hb.symm i),o (finCongr hb.symm (nextOwner i)))) := by
  subst b
  have idR : ∀ i : Slot,cycleNext i=nextOwner i := by decide
  simp [PairLabels,idR]

theorem rim17 (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) :
    Function.Injective (ownerAt D hb) ∧ Finset.univ.image (ownerAt D hb)=positiveOwners d ∧
    D.labels.2=Finset.univ.image (fun i => (ownerAt D hb i,ownerAt D hb (nextOwner i))) := by
  obtain ⟨H,J⟩ := rim17_aux D.owner hb
  exact ⟨D.listed.1.comp (finCongr hb.symm).injective,H.trans D.listed.2.1,D.listed.2.2.symm.trans J⟩

private theorem triangle_free : ∀ i j k : Slot,
    (j=nextOwner i ∨ j=prevOwner i) → (k=nextOwner i ∨ k=prevOwner i) →
    (k=nextOwner j ∨ k=prevOwner j) → False := by native_decide

/-- An owner-only face forces an actual internal owner chord on the
original seventeen-ring. -/
theorem no_owner_face (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (H : NoChord D) (f : Finset (Fin n)) (hf : f∈D.labels.1) : ¬f⊆positiveOwners d := by
  let o := ownerAt D hb
  obtain ⟨inj,actual,rim⟩ := rim17 D hb
  intro sub
  have sz := (D.incidences.faces f hf).1
  obtain ⟨a,af,b,bf,ab⟩ := Finset.one_lt_card.mp (by omega : 1<f.card)
  have more : ¬ f⊆({a,b}:Finset (Fin n)) := by
    intro fail
    have num := Finset.card_le_card fail
    simp [ab,sz] at num
  obtain ⟨c,cf,third⟩ := Finset.not_subset.mp more
  have bc : b≠c := fun eq => third (by simp [←eq])
  have ac : a≠c := fun eq => third (by simp [←eq])
  have slot (u) (um : u∈f) : ∃ t,o t=u := by
    have mem := sub um
    rw [←actual] at mem
    obtain ⟨t,_,eq⟩ := Finset.mem_image.mp mem
    exact ⟨t,eq⟩
  obtain ⟨i,rfl⟩ := slot a af
  obtain ⟨j,rfl⟩ := slot b bf
  obtain ⟨k,rfl⟩ := slot c cf
  have near (u v : Slot) (uf : o u∈f) (vf : o v∈f) (ne : o u≠o v) :
      v=nextOwner u ∨ v=prevOwner u :=
    (only_outer_neighbors D o inj actual rim H u (adjacent_of_face hf ne uf vf) (sub vf)).imp
      (fun eq => inj eq) (fun eq => inj eq)
  exact triangle_free i j k (near i j af bf ab) (near i k af cf ac) (near j k bf cf bc)

def rimTriple (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (w : Slot→Fin n) (i : Slot) : Finset (Fin n) :=
  {w i,ownerAt D hb i,ownerAt D hb (nextOwner i)}

theorem rim_edge (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (i : Slot) : ({ownerAt D hb i,ownerAt D hb (nextOwner i)}:Finset (Fin n))∈rimEdges D.labels.2 := by
  rw [(rim17 D hb).2.2,rimEdges,Finset.image_image]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

/-- At all seventeen physical handovers the unique incident retained
face has a nonowner as its third vertex. Both labels of the directed
edge and the third label are on the same original diagram. -/
theorem rim_thirds_of_no_owner_face (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (H : ∀ f∈D.labels.1,¬f⊆positiveOwners d) :
    ∃ w : Slot→Fin n,(∀ i,w i∉positiveOwners d) ∧ (∀ i,rimTriple D hb w i∈D.labels.1) ∧
      ∀ i f,f∈D.labels.1 → ownerAt D hb i∈f → ownerAt D hb (nextOwner i)∈f →
        f=rimTriple D hb w i := by
  let o := ownerAt D hb
  have owns (i : Slot) : o i∈positiveOwners d := (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have work (i : Slot) : ∃ u,u∉positiveOwners d ∧
      ({u,o i,o (nextOwner i)}:Finset (Fin n))∈D.labels.1 ∧
      ∀ f,f∈D.labels.1 → o i∈f → o (nextOwner i)∈f → f={u,o i,o (nextOwner i)} := by
    let e := ({o i,o (nextOwner i)}:Finset (Fin n))
    have ne : o i ≠ o (nextOwner i) :=
      (rim17 D hb).1.ne ((by decide : ∀ j : Slot,j≠nextOwner j) i)
    have ec : e.card=2 := by simp [e,ne]
    have er : e∈rimEdges D.labels.2 := rim_edge D hb i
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

theorem rim_thirds (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (H : NoChord D) :
    ∃ w : Slot→Fin n,(∀ i,w i∉positiveOwners d) ∧ (∀ i,rimTriple D hb w i∈D.labels.1) ∧
      ∀ i f,f∈D.labels.1 → ownerAt D hb i∈f → ownerAt D hb (nextOwner i)∈f →
        f=rimTriple D hb w i :=
  rim_thirds_of_no_owner_face D hb (no_owner_face D hb H)

def supportTri (P : ShellPatch (positiveOwners d) Q D.labels.1) (j : Fin P.size) : Finset (Fin n) :=
  {P.vertices j,P.vertices (finRotate P.size j),P.supporter j}

structure OuterRows (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17)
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

/-- Original exterior rows at Q=11 under absence of an internal owner
chord. They consist of all seventeen physical rim rows, the nine
actual shell-support rows and the two labelled faces of the unique
bridge. No exterior word or proposed order of its rows is supplied. -/
theorem outer_rows (A : Autonomous d mark r D.labels Q)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9)
    (hn : n=29) (hb : (positiveOwners d).card=17) (hq : Q.card=11)
    {x : Fin n} (alone : rest (positiveOwners d) Q={x}) (H : NoChord D) :
    Nonempty (OuterRows D Q hb P x) := by
  obtain ⟨y,yQ,parent⟩ := parent_under_no_chords A P hs hn hb hq H alone
  obtain ⟨_,_,a,ao,b,bo,ab,fa,fb⟩ := parent_faces A alone parent
  obtain ⟨w,inw,real',unique⟩ := rim_thirds D hb H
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
  refine ⟨⟨y,parent,a,b,ao,bo,ab,w,inw,real',unique,fa,fb,?_⟩⟩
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
      have owners : ({p,t} : Finset (Fin n)) ⊆ positiveOwners d :=
        Finset.insert_subset_iff.mpr ⟨po, Finset.singleton_subset_iff.mpr to'⟩
      have chord := H {p,t} (mem_neighbors.mp (adjacent_of_face hf pt pf tf)) owners
      rw [(rim17 D hb).2.2,rimEdges,Finset.image_image] at chord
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
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf
