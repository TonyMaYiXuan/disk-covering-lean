module

public import DiskCovering.N29.Lower.Residual.ChordTip
meta import DiskCovering.N29.Lower.Residual.ChordTip

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf
open Bridge.Receiver.BridgeLeaf (NoChord Slot nextOwner ownerAt rim17 rimTriple rim_edge rim_thirds_of_no_owner_face steps supportTri)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open scoped Classical
noncomputable section

private theorem cycle_id {k : ℕ} (h : k=9 ∨ k=10 ∨ k=11) :
    Function.Injective (fun i : Fin k => ({i,finRotate k i}:Finset (Fin k))) := by
  rcases h with rfl|rfl|rfl <;> decide

private theorem rim_id : Function.Injective (fun i : Slot => ({i,nextOwner i}:Finset Slot)) := by decide

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

structure Exterior (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) where
  w : Slot→Fin n
  shell : ∀ i,w i∈Finset.univ.image P.vertices
  side : ∀ i,rimTriple D hb w i∈D.labels.1
  allFaces : ∀ f,f∈D.labels.1 ↔ f∈onBlock D.labels.1 Q ∨
    (∃ j,f=supportTri P j) ∨ ∃ i,f=rimTriple D hb w i
  noChord : NoChord D

private theorem has_short_pair : ∀ a b c : Slot,a≠b → b≠c → a≠c →
    (steps a b≤3 ∨ steps b a≤3) → (steps b c≤3 ∨ steps c b≤3) → (steps c a≤3 ∨ steps a c≤3) →
    ∃ i j : Slot,(i∈({a,b,c}:Finset Slot) ∧ j∈({a,b,c}:Finset Slot)) ∧ steps i j=2 := by native_decide

/-- If any original face is owner-only in the short-chord domain, a
genuine two-slot chord cuts a degree-two original owner tip, which
cannot supply a single one of the nine shell edges. -/
theorem ear_of_owner_face (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (A : Autonomous d mark r D.labels Q) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (short : ∀ i j : Slot,ownerAt D hb j∈neighbors D.labels.1 (ownerAt D hb i) →
      steps i j≤3 ∨ steps j i≤3) (ear : ∃ f∈D.labels.1,f⊆positiveOwners d) :
    ∃ i j : Slot,steps i j=2 ∧ ownerAt D hb j∈neighbors D.labels.1 (ownerAt D hb i) ∧
      (∀ u∈neighbors D.labels.1 (ownerAt D hb (i+1)),u=ownerAt D hb i ∨ u=ownerAt D hb j) ∧
      ∀ s,P.supporter s≠ownerAt D hb (i+1) := by
  let o := ownerAt D hb
  obtain ⟨f,inF,sub⟩ := ear
  obtain ⟨x,y,z,xy,xz,yz,eq⟩ := Finset.card_eq_three.mp (D.incidences.faces _ inF).1
  have index (x : Fin n) (hx : x∈f) : ∃ k,o k=x := by
    have inO := sub hx
    rw [←(rim17 D hb).2.1] at inO
    obtain ⟨k,_,e⟩ := Finset.mem_image.mp inO; exact ⟨k,e⟩
  obtain ⟨a,rfl⟩ := index x (by simp [eq])
  obtain ⟨b,rfl⟩ := index y (by simp [eq])
  obtain ⟨c,rfl⟩ := index z (by simp [eq])
  have get {u v : Slot} (ne : o u≠o v) (mu : o u∈f) (mv : o v∈f) :=
    short u v (adjacent_of_face inF ne mu mv)
  obtain ⟨i,j,⟨iMem,jMem⟩,two⟩ := has_short_pair a b c (fun h => xy (congrArg o h))
    (fun h => yz (congrArg o h)) (fun h => xz (congrArg o h))
    (get xy (by simp [eq]) (by simp [eq])) (get yz (by simp [eq]) (by simp [eq]))
    (get xz.symm (by simp [eq]) (by simp [eq]))
  have member {k : Slot} (m : k∈({a,b,c}:Finset Slot)) : o k∈f := by
    simpa only [eq,Finset.image_insert,Finset.image_singleton] using Finset.mem_image_of_mem o m
  have ij : i≠j := fun h => (by subst j; simp [steps] at two)
  have neighbor := adjacent_of_face inF ((rim17 D hb).1.ne ij) (member iMem) (member jMem)
  have tip := DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Cut.ear_tip D hb neighbor two
  refine ⟨i,j,two,neighbor,tip,?_⟩
  intro s same
  have V : P.vertices s∈Q := (Finset.mem_filter.mp (show P.vertices s∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1)
    from P.vertex_set ▸ Finset.mem_image_of_mem _ (Finset.mem_univ s))).1
  have other : P.vertices s∉positiveOwners d := Finset.disjoint_left.mp A.nonowners V
  have edge := adjacent_of_face (P.outside s) (show P.supporter s≠P.vertices s from
    fun e => other (e ▸ P.genuine_owner s)) (by simp) (by simp)
  rw [same] at edge
  have owns (k : Slot) : o k∈positiveOwners d := (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
  rcases tip _ edge with e|e
  · exact other (e.symm ▸ owns i)
  · exact other (e.symm ▸ owns j)

/-- Twelve nonowners in the actual block and no owner-only face recover
the actual double- and single-owner rows for 9, 10, or 11 shell sides. The shell
vertices can have degree below six, and supporting owners can repeat. -/
theorem exterior_of_sizes (D : PhysicalDiagram d mark r) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (hn : n=29) (hb : (positiveOwners d).card=17) (hs : P.size=9 ∨ P.size=10 ∨ P.size=11)
    (full : Q=Finset.univ \ positiveOwners d) (h : ∀ f∈D.labels.1,¬f⊆positiveOwners d) :
    Nonempty (Exterior D Q hb P) := by
  obtain ⟨w,notO,paid,_⟩ := rim_thirds_of_no_owner_face D hb h
  let o := ownerAt D hb
  let A := onBlock D.labels.1 Q
  let B := Finset.univ.image (supportTri P)
  let C := Finset.univ.image (rimTriple D hb w)
  have iffQ (i : Fin n) : i∈Q ↔ i∉positiveOwners d := by simp [full]
  have vQ (j : Fin P.size) : P.vertices j∈Q := by
    have g : P.vertices j∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1) :=
      P.vertex_set ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
    exact (Finset.mem_filter.mp g).1
  have wQ (i) := (iffQ _).mpr (notO i)
  have oO (i) : o i∈positiveOwners d := (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have oQ (i) : o i∉Q := fun z => (iffQ _).mp z (oO i)
  have sQ (j) : P.supporter j∉Q := fun z => (iffQ _).mp z (P.genuine_owner j)
  have filterS (j) : (supportTri P j).filter (·∈Q)={P.vertices j,P.vertices (finRotate P.size j)} := by
    simp [supportTri,Finset.filter_insert,Finset.filter_singleton,vQ,sQ]
  have filterR (i) : (rimTriple D hb w i).filter (·∈Q)={w i} := by
    change ({w i,o i,o (nextOwner i)}:Finset (Fin n)).filter _=_
    simp [Finset.filter_insert,Finset.filter_singleton,wQ,oQ]
  have filterO (i) : (rimTriple D hb w i).filter (·∈positiveOwners d)={o i,o (nextOwner i)} := by
    change ({w i,o i,o (nextOwner i)}:Finset (Fin n)).filter _=_
    simp only [Finset.filter_insert, Finset.filter_singleton, ite_eq_right (notO i),
      ite_eq_left (oO i), ite_eq_left (oO (nextOwner i))]
  have pair (j : Fin P.size) : P.vertices j≠P.vertices (finRotate P.size j) := by
    apply P.vertices.injective.ne
    have au {k : ℕ} (hk : k=9 ∨ k=10 ∨ k=11) : ∀ j : Fin k,j≠finRotate k j := by
      rcases hk with rfl|rfl|rfl <;> decide
    exact au hs j
  have bj : Function.Injective (supportTri P) := by
    intro j k eq
    apply cycle_id hs
    apply Finset.image_injective P.vertices.injective
    have f := congrArg (fun t : Finset (Fin n) => t.filter (·∈Q)) eq
    simpa only [filterS,Finset.image_insert,Finset.image_singleton] using f
  have ci : Function.Injective (rimTriple D hb w) := by
    intro i j eq
    apply rim_id
    apply Finset.image_injective (rim17 D hb).1
    have f := congrArg (fun t : Finset (Fin n) => t.filter (·∈positiveOwners d)) eq
    simpa only [filterO,Finset.image_insert,Finset.image_singleton,o] using f
  have AB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro f fa fb
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp fb
    exact sQ j ((Finset.mem_filter.mp fa).2 (by simp [supportTri]))
  have AC : Disjoint A C := by
    apply Finset.disjoint_left.mpr
    intro f fa fc
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp fc
    exact oQ i ((Finset.mem_filter.mp fa).2 (by simp [o,rimTriple]))
  have BC : Disjoint B C := by
    apply Finset.disjoint_left.mpr
    intro f fb fc
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp fb
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp fc
    have size := congrArg (fun t : Finset (Fin n) => (t.filter (·∈Q)).card) eq
    change ((rimTriple D hb w i).filter (·∈Q)).card = ((supportTri P j).filter (·∈Q)).card at size
    rw [filterR, filterS, Finset.card_singleton, Finset.card_pair (pair j)] at size
    omega
  have source : A∪B∪C=D.labels.1 := by
    apply Finset.eq_of_subset_of_card_le
    · intro f hf
      rcases Finset.mem_union.mp hf with l|r
      · rcases Finset.mem_union.mp l with a|b
        · exact (Finset.mem_filter.mp a).1
        · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp b; exact P.outside j
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp r; exact paid i
    · have dis : Disjoint (A∪B) C := Finset.disjoint_union_left.mpr ⟨AC,BC⟩
      have b : B.card=P.size := by
        dsimp only [B]
        rw [Finset.card_image_of_injective _ bj,Finset.card_univ,Fintype.card_fin]
      have c : C.card=17 := by
        dsimp only [C]
        rw [Finset.card_image_of_injective _ ci,Finset.card_univ,Fintype.card_fin]
      have split := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (positiveOwners d))
      rw [←full,hb,Finset.card_univ,Fintype.card_fin] at split
      have inside := P.face_count
      change A.card+P.size+2=2*Q.card at inside
      have T := D.incidences.recurs.face_count
      rw [Finset.card_union_of_disjoint dis,Finset.card_union_of_disjoint AB,b,c]
      omega
  have allF (f) : f∈D.labels.1 ↔ f∈A ∨ (∃ j,f=supportTri P j) ∨ ∃ i,f=rimTriple D hb w i := by
    refine (Iff.of_eq (congrArg (fun faces : FaceSet n => f ∈ faces) source.symm)).trans ?_
    simp only [Finset.mem_union,B,C,Finset.mem_image,Finset.mem_univ,true_and,or_assoc]
    constructor <;> rintro (q|⟨j,e⟩|⟨j,e⟩)
    all_goals first | exact Or.inl q | exact Or.inr (Or.inl ⟨j,e.symm⟩) | exact Or.inr (Or.inr ⟨j,e.symm⟩)
  have disk (i : Slot) : w i∈Finset.univ.image P.vertices := by
    rw [P.vertex_set]
    refine Finset.mem_filter.mpr ⟨wQ i,o i,oO i,?_⟩
    exact mem_neighbors.mp (adjacent_of_face (paid i) (fun e => notO i (e.symm ▸ oO i))
      (by simp [rimTriple]) (by simp [rimTriple,o]))
  refine ⟨⟨w,disk,paid,allF,?_⟩⟩
  intro e edge sub
  obtain ⟨f,mem,withE⟩ := Finset.mem_biUnion.mp edge
  obtain ⟨ef,sz⟩ := Finset.mem_powersetCard.mp withE
  have inO : e⊆f.filter (·∈positiveOwners d) := fun a ha => Finset.mem_filter.mpr ⟨ef ha,sub ha⟩
  rcases (allF f).mp mem with core|⟨j,rfl⟩|⟨i,rfl⟩
  · obtain ⟨x,xe⟩ := Finset.card_pos.mp (by omega : 0<e.card)
    exact ((iffQ _).mp ((Finset.mem_filter.mp core).2 (ef xe)) (sub xe)).elim
  · have view : (supportTri P j).filter (·∈positiveOwners d)={P.supporter j} := by
      have vnot (a : Fin P.size) : P.vertices a ∉ positiveOwners d := (iffQ _).mp (vQ a)
      simp only [supportTri, Finset.filter_insert, Finset.filter_singleton,
        ite_eq_right (vnot j), ite_eq_right (vnot (finRotate P.size j)), ite_eq_left (P.genuine_owner j)]
    rw [view] at inO
    have num := Finset.card_le_card inO
    simp [sz] at num
  · rw [filterO] at inO
    have eq := Finset.eq_of_subset_of_card_le inO (by rw [sz]; exact Finset.card_le_two)
    rw [eq]; exact rim_edge D hb i

theorem exterior (D : PhysicalDiagram d mark r) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (hn : n=29) (hb : (positiveOwners d).card=17) (hs : P.size=9)
    (full : Q=Finset.univ \ positiveOwners d) (h : ∀ f∈D.labels.1,¬f⊆positiveOwners d) :
    Nonempty (Exterior D Q hb P) :=
  exterior_of_sizes D P hn hb (Or.inl hs) full h

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf
