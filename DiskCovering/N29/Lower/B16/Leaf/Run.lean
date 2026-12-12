module

public import DiskCovering.N29.Lower.B16.Leaf.Rows
meta import DiskCovering.N29.Lower.B16.Leaf.Rows

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch positiveOwners rimEdges)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen (ownerAt)
open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut (Slot nextOwner prevOwner rim16 knot two_rods)
open Residual.Bridge.Receiver.BridgeLeaf (steps rest site_cases sideFaces NoChord linkFaces supportTri only_shell_support parent_faces three_owners_two_sides original_owner_link_at)
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

def closePair (i j : Slot) : Prop := steps i j≤5 ∨ steps j i≤5
instance (i j : Slot) : Decidable (closePair i j) := by unfold closePair;infer_instance
def ownerSlots (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=16) (x : Fin n) :=
  Finset.univ.filter (fun i : Slot => ownerAt D hb i∈neighbors D.labels.1 x)

private theorem two_handoffs (hb : (positiveOwners d).card=16) {x : Fin n} {i a : Slot}
    (h : i∈ownerSlots D hb x) (offset : i=a ∨ i+1=a) : Residual.Bridge.Receiver.BridgeLeaf.reaches D x (finCongr hb.symm a) := by
  have N := (Finset.mem_filter.mp h).2
  rcases offset with rfl | rfl
  · exact Or.inl N
  · refine Or.inr ⟨finCongr hb.symm i,?_,N⟩
    apply Fin.ext
    change (i.val+1)%(positiveOwners d).card=(i+1).val
    rw [hb]
    rfl

theorem compatible_owners (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=16)
    (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) (x : Fin n)
    {i j : Slot} (hi : i∈ownerSlots D hb x) (hj : j∈ownerSlots D hb x) : closePair i j := by
  by_contra bad
  obtain ⟨a,b,p,q,wrong⟩ := (by native_decide : ∀ i j : Slot,¬closePair i j →
    ∃ a b : Slot,(i=a ∨ i+1=a) ∧ (j=b ∨ j+1=b) ∧ DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.forbidden false a b) i j bad
  exact DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.window M hu hb false (x:=x) (y:=x) rfl (two_handoffs hb hi p) (two_handoffs hb hj q) wrong
theorem original_image (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=16) (x : Fin n) :
    (ownerSlots D hb x).image (ownerAt D hb)=(positiveOwners d).filter (fun j => j∈neighbors D.labels.1 x) := by
  ext j
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨D.listed.2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _),
      (Finset.mem_filter.mp hi).2⟩
  · intro h
    obtain ⟨jo,near⟩ := Finset.mem_filter.mp h
    rw [←D.listed.2.1] at jo
    obtain ⟨k,_,eq⟩ := Finset.mem_image.mp jo
    let i := (finCongr hb.symm).symm k
    have actual : ownerAt D hb i=j := (congrArg D.owner ((finCongr hb.symm).apply_symm_apply k)).trans eq
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,actual.symm ▸ near⟩,actual⟩

private def signedStep (a i : Slot) : ℤ :=
  if steps a i≤5 then (steps a i : ℤ) else (steps a i : ℤ)-16

private theorem short_cluster : ∀ a i j : Slot,closePair a i → closePair a j →
    closePair i j → signedStep a i≤signedStep a j → steps i j≤5 := by native_decide

/-- All true owner neighbors of a single site lie on one directed
six-slot interval of the original owner cycle. -/
theorem six_consecutive (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=16)
    (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) (x : Fin n) :
    ∃ a : Slot,∀ j∈ownerSlots D hb x,steps a j≤5 := by
  let s := ownerSlots D hb x
  by_cases hit : s.Nonempty
  · obtain ⟨p,hp⟩ := hit
    obtain ⟨a,ha,least⟩ := s.exists_min_image (signedStep p) ⟨p,hp⟩
    have ok (i) (hi : i∈s) (j) (hj : j∈s) :=
      compatible_owners D hb M hu x hi hj
    exact ⟨a,fun j hj => short_cluster p a j (ok p hp a ha) (ok p hp j hj) (ok a ha j hj) (least j hj)⟩
  · exact ⟨0,fun j hj => False.elim (hit ⟨j,hj⟩)⟩

def innerPairs (s : Finset Slot) := s.filter (fun i => nextOwner i∈s)
def window (a : Slot) (m : ℕ) := Finset.univ.filter (fun j : Slot => steps a j≤m)
private def code (a : Slot) (s : Finset (Fin 6)) :=
  s.image (fun j : Fin 6 => a+(⟨j.val,by have := j.isLt; omega⟩ : Slot))

private theorem localized : ∀ i j : Slot,steps i j≤5 → ∃ k : Fin 6,i+(⟨k.val,by omega⟩:Slot)=j := by native_decide
private theorem packed : ∀ a : Slot,∀ s : Finset (Fin 6),
    let z := code a s
    3≤z.card → z.card≤(innerPairs z).card+1 →
      ∃ j : Slot,∃ m : Fin 6,2≤m.val ∧ z=window j m.val := by native_decide

private theorem consecutive (s : Finset Slot) (hs : 3≤s.card) (he : s.card≤(innerPairs s).card+1)
    (a : Slot) (ha : ∀ j∈s,steps a j≤5) : ∃ j : Slot,∃ m : Fin 6,2≤m.val ∧ s=window j m.val := by
  let t : Finset (Fin 6) := Finset.univ.filter (fun k : Fin 6 => a+(⟨k.val,by omega⟩:Slot)∈s)
  have eq : code a t=s := by
    ext j
    constructor
    · intro h
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hk).2
    · intro h
      obtain ⟨k,hk⟩ := localized a j (ha j h)
      exact Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk.symm ▸ h⟩,hk⟩
  have row := packed a t
  dsimp only at row
  rw [eq] at row
  exact row hs he

variable {hb : (positiveOwners d).card=16}

/-- The unique external leaf is paid by a single physical consecutive
fan of two through five actual SOO steps. Its complete original owner
neighbor set has precisely the two endpoint owners and all intermediates.
Both endpoint labels and the start index are derived in the original
owner orientation. -/
theorem leaf_owner_run (A : Autonomous d mark r D.labels Q)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) {x : Fin n}
    (alone : rest (positiveOwners d) Q={x}) (H : NoChord D) (Z : OuterRows D Q hb P x)
    (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) :
    ∃ j : Slot,∃ m : Fin 6,2≤m.val ∧ ownerSlots D hb x=window j m.val ∧
      ∀ i,Z.w i=x ↔ i∈innerPairs (window j m.val) := by
  let O := positiveOwners d
  let o := ownerAt D hb
  let N := neighbors D.labels.1 x
  let s := ownerSlots D hb x
  let V := O.filter (fun k => k∈N)
  let side := sideFaces D.labels.1 O x
  have xr : x∈rest O Q := alone.symm ▸ Finset.mem_singleton_self x
  have xO : x∉O := fun h => (Finset.mem_sdiff.mp xr).2 (Finset.mem_union_right _ h)
  have own (i : Slot) : o i∈O := by
    have mem := Finset.mem_image_of_mem (ownerAt D hb) (Finset.mem_univ i)
    rw [(rim16 D hb).2.1] at mem
    exact mem
  have xne (i : Slot) : x≠o i := fun e => xO (e.symm ▸ own i)
  have yx : Z.y∈Q.filter (fun j => j∈N) := Z.parent.symm ▸ Finset.mem_singleton_self _
  obtain ⟨yq,yn⟩ := Finset.mem_filter.mp yx
  have vy : Z.y∉V := fun h => Finset.disjoint_left.mp A.nonowners yq (Finset.mem_filter.mp h).1
  have whole : N=insert Z.y V := by
    ext k
    constructor
    · intro kn
      rcases site_cases x alone k with kq|ko|rfl
      · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp
          (Z.parent ▸ (Finset.mem_filter.mpr ⟨kq,kn⟩ : k∈Q.filter (fun j => j∈N)))))
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ko,kn⟩)
      · exact (not_self _ _ kn).elim
    · intro hm
      rcases Finset.mem_insert.mp hm with rfl|hv
      · exact yn
      · exact (Finset.mem_filter.mp hv).2
  have count : V.card=s.card := by
    change ((positiveOwners d).filter _).card=_
    rw [←original_image D hb x,Finset.card_image_of_injective _ (rim16 D hb).1]
  have degree : N.card=s.card+1 := by rw [whole,Finset.card_insert_of_notMem vy,count]
  have sz := (three_owners_two_sides A alone).1
  change 3≤V.card at sz
  have sideSize := (parent_faces A alone Z.parent).2.1
  change side.card+2=N.card at sideSize
  have check (i : Slot) : Z.w i=x ↔ i∈innerPairs s := by
    have ne : o i ≠ o (nextOwner i) := (rim16 D hb).1.ne ((by decide : ∀ i : Slot,i≠nextOwner i) i)
    have real' := Z.actual i
    change ({Z.w i,o i,o (nextOwner i)}:Finset (Fin n))∈D.labels.1 at real'
    constructor
    · intro eq
      rw [eq] at real'
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
      · change o i ∈ N
        exact adjacent_of_face real' (xne i) (by simp) (by simp)
      · change o (nextOwner i) ∈ N
        exact adjacent_of_face real' (xne (nextOwner i)) (by simp) (by simp)
    · intro h
      obtain ⟨hs,ht⟩ := Finset.mem_filter.mp h
      have next : o (nextOwner i)∈neighbors D.labels.1 (o i) :=
        adjacent_of_face real' ne (by simp) (by simp)
      have tri := original_three D (Finset.mem_filter.mp hs).2 next
        (neighbor_symm (Finset.mem_filter.mp ht).2)
      have toFirst : ownerAt D hb i ∈ ({x,o i,o (nextOwner i)}:Finset (Fin n)) := by
        change o i ∈ _
        simp
      have toSecond : ownerAt D hb (nextOwner i) ∈ ({x,o i,o (nextOwner i)}:Finset (Fin n)) := by
        change o (nextOwner i) ∈ _
        simp
      have eq := Z.rim_unique i _ tri toFirst toSecond
      have xx : x∈rimTriple D hb Z.w i := eq ▸ (by simp : x∈({x,o i,o (nextOwner i)}:Finset (Fin n)))
      change x∈({Z.w i,o i,o (nextOwner i)}:Finset (Fin n)) at xx
      rcases Finset.mem_insert.mp xx with hit|fail
      · exact hit.symm
      · simp [xne] at fail
  have sub : side ⊆ (innerPairs s).image (rimTriple D hb Z.w) := by
    intro f hf
    obtain ⟨tr,xf,other⟩ := Finset.mem_filter.mp hf
    have three := (D.incidences.faces f tr).1
    have two : (f.erase x).card=2 := by rw [Finset.card_erase_of_mem xf,three]
    obtain ⟨p,t,pt,ep⟩ := Finset.card_eq_two.mp two
    have pm : p∈f.erase x := ep.symm ▸ (by simp : p∈({p,t}:Finset (Fin n)))
    have tm : t∈f.erase x := ep.symm ▸ (by simp : t∈({p,t}:Finset (Fin n)))
    have pf := (Finset.mem_erase.mp pm).2
    have tf := (Finset.mem_erase.mp tm).2
    have edge := H _ (mem_neighbors.mp (adjacent_of_face tr pt pf tf))
      (Finset.insert_subset_iff.mpr ⟨other pm,Finset.singleton_subset_iff.mpr (other tm)⟩)
    rw [(rim16 D hb).2.2,rimEdges,Finset.image_image] at edge
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp edge
    change ({o i,o (nextOwner i)}:Finset (Fin n))={p,t} at e
    have inc : ({o i,o (nextOwner i)}:Finset (Fin n))⊆f := by rw [e]; simp [Finset.insert_subset_iff,pf,tf]
    have toFirst : ownerAt D hb i ∈ f := inc (Finset.mem_insert_self _ _)
    have toSecond : ownerAt D hb (nextOwner i) ∈ f := inc (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self _))
    have eq := Z.rim_unique i f tr toFirst toSecond
    have xx := eq ▸ xf
    change x∈({Z.w i,o i,o (nextOwner i)}:Finset (Fin n)) at xx
    have wi : Z.w i=x := by
      rcases Finset.mem_insert.mp xx with hit|fail
      · exact hit.symm
      · simp [xne] at fail
    exact Finset.mem_image.mpr ⟨i,(check i).mp wi,eq.symm⟩
  have pairs := (Finset.card_le_card sub).trans Finset.card_image_le
  obtain ⟨a,cover⟩ := six_consecutive D hb M hu x
  obtain ⟨j,m,hm,eq⟩ := consecutive s (by omega) (by omega) a cover
  exact ⟨j,m,hm,eq,fun i => eq ▸ check i⟩

end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf
