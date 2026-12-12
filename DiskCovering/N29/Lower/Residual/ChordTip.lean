module

public import DiskCovering.N29.Lower.Residual.ChordBudget

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Cut
open Bridge.Receiver.BridgeLeaf (Slot linkFaces nextOwner original_owner_link ownerAt prevOwner rim17 steps)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open scoped Classical
noncomputable section

theorem zip_members {α : Type*} {p : α×α} (a b : List α) (h : p∈a.zip b) :
    p.1∈a ∧ p.2∈b := by
  induction a generalizing b with
  | nil => simp at h
  | cons u a ih =>
    cases b with
    | nil => simp at h
    | cons v b =>
      rcases List.mem_cons.mp h with e|tail
      · rw [e]; simp
      · exact ⟨List.mem_cons_of_mem _ (ih b tail).1,List.mem_cons_of_mem _ (ih b tail).2⟩

theorem last_mem {α : Type*} (xs : List α) (b : α) (h : xs.getLast?=some b) : b∈xs := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    cases xs with
    | nil => simpa using (by simpa using h : a=b).symm
    | cons c xs => exact List.mem_cons_of_mem a (ih (by simpa using h))

theorem closed_tip {α : Type*} {p q : α} (xs : List α) (nd : xs.Nodup)
    (head : xs.head?=some p) (tail : xs.getLast?=some q) (ne : p≠q)
    (joint : (p,q)∈xs.zip xs.tail ∨ (q,p)∈xs.zip xs.tail) : xs=[p,q] := by
  cases xs with
  | nil => simp at head
  | cons a xs =>
    have ap : a=p := by simpa using head
    subst a
    cases xs with
    | nil => simp at joint
    | cons c xs =>
      obtain ⟨pn,cn⟩ := List.nodup_cons.mp nd
      have next : c=q := by
        rcases joint with h|h
        · rcases List.mem_cons.mp h with pair|inside
          · exact (congrArg Prod.snd pair).symm
          · exact (pn (zip_members _ _ inside).1).elim
        · rcases List.mem_cons.mp h with pair|inside
          · exact (ne (congrArg Prod.fst pair).symm).elim
          · exact (pn (List.mem_cons_of_mem c (zip_members _ _ inside).2)).elim
      subst c
      cases xs with
      | nil => rfl
      | cons c l =>
        exact ((List.nodup_cons.mp cn).1 (last_mem (c::l) q (by simpa using tail))).elim

/-- A two-index OO chord really cuts a degree-two original owner. Its
tip pays no shell face; no cap decomposition is assumed. -/
theorem ear_tip {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) {i j : Slot}
    (edge : ownerAt D hb j∈neighbors D.labels.1 (ownerAt D hb i)) (two : steps i j=2) :
    ∀ u∈neighbors D.labels.1 (ownerAt D hb (i+1)),u=ownerAt D hb i ∨ u=ownerAt D hb j := by
  let o := ownerAt D hb
  let t : Slot := i+1
  obtain ⟨oi,_,R⟩ := rim17 D hb
  have shift := (by decide : ∀ i j : Slot,steps i j=2 → nextOwner (i+1)=j ∧
    prevOwner (i+1)=i ∧ i≠i+1 ∧ i+1≠j ∧ i≠j) i j two
  obtain ⟨fwd,bwd,ai,bi,ab⟩ := shift
  have rim (k : Slot) : (o k,o (nextOwner k))∈D.labels.2 := R.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have side (k : Slot) : o (nextOwner k)∈neighbors D.labels.1 (o k) := mem_neighbors.mpr
    ((D.incidences.recurs.filled_labels (by omega)).rim_subset (Finset.mem_image_of_mem _ (rim k)))
  obtain ⟨xs,nd,_,head,tail,complete,faces⟩ := original_owner_link D o rim t
  change xs.head?=some (o (nextOwner (i+1))) at head
  change xs.getLast?=some (o (prevOwner (i+1))) at tail
  rw [fwd] at head; rw [bwd] at tail
  have rt : o j∈neighbors D.labels.1 (o t) := by simpa [t,fwd] using side t
  have tface := original_three D (side i) rt (neighbor_symm edge)
  let f : Finset (Fin n) := {o i,o t,o j}
  have mem : f∈linkFaces (o t) xs := faces ▸ Finset.mem_filter.mpr ⟨tface,by simp [f]⟩
  obtain ⟨⟨u,v⟩,uv,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
  have left : o i∈({o t,u,v}:Finset (Fin n)) := eq.symm ▸ (by simp [f] : o i∈f)
  have right : o j∈({o t,u,v}:Finset (Fin n)) := eq.symm ▸ (by simp [f] : o j∈f)
  have it : o i≠o t := oi.ne ai
  have jt : o j≠o t := oi.ne bi.symm
  have ij : o i≠o j := oi.ne ab
  simp only [Finset.mem_insert,Finset.mem_singleton,it,jt,false_or] at left right
  have pair : (o j,o i)∈xs.zip xs.tail ∨ (o i,o j)∈xs.zip xs.tail := by
    rcases left with l|l <;> rcases right with r|r
    · exact (ij (l.trans r.symm)).elim
    · exact Or.inr (by simpa [←l,←r] using uv)
    · exact Or.inl (by simpa [←l,←r] using uv)
    · exact (ij (l.trans r.symm)).elim
  have list := closed_tip xs nd head tail ij.symm pair
  intro u hu
  have inL := (complete u).mpr hu
  simpa [list,or_comm] using inL

end
end DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Cut
