module

public import DiskCovering.N29.Lower.B16.ChordBudget
public import DiskCovering.N29.Lower.Residual.ChordTip

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (side)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open Residual.Bridge.Receiver.BridgeLeaf (steps linkFaces)
open scoped Classical BigOperators
noncomputable section
/-- A two-index OO chord really cuts a degree-two original owner. Its
tip pays no shell face; no cap decomposition is assumed. -/
theorem ear_tip {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=16) {i j : Slot}
    (edge : ownerAt D hb j∈neighbors D.labels.1 (ownerAt D hb i)) (two : steps i j=2) :
    ∀ u∈neighbors D.labels.1 (ownerAt D hb (i+1)),u=ownerAt D hb i ∨ u=ownerAt D hb j := by
  let o := ownerAt D hb
  let t : Slot := i+1
  obtain ⟨oi,_,R⟩ := rim16 D hb
  have shift := (by decide : ∀ i j : Slot,steps i j=2 → nextOwner (i+1)=j ∧
    prevOwner (i+1)=i ∧ i≠i+1 ∧ i+1≠j ∧ i≠j) i j two
  obtain ⟨fwd,bwd,ai,bi,ab⟩ := shift
  have rim (k : Slot) : (o k,o (nextOwner k))∈D.labels.2 := R.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have side (k : Slot) : o (nextOwner k)∈neighbors D.labels.1 (o k) := mem_neighbors.mpr
    ((D.incidences.recurs.filled_labels (by omega)).rim_subset (Finset.mem_image_of_mem _ (rim k)))
  obtain ⟨xs,nd,_,head,tail,complete,faces⟩ := Residual.Bridge.Receiver.BridgeLeaf.original_owner_link_at D o nextOwner prevOwner (by decide) rim t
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
  have list := Residual.Receiver.BridgeLeaf.Cut.closed_tip xs nd head tail ij.symm pair
  intro u hu
  have inL := (complete u).mpr hu
  simpa [list,or_comm] using inL

end
end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut
