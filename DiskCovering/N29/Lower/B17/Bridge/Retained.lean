module

public import DiskCovering.N29.Lower.B17.Bridge.Clip

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear K10.Classification.SeventeenTen.BridgeChain
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}

/-- The directed leaf bases are actual edges of the same clipped owner cycle.
The start of a skipped base has its original OOO face. No endpoint of a
leaf edge can be the isolated tip of another ear. -/
theorem leaf_indices (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    {z : Fin n} (zo : z∉positiveOwners d) {a : Slot} {t : Fin 6} (_small : t.val≤3)
    (_fit : Fits (ownerSlots D hb z) a t)
    (actual : sideFaces D.labels.1 (positiveOwners d) z=(sides (ownerSlots D hb z)).image (siteFace D hb z)) :
    let S := origins D hb
    let L := links (ownerSlots D hb z)
    ∀ l∈L,l.1∈K11.Classification.SeventeenEleven.Ear.Many.kept S ∧ l.2=K11.Classification.SeventeenEleven.Ear.Many.next S l.1 := by
  let o := ownerAt D hb
  let s := ownerSlots D hb z
  let S := origins D hb
  have own (i : Slot) : o i∈positiveOwners d := (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have neq (i : Slot) : o i≠z := fun e => zo (e ▸ own i)
  have live {i : Slot} (edge : z∈neighbors D.labels.1 (o i)) : i∈K11.Classification.SeventeenEleven.Ear.Many.kept S := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    intro gone
    obtain ⟨j,sj,rfl⟩ := Finset.mem_image.mp gone
    rcases isolated_tip D sj z edge with e|e <;> exact neq _ e.symm
  have fill := D.incidences.recurs.filled_labels (by omega : 2≤(positiveOwners d).card)
  have near (k : Slot) : o (tip k)∈neighbors D.labels.1 (o k) := mem_neighbors.mpr (fill.rim_subset (rim_edge D hb k))
  change ∀ l∈links s, l.1∈K11.Classification.SeventeenEleven.Ear.Many.kept S ∧ l.2=K11.Classification.SeventeenEleven.Ear.Many.next S l.1
  intro l lm
  have eq : siteFace D hb z (pair l)={o l.1,o l.2,z} := by
    simp only [siteFace,pair,Finset.image_insert,Finset.image_singleton,o]
    ext j
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  have index : pair l∈sides s := (Finset.mem_filter.mp lm).2.1
  have side : siteFace D hb z (pair l)∈sideFaces D.labels.1 (positiveOwners d) z :=
    actual.symm ▸ Finset.mem_image_of_mem _ index
  have hf := (Finset.mem_filter.mp side).1
  rw [eq] at hf
  have v := live (adjacent_of_face hf (neq l.1) (by simp) (by simp))
  have w := live (adjacent_of_face hf (neq l.2) (by simp) (by simp))
  refine ⟨v,?_⟩
  rcases (Finset.mem_filter.mp lm).2.2 with single|jump
  · have h : l.2=tip l.1 := single
    have no : l.1∉S := fun j => (Finset.mem_sdiff.mp w).2 (h.symm ▸ Finset.mem_image_of_mem tip j)
    simpa only [K11.Classification.SeventeenEleven.Ear.Many.next,ite_eq_right no] using h
  · have h : l.2=tip (tip l.1) := by simpa [dest,tip,nextOwner,show l.1+1+1=l.1+2 by abel] using jump
    have apart : o l.1≠o (tip (tip l.1)) := (rim17 D hb).1.ne ((by decide : ∀ i : Slot,i≠tip (tip i)) l.1)
    rw [h] at hf
    have ch := adjacent_of_face hf apart (by simp) (by simp)
    have ear := original_three D (near l.1) (near (tip l.1)) (neighbor_symm ch)
    have mem : l.1∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [triangle,start,o,tip] using ear⟩
    simpa only [K11.Classification.SeventeenEleven.Ear.Many.next,ite_eq_left mem,tip] using h

def free (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (z : Fin n) :=
  K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb) \ (links (ownerSlots D hb z)).image Prod.fst

theorem split_rim (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    {z : Fin n} (zo : z∉positiveOwners d) {a : Slot} {t : Fin 6} (small : t.val≤3)
    (fit : Fits (ownerSlots D hb z) a t)
    (actual : sideFaces D.labels.1 (positiveOwners d) z=(sides (ownerSlots D hb z)).image (siteFace D hb z))
    (v : Slot→Slot→ℝ) :
    let S := origins D hb
    (∑ i∈free D hb z,v i (K11.Classification.SeventeenEleven.Ear.Many.next S i))+(∑ l∈links (ownerSlots D hb z),v l.1 l.2)=
      ∑ i∈K11.Classification.SeventeenEleven.Ear.Many.kept S,v i (K11.Classification.SeventeenEleven.Ear.Many.next S i) := by
  let S := origins D hb
  let L := links (ownerSlots D hb z)
  have mark := leaf_indices D hb zo small fit actual
  have inj : Set.InjOn Prod.fst (↑L : Set Link) := by
    intro i im j jm same
    exact Prod.ext same ((mark i im).2.trans ((congrArg (K11.Classification.SeventeenEleven.Ear.Many.next S) same).trans (mark j jm).2.symm))
  have sub : L.image Prod.fst⊆K11.Classification.SeventeenEleven.Ear.Many.kept S := by
    intro i m;obtain ⟨l,lm,rfl⟩ := Finset.mem_image.mp m;exact (mark l lm).1
  have split := Finset.sum_sdiff (f:=fun i => v i (K11.Classification.SeventeenEleven.Ear.Many.next S i)) sub
  rw [Finset.sum_image inj] at split
  have turn : (∑ l∈L,v l.1 (K11.Classification.SeventeenEleven.Ear.Many.next S l.1))=∑ l∈L,v l.1 l.2 :=
    Finset.sum_congr rfl (fun l lm => congrArg (v l.1) (mark l lm).2.symm)
  rw [turn] at split;exact split

end
end DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner
