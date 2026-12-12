module

public import DiskCovering.N29.Lower.Residual.Twelve.Energy
meta import DiskCovering.N29.Lower.Residual.Twelve.Energy

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf
open DiskCovering.N29.Lower.Residual.Receiver (deep shell)
open Bridge.Receiver.BridgeLeaf (Slot ownerAt)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Residual.Receiver00
open scoped BigOperators Classical Fin.NatCast
noncomputable section

def rotateWord (g : Fin 9→ℕ) (c j : Fin 9) := g (c+j)
def «prefix» (g : Fin 9→ℕ) (j : Fin 9) : Slot := (before g j.val:Slot)

private theorem val_cast (j : Fin 9) : (j.val:Fin 9)=j :=
  Fin.ofNat_val_eq_self j

theorem prefix_step (g : Fin 9→ℕ) (mass : ∑ j,g j=17) (j : Fin 9) :
    «prefix» g (j+1)=«prefix» g j+(g j:Slot) := by
  have up : (before g (j.val+1):Slot)=«prefix» g j+(g j:Slot) := by
    simp [«prefix»,before,Finset.sum_range_succ]
  by_cases last : j.val=8
  · have full : before g 9=17 := by
      unfold before
      rw [←Fin.sum_univ_eq_sum_range (fun t : ℕ => g (t:Fin 9)) 9]
      simpa only [val_cast] using mass
    have next := (by decide : ∀ j : Fin 9,j.val=8 → j+1=0) j last
    rw [←up,last,next,show 8+1=9 by decide,full]
    norm_num [«prefix»,before]
  · have next := (by decide : ∀ j : Fin 9,j.val≠8 → (j+1).val=j.val+1) j last
    simpa only [«prefix»,next] using up

private theorem rotate_mass (g : Fin 9→ℕ) (c : Fin 9) : (∑ j,rotateWord g c j)=∑ j,g j := by
  exact Equiv.sum_comp (Equiv.addLeft c) g

private theorem rotate_prefix (g : Fin 9→ℕ) (mass : ∑ j,g j=17) (c j : Fin 9) :
    «prefix» g c+«prefix» (rotateWord g c) j=«prefix» g (c+j) := by
  have total := (rotate_mass g c).trans mass
  induction j using Fin.induction with
  | zero => simp [«prefix»,before]
  | succ j ih =>
    have next := (by decide : ∀ j : Fin 8,j.castSucc+1=j.succ) j
    rw [←next,prefix_step _ total,←add_assoc,ih,←add_assoc,prefix_step _ mass]
    rfl

def centerSide (j : Fin 9) (i : Slot) : Finset (Fin 29) := {DiskCovering.N29.Lower.Residual.Receiver.shell j,ownerSlot i,ownerSlot (i+1)}
def centerEdge (j : Fin 9) (i : Slot) : Finset (Fin 29) := {DiskCovering.N29.Lower.Residual.Receiver.shell j,DiskCovering.N29.Lower.Residual.Receiver.shell (j+1),ownerSlot i}

/-- Same three source row families and the same node labels as
`marked_shell_words.faces` before sorting the 39 triples. -/
def sourceGraph (g : Fin 9→ℕ) : FaceSet 29 :=
  DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk.fixedCore ∪ ((Finset.univ.image (fun j : Fin 9 => centerEdge j («prefix» g j+(g j:Slot)))) ∪
    (Finset.univ.biUnion (fun j : Fin 9 => (Finset.univ.filter (fun t : Slot => t.val<g j)).image
      (fun t => centerSide j («prefix» g j+t)))))

private theorem fixed : ∀ f s,DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk.fixedCore.image (fun a => a.image (EnergyRow.move f 0 s))=DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk.fixedCore := by native_decide
private theorem side_id : ∀ (f : Bool) (p j : Fin 9) (s i : Slot),
    (centerSide j i).image (EnergyRow.move f 0 s)=
    (rimSide (shellIndex f (shellIndex f p+j)) (s+i)).image (toRegular p) := by native_decide
private theorem edge_id : ∀ (f : Bool) (p j : Fin 9) (s i : Slot),
    (centerEdge j i).image (EnergyRow.move f 0 s)=
    (shellEdge (edgeIndex f (shellIndex f p+j)) (s+i)).image (toRegular p) := by native_decide

/-- Align shell zero with the actual three-deep port, carrying the full
word through its cyclic prefix, including zero fans and the wrapping
handover. The original boundary order is always preserved. -/
theorem source_to_graph (g : Fin 9→ℕ) (mass : ∑ i,g i=17) (p : Fin 9) (f : Bool) (s : Slot) :
    let c := shellIndex f p
    let o := s+«prefix» g c
    ∀ a∈sourceGraph (rotateWord g c),a.image (EnergyRow.move f 0 o)∈markedFaces p g f s := by
  let c := shellIndex f p
  let o := s+«prefix» g c
  let u := rotateWord g c
  dsimp only
  intro a ha
  have id (j : Fin 9) : o+«prefix» u j=s+«prefix» g (c+j) := by
    dsimp only [o,u]; rw [add_assoc,rotate_prefix _ mass]
  have step (j : Fin 9) : (before g (j.val+1):Slot)=«prefix» g j+(g j:Slot) := by
    simp [before,«prefix»,Finset.sum_range_succ]
  rcases Finset.mem_union.mp ha with deep|extra
  · exact Finset.mem_union_left _ ((fixed f o) ▸ Finset.mem_image_of_mem _ deep)
  rcases Finset.mem_union.mp extra with edge|side
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp edge
    have pos : o+(«prefix» u j+(u j:Slot))=s+(before g ((c+j).val+1):Slot) := by
      rw [←add_assoc,id,step,←add_assoc]
      rfl
    rw [edge_id,pos]
    apply Finset.mem_union_right
    apply Finset.mem_image_of_mem
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (c+j)))
  · obtain ⟨j,_,row⟩ := Finset.mem_biUnion.mp side
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp row
    have pos : o+(«prefix» u j+t)=s+«prefix» g (c+j)+t := by rw [←add_assoc,id]
    rw [side_id,pos]
    apply Finset.mem_union_right
    apply Finset.mem_image_of_mem
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c+j,Finset.mem_univ _,
      Finset.mem_image_of_mem _ ht⟩)

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {hs : P.size=9}
variable {W : Worded D Q hb P hs}

def Regular.sourceWord (C : Regular W) := rotateWord W.word.g (shellIndex W.word.flip C.phase)

/-- No labeling or selected table is a hypothesis. Every actual regular
mother gives its source word and all the correspondingly labeled true
faces, with original rather than independently chosen handovers. -/
theorem Regular.source_realization (C : Regular W) :
    (∑ j,C.sourceWord j)=17 ∧ (∀ j,C.sourceWord j≤5) ∧
    (Finset.univ.filter (fun j => C.sourceWord j=0)).card≤1 ∧
    ∃ l : Fin 29 ↪ Fin n,∃ shift : Slot,(∀ i,l (ownerSlot i)=ownerAt D hb (shift+i)) ∧
      ∀ a∈sourceGraph C.sourceWord,a.image l∈D.labels.1 := by
  let c := shellIndex W.word.flip C.phase
  let o := W.word.start+«prefix» W.word.g c
  let v := EnergyRow.move W.word.flip 0 o
  let l : Fin 29 ↪ Fin n := ⟨C.label ∘ v,C.label.injective.comp (EnergyRow.move_inj _ _ _)⟩
  have zero : (Finset.univ.filter (fun j => C.sourceWord j=0)).image (fun j => c+j) ⊆
      Finset.univ.filter (fun j => W.word.g j=0) := by
    intro j mem
    obtain ⟨k,h,rfl⟩ := Finset.mem_image.mp mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩
  have cnt := Finset.card_le_card zero
  rw [Finset.card_image_of_injective _ (fun a b (eq : c+a=c+b) => add_left_cancel eq)] at cnt
  refine ⟨(rotate_mass _ c).trans W.word.mass,fun j => W.word.cap _,cnt.trans W.word.zeroes,l,o,?_,?_⟩
  · intro i
    change C.label (EnergyRow.move W.word.flip 0 o (ownerSlot i))=_
    rw [EnergyRow.move_owner,C.rim]
  · intro a ha
    rw [←C.actual]
    refine Finset.mem_image.mpr ⟨_,source_to_graph W.word.g W.word.mass C.phase W.word.flip W.word.start a ha,?_⟩
    rw [Finset.image_image]
    rfl

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf
