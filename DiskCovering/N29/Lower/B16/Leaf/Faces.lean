module

public import DiskCovering.N29.Lower.B16.Leaf.Ordinal

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen (ownerAt)
open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut (Slot nextOwner prevOwner rim16 knot two_rods)
open Residual.Bridge.Receiver.BridgeLeaf (steps rest site_cases sideFaces NoChord linkFaces supportTri only_shell_support parent_faces three_owners_two_sides original_owner_link_at)
open scoped Classical BigOperators Fin.NatCast
noncomputable section

def startAt (g : Run→ℕ) (i : Run) := ∑ j∈Finset.range i.val,g (j:Run)
def owner (T : Frame) (g : Run→ℕ) (i : Slot) := T.first-(g 0:Slot)+i

private theorem full_before (T : Frame) (L : LocalReplay T) {b : Bool} (R : Reading T L b) :
    before (word T L) 11=16 := by
  have e : ∀ j : Run,pos j.val=j+1 := by decide
  rw [before,←Fin.sum_univ_eq_sum_range (fun k : ℕ => word T L (pos k)) 11]
  simp only [e]
  exact (Equiv.sum_comp (Equiv.addRight (1:Run)) (word T L)).trans R.length

private theorem rebase (g : Run→ℕ) (total : before g 11=16) (m : Run) (u : Slot) :
    u-(g 0:Slot)+(startAt g (pos m.val):Slot)=u+(before g m.val:Slot) := by
  have wrap := congrArg (fun n : ℕ => (n:Slot)) total
  fin_cases m <;> norm_num [before,startAt,pos,Finset.sum_range_succ] at wrap ⊢ <;>
    push_cast at *
  all_goals first | (abel; done) | (
    have shifted := congrArg (fun x : Slot => u+(x-(g 0:Slot))) wrap
    convert shifted.symm using 1 <;> abel)

private theorem locate (T : Frame) (L : LocalReplay T) {b : Bool} (R : Reading T L b)
    (m : Run) (t : ℕ) (small : t<word T L (pos m.val)) :
    let k : Slot := ((before (word T L) m.val+t:ℕ):Slot)
    group T L k=pos m.val ∧ owner T (word T L) ((startAt (word T L) (pos m.val)+t:ℕ):Slot)=origin T k := by
  let g := word T L
  change t<g (pos m.val) at small
  have stop := boundary_count T L R (m.val+1) (by omega)
  have bound := Finset.card_le_univ («prefix» T L (m.val+1))
  rw [Fintype.card_fin,←stop] at bound
  have next : before g (m.val+1)=before g m.val+g (pos m.val) := Finset.sum_range_succ _ _
  have lo : before g m.val+t<16 := by change before g (m.val+1)≤16 at bound;rw [next] at bound;omega
  let k : Slot := ((before g m.val+t:ℕ):Slot)
  have kval : k.val=before g m.val+t := Nat.mod_eq_of_lt lo
  have inRange : before g m.val≤k.val ∧ k.val<before g (m.val+1) := by
    rw [kval,next]
    omega
  have whereAt := (locate_side T L R k m).mp inRange
  constructor
  · exact congrArg pos whereAt
  · change T.first-(g 0:Slot)+((startAt g (pos m.val)+t:ℕ):Slot)=T.first+((before g m.val+t:ℕ):Slot)
    push_cast
    rw [←add_assoc,rebase g (full_before T L R)]
    abel

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=16}

structure Faces (T : Frame) (z : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.Realization D hb (rows T)) (b : Bool) (g : Run→ℕ) : Prop where
  side : ∀ j (t : ℕ),t<g j →
    let i : Slot := ((startAt g j+t:ℕ):Slot)
    ({z.l (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (site b (walk j))),z.l (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer (owner T g i)),
        z.l (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer (owner T g (i+1)))}:Finset (Fin n))∈D.labels.1
  switch : ∀ j,
    let i : Slot := ((startAt g j+g j:ℕ):Slot)
    ({z.l (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (site b (walk j))),z.l (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (site b (walk (j+1)))),
        z.l (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer (owner T g i))}:Finset (Fin n))∈D.labels.1

private theorem append_outer {a b u v : Small} {F : Frame} (z : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.Realization D hb (rows F))
    (eq : ({a,b}:Finset Small)={u,v}) (k : Slot)
    (mem : ({z.l (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner u),z.l (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner v),z.l (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer k)}:Finset (Fin n))∈D.labels.1) :
    ({z.l (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner a),z.l (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner b),z.l (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer k)}:Finset (Fin n))∈D.labels.1 := by
  have pairs := congrArg (Finset.image (fun t => z.l (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner t))) eq
  simp only [Finset.image_insert,Finset.image_singleton] at pairs
  have collect (i j k : Fin n) : ({i,j,k}:Finset (Fin n))=insert k {i,j} := by ext a;simp;tauto
  rw [collect,pairs,←collect];exact mem

/-- The 27 original exterior triangles use exactly the labels of verify_single_leaf.outer_faces,
in its source order before sorting. The owner offset and shell reflection are common
to the whole labeling, including both occurrences of the physical parent. -/
theorem faces (T : Frame) (z : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.Realization D hb (rows T)) (L : LocalReplay T)
    {b : Bool} (R : Reading T L b) : Faces T z b (word T L) := by
  let g := word T L
  have eps (m : Run) : pos (m.val+1)=pos m.val+1 := (by decide : ∀ m : Run,pos (m.val+1)=pos m.val+1) m
  have src (row : Row) := z.faces (vertices T row) (Finset.mem_image_of_mem _ (Finset.mem_univ row))
  have rim (i : Slot) : owner T g (i+1)=nextOwner (owner T g i) := by dsimp [owner,nextOwner];abel
  constructor
  · intro a t limit
    obtain ⟨m,h⟩ := (by decide : ∀ a : Run,∃ m : Run,pos m.val=a) a
    subst a
    let k : Slot := ((before g m.val+t:ℕ):Slot)
    let v : Slot := ((startAt g (pos m.val)+t:ℕ):Slot)
    obtain ⟨course,whereAt⟩ := locate T L R m t limit
    have right : T.side (origin T k)=site b (walk (pos m.val)) := (R.sides k).trans (congrArg (fun j : Run => site b (walk j)) course)
    have paid := src (.inl (origin T k))
    simp only [vertices,Finset.image_insert,Finset.image_singleton,right] at paid
    change ({_,z.l (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer (owner T g v)),z.l (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer (owner T g (v+1)))}:Finset (Fin n))∈_
    rw [rim,whereAt];exact paid
  · intro a
    obtain ⟨m,h⟩ := (by decide : ∀ a : Run,∃ m : Run,pos m.val=a) a
    subst a
    obtain ⟨k,j,nxt,atj,bound⟩ := locate_transition T L R m
    let ii := origin T k+1
    obtain ⟨e,_,supp,ends⟩ := R.transitions k j bound
    simp only [atj,eps] at ends
    have pick : owner T g ((startAt g (pos m.val)+g (pos m.val):ℕ):Slot)=ii := by
      change T.first-(g 0:Slot)+((startAt g (pos m.val)+g (pos m.val):ℕ):Slot)=T.first+k+1
      push_cast;rw [←add_assoc,rebase g (full_before T L R)]
      have a := congrArg (fun q : ℕ => (q:Slot)) nxt
      have key : ((k.val:ℕ):Slot)=k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
      rw [show before (word T L) (m.val+1)=before g m.val+g (pos m.val) from Finset.sum_range_succ _ _,
        Nat.cast_add,Nat.cast_add,key] at a
      simp only [Nat.cast_one] at a
      rw [add_assoc,a,add_assoc]
    dsimp only
    rw [pick]
    by_cases bridge : e=9
    · rw [ite_eq_left bridge] at ends supp
      apply append_outer z ends ii
      unfold bridgeAt at supp
      have decl : ii=T.first ∨ ii=finish T.first T.width := of_decide_eq_true supp
      rcases decl with eq|eq
      · simpa [vertices,Finset.image_insert,Finset.image_singleton,eq] using src (.inr (.inr false))
      · simpa [vertices,Finset.image_insert,Finset.image_singleton,eq] using src (.inr (.inr true))
    · rw [ite_eq_right bridge] at ends supp
      apply append_outer z ends ii
      simpa only [vertices,Finset.image_insert,Finset.image_singleton,supp] using src (.inr (.inl ((e.val:ℕ):Fin 9)))

end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook
