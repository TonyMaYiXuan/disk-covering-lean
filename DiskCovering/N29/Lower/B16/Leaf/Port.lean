module

public import DiskCovering.N29.Lower.B16.Leaf.MarkedPhysical
public import DiskCovering.N29.Lower.B16.ThreeRuns
meta import DiskCovering.N29.Lower.B16.Leaf.MarkedPhysical
meta import DiskCovering.N29.Lower.B16.ThreeRuns

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim diskEdges ownerShell positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord
open scoped Classical BigOperators
noncomputable section

private def signed (b : Bool) (j : Fin 9) := if b then -j else j
private def corner (u : Fin 3) (b : Bool) (h : Fin 3) := if b then u-h else u+h
private def oldEdge (a c : Fin 9) (rev : Bool) (j : Fin 9) := if rev then c-j-1-a else c+j-a
private theorem port_number : ∀ (a c : Fin 9) (b : Bool),∃ p u : Fin 3,∀ j : Fin 9,
    Residual.Receiver.SpokeWalk.thirdSector (oldEdge a c b j)=corner u b (sector p j) := by native_decide
private theorem ends : ∀ (a c : Fin 9) (b : Bool) (j : Fin 9),
    a+oldEdge a c b j=c+signed b (if b then j+1 else j) ∧
    a+oldEdge a c b j+1=c+signed b (if b then j else j+1) := by decide
private theorem marks : ∀ (p h : Fin 3),sector p (seam p h)=h ∧ sector p (seam p h-1)=h+2 := by decide

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {x y : Fin n} {v o : Fin 9→Fin n}

/-- Reindex the central K3 in the same reflected source orientation
as the 27 exterior faces. All three seam triangles are original faces. -/
theorem original_port (S : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.Sourced D x y v) (T : DiskCovering.N29.Lower.B16.Classification.SixteenCore.Runs D Q v)
    (L : NineLabels (ownerShell Q (positiveOwners d) (diskEdges D.labels.1)) (positiveOwners d) D.labels.1 v o) :
    ∃ (p : Fin 3) (U : Fin 3→Fin n),∀ j,(row (central p j)).image (label S U)∈D.labels.1 := by
  obtain ⟨c,b,h⟩ := S.aligned
  let f := DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.back S.g
  let rev := Bool.xor b f
  have os (j : Fin 9) : oldSite S.g f (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.shell j))=
      DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.shell (signed f j)) := by
    have k := (by decide : ∀ j : Fin 9,DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.slotCode (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.shell j))=.inl (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.shell j)) j
    rw [oldSite,k]
    exact (by decide : ∀ f j,DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.site f (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.shell j))=DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.shell (signed f j))) f j
  have align (j : Fin 9) : V S j=v (c+signed rev j) := by
    change S.ring.label (oldSite S.g f (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.shell j)))=_
    rw [os,h]
    exact congrArg (fun k => v (c+k)) ((by decide : ∀ (b f : Bool) (j : Fin 9),
      signed b (signed f j)=signed (Bool.xor b f) j) b f j)
  obtain ⟨p,u,matchSec⟩ := port_number T.start c rev
  let U := fun h : Fin 3 => T.center (corner u rev h)
  have inj : Function.Injective (corner u rev) := (by decide : ∀ u b,Function.Injective (corner u b)) u rev
  have shared {h k : Fin 3} (ne : h≠k) : U k∈neighbors D.labels.1 (U h) :=
    mem_neighbors.mpr (T.seams _ _ (inj.ne ne))
  have dis (j : Fin 9) (h : Fin 3) : V S j≠U h := by
    have outside : V S j∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1) := by
      rw [align,←L.2.1];exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have inside : U h∈B15.Classification.FifteenOuter.deep D Q := T.deep_set ▸ Finset.mem_image_of_mem _ (Finset.mem_univ (corner u rev h))
    exact fun eq => (Finset.mem_sdiff.mp inside).2 (eq ▸ outside)
  have dss (j : Fin 9) : ({V S j,V S (j+1),U (sector p j)}:Finset (Fin n))∈D.labels.1 := by
    let k := oldEdge T.start c rev j
    have original := (Finset.mem_filter.mp (T.face k)).1
    have left : v (T.start+k)=V S (if rev then j+1 else j) :=
      (congrArg v (ends T.start c rev j).1).trans (align _).symm
    have right : v (T.start+k+1)=V S (if rev then j else j+1) :=
      (congrArg v (ends T.start c rev j).2).trans (align _).symm
    have vertices : ({T.center (Residual.Receiver.SpokeWalk.thirdSector k),v (T.start+k),v (T.start+k+1)}:Finset (Fin n))=
        {U (sector p j),V S (if rev then j+1 else j),V S (if rev then j else j+1)} := by
      rw [show Residual.Receiver.SpokeWalk.thirdSector k=corner u rev (sector p j) from matchSec j]
      exact congrArg₂ (fun a b => {U (sector p j),a,b}) left right
    rw [vertices] at original
    change ({U (sector p j),V S (if rev then j+1 else j),V S (if rev then j else j+1)}:Finset (Fin n))∈D.labels.1 at original
    have perm (a b c : Fin n) : ({a,b,c}:Finset (Fin n))={b,c,a} ∧ ({a,c,b}:Finset (Fin n))={b,c,a} := by
      constructor <;> ext t <;> simp <;> tauto
    by_cases b' : rev=true
    · simp only [b',ite_true] at original
      exact (perm (U (sector p j)) (V S j) (V S (j+1))).2 ▸ original
    · rw [ite_eq_right b',ite_eq_right b'] at original
      exact (perm (U (sector p j)) (V S j) (V S (j+1))).1 ▸ original
  have dds (h : Fin 3) : ({V S (seam p h),U h,U (h+2)}:Finset (Fin n))∈D.labels.1 := by
    let i := seam p h
    change ({V S i,U h,U (h+2)}:Finset (Fin n))∈D.labels.1
    have right := dss i
    have left := dss (i-1)
    rw [(marks p h).1] at right
    rw [(marks p h).2,sub_add_cancel] at left
    apply original_three D
    · exact adjacent_of_face right (dis i h) (by simp) (by simp)
    · exact shared ((by decide : ∀ h : Fin 3,h≠h+2) h)
    · exact adjacent_of_face left (dis i (h+2)).symm (by simp) (by simp)
  have center : ({U 0,U 1,U 2}:Finset (Fin n))∈D.labels.1 :=
    original_three D (shared (by decide)) (shared (by decide)) (shared (by decide))
  refine ⟨p,U,fun j => ?_⟩
  unfold central
  split_ifs with a b'
  · simpa only [row,Finset.image_insert,Finset.image_singleton,shell_eq,deep_eq] using dss ⟨j.val,a⟩
  · simpa only [row,Finset.image_insert,Finset.image_singleton,shell_eq,deep_eq] using dds ⟨j.val-9,by omega⟩
  · simpa only [row,Finset.image_insert,Finset.image_singleton,deep_eq] using center
end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee
