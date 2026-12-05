module

public import DiskCovering.N25.Lower.Classification.BoundarySteps
public import DiskCovering.N25.Lower.B15.K9.Exterior.CanonicalWindows
public import DiskCovering.N25.Lower.B15.K9.Exterior.MarkedFans

@[expose] public section

/-! Rotate or reflect the single missing original owner together with its
shell fan. Every retained index is adjacent to the shell in the covering. -/

namespace DiskCovering.N25.B15.NineExterior.FanBook

open Classification CentralPatchBoundary SwitchPaths WindowProgram SupportOrder UnitDiskVoronoi

def slot (w : Word) (i : Fin 9) (k : Nat) := Arc.point (fanStart w i) k

def inverse (m : BoundaryPhase.CyclicMap 15) (p : Fin 15) : Fin 15 :=
  ⟨(if m.reversed then m.shift.val+15-p.val else p.val+15-m.shift.val)%15,by omega⟩

theorem inverse_left (m : BoundaryPhase.CyclicMap 15) (i : Fin 15) :
    inverse m (NormalizedWindows.owner m i)=i := by
  apply Fin.ext
  have := i.isLt
  have := m.shift.isLt
  cases h : m.reversed <;> simp [inverse,NormalizedWindows.owner,BoundaryPhase.CyclicMap.index,h] <;> omega

theorem inverse_right (m : BoundaryPhase.CyclicMap 15) (i : Fin 15) :
    NormalizedWindows.owner m (inverse m i)=i := by
  apply Fin.ext
  have := i.isLt
  have := m.shift.isLt
  cases h : m.reversed <;> simp [inverse,NormalizedWindows.owner,BoundaryPhase.CyclicMap.index,h] <;> omega

def distance (m : BoundaryPhase.CyclicMap 15) (n k : Nat) : Nat :=
  if m.reversed then n-k else k

def prev (p : Fin 15) : Fin 15 := ⟨(p.val+14)%15,by omega⟩

theorem within (m : BoundaryPhase.CyclicMap 15) {n k : Nat} (le : k≤n) :
    distance m n k≤n := by
  cases h : m.reversed <;> simp [distance,h]
  exact le

theorem back (m : BoundaryPhase.CyclicMap 15) {n k : Nat} (le : k≤n) :
    distance m n (distance m n k)=k := by
  cases h : m.reversed <;> simp [distance,h]
  omega

theorem position (m : BoundaryPhase.CyclicMap 15) (p : Fin 15) {n k : Nat} (_nk : n≤4) (kn : k≤n) :
    NormalizedWindows.owner m (Arc.point p k)=
      Arc.point (NormalizedWindows.physicalStart m p n) (distance m n k) := by
  apply Fin.ext
  have := p.isLt
  have := m.shift.isLt
  cases h : m.reversed <;> simp only [NormalizedWindows.physicalStart,
    NormalizedWindows.owner,Arc.point,BoundaryPhase.CyclicMap.index,distance,h,
    Bool.false_eq_true,ite_false,ite_true,Fin.val_mk] <;> omega

noncomputable section
variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
    (P : NineCore.Actual.Parameters C) (hB : C.boundary.count=15)

def markAt (m : BoundaryPhase.CyclicMap 15) (mark : Option (Fin C.boundary.count)) : Option (Fin 15) :=
  mark.map (fun a => inverse m (Fin.cast hB a))

theorem mark_eq (m : BoundaryPhase.CyclicMap 15) (mark : Option (Fin C.boundary.count)) (p : Fin 15) :
    markAt C hB m mark=some p ↔ mark=some (PhysicalWord.owner C hB m p) := by
  cases mark with
  | none => simp [markAt]
  | some q =>
    simp only [markAt,Option.map_some,Option.some.injEq]
    constructor
    · intro eqn
      have e := congrArg (NormalizedWindows.owner m) eqn
      rw [inverse_right] at e
      exact Fin.ext (by
        simpa only [PhysicalWord.owner,NormalizedWindows.owner,Fin.val_cast] using congrArg Fin.val e)
    · intro eqn
      rw [eqn]
      exact inverse_left m p

theorem original_slot {m : BoundaryPhase.CyclicMap 15} {w : Word} {v : Fin 9→Fin D.size}
    {s : ∀ i : Fin D.size,Sector C D i}
    (h : AttachedAt C D v s (SectorWord.layout w m ∅ ∅)) (consistent : ∀i,fanEnd w (prevShell i)=fanStart w i)
    (i : Fin 9) (k : Nat) (hk : k≤w i) :
    PhysicalWord.owner C hB m (slot w i k)=Arc.point (s (v i)).start (distance m (w i) k) := by
  have valid := (s (v i)).short
  have size : w i=(s (v i)).steps := h.width i
  have a := h.first i
  rw [NormalizedWindows.actual_start m w ∅ ∅ i (consistent i)] at a
  have eqn := congrArg Fin.val (position m (fanStart w i) (by omega : w i≤4) hk)
  apply Fin.ext
  simpa only [PhysicalWord.owner,slot,NormalizedWindows.owner,Arc.point,Fin.val_cast,Fin.val_mk,hB,←a] using eqn

theorem shell_onto (m : BoundaryPhase.CyclicMap 9) : Function.Surjective (CanonicalWindows.edge C D P m) := by
  intro i
  let x := Fin.cast (NineCore.Actual.boundary_size C D P) i
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective (CanonicalWord.rim_injective m) x
  refine ⟨j,?_⟩
  apply Fin.ext
  change (Relabel.rim m j).val=i.val
  exact congrArg Fin.val hj

structure Book {w : Word} (T : SparseOriginal C w) where
  mark : Option (Fin 15)
  inside : ∀ p,mark=some p → ∃ i k,0<k ∧ k<w i ∧ slot w i k=p
  kept : ∀ i k, k≤w i → mark≠some (slot w i k) →
    VoronoiAdjacent C.center (T.site (out (slot w i k))) (T.site (shell i))
  skip : ∀ p, mark=some p → VoronoiAdjacent C.center
    (T.site (out ⟨(p.val+14)%15,by omega⟩)) (T.site (out (nextOuter p)))

private theorem owner_injective (m : BoundaryPhase.CyclicMap 15) :
    Function.Injective (PhysicalWord.owner C hB m) := by
  intro p q same
  have v : NormalizedWindows.owner m p=NormalizedWindows.owner m q :=
    Fin.ext (by
      simpa only [PhysicalWord.owner,NormalizedWindows.owner,Fin.val_cast] using congrArg Fin.val same)
  have e := congrArg (inverse m) v
  simpa only [inverse_left] using e

private theorem neighbor_labels (m : BoundaryPhase.CyclicMap 15) (p : Fin 15) :
    let o := PhysicalWord.owner C hB m
    let before := (finRotate C.boundary.count).symm (o p)
    let after := C.boundary.next (o p)
    (o (prev p)=before ∧ o (nextOuter p)=after) ∨
      (o (prev p)=after ∧ o (nextOuter p)=before) := by
  let o := PhysicalWord.owner C hB m
  have next (a b : Fin 15) (h : ((o a).val+1)%15=(o b).val) : C.boundary.next (o a)=o b := by
    apply Fin.ext
    change ((o a).val+1)%C.boundary.count=(o b).val
    simpa only [hB] using h
  have back (a b : Fin 15) (h : ((o a).val+1)%15=(o b).val) : o a=(finRotate C.boundary.count).symm (o b) := by
    apply (finRotate C.boundary.count).injective
    rw [Equiv.apply_symm_apply,←C.boundary_next_eq_rotate]
    exact next a b h
  have := p.isLt
  have := m.shift.isLt
  cases hm : m.reversed
  · left
    constructor
    · apply back
      simp only [o,PhysicalWord.owner,prev,Fin.val_cast,BoundaryPhase.CyclicMap.index,hm,
        Bool.false_eq_true,ite_false]; omega
    · symm
      apply next
      simp only [o,PhysicalWord.owner,nextOuter,Fin.val_cast,BoundaryPhase.CyclicMap.index,hm,
        Bool.false_eq_true,ite_false]; omega
  · right
    constructor
    · symm
      apply next
      simp only [o,PhysicalWord.owner,prev,Fin.val_cast,BoundaryPhase.CyclicMap.index,hm,ite_true]; omega
    · apply back
      simp only [o,PhysicalWord.owner,nextOuter,Fin.val_cast,BoundaryPhase.CyclicMap.index,hm,ite_true]; omega

def actualBook (m : BoundaryPhase.CyclicMap 9) (rev : Bool) :
    SparseOriginal C (Relabel.word C D P hB m (CanonicalWord.orientation m rev)) :=
  Relabel.original C D P hB _
    (PhysicalWord.order (Relabel.supports C D P hB m) (CanonicalWord.orientation m rev)) m
    (Relabel.matches_word C D P hB m (CanonicalWord.orientation m rev))

theorem original (m : BoundaryPhase.CyclicMap 9) (rev : Bool)
    (short : ∀i,PhysicalWord.word (PhysicalWord.supporter C D P hB) rev i≤4) :
    Nonempty (Book C (actualBook C D P hB m rev)) := by
  let T := actualBook C D P hB m rev
  let a := Relabel.supports C D P hB m
  let b := CanonicalWord.orientation m rev
  let w := PhysicalWord.word a b
  let outer := PhysicalWord.order a b
  let s := SectorWord.raw C D P hB rev short
  let e := CanonicalWindows.edge C D P m
  let o := PhysicalWord.owner C hB outer
  have full := (C.full_central_of_budget (by rw [hB,P.shell,P.deep])).2
  obtain ⟨M⟩ := MarkedFans.original C D hB full s
  have chart := CanonicalWindows.chart C D P hB m rev short
  have sizes (i : Fin 9) : w i=(s (e i)).steps := chart.width i
  have locate (i : Fin 9) (k : Nat) (hk : k≤w i) :
      o (slot w i k)=Arc.point (s (e i)).start (distance outer (w i) k) :=
    original_slot C D hB chart (PhysicalWord.seam a b) i k hk
  have outSite (j : Fin 15) : T.site (out j)=C.boundary.owner (o j) := (T.owner j).symm
  have inSite (i : Fin 9) : T.site (shell i)=D.vertex (e i) := by
    change PhysicalWord.site C D P hB outer (Relabel.siteIndex m (shell i))=_
    rw [Relabel.shell_index,PhysicalWord.site_shell]
    rfl
  refine ⟨⟨markAt C hB outer M.mark,?_,?_,?_⟩⟩
  · intro p mark
    obtain ⟨v,k,pos,less,point,_⟩ := M.missing _ ((mark_eq C hB _ _ _).mp mark)
    obtain ⟨i,sub⟩ := shell_onto C D P m v
    change e i=v at sub
    rw [←sub,←sizes] at less
    let j := distance outer (w i) k
    have jb : j≤w i := within _ less.le
    have jp : 0<j ∧ j<w i := by
      cases f : outer.reversed <;> simp only [j,distance,f,Bool.false_eq_true,ite_false,ite_true] <;> omega
    refine ⟨i,j,jp.1,jp.2,owner_injective C hB outer ?_⟩
    change o (slot w i j) = o p
    rw [locate i j jb,show distance outer (w i) j=k from back _ less.le,sub]
    exact point
  · intro i k hk clear
    rw [outSite,inSite]
    have bound : distance outer (w i) k≤(s (e i)).steps := by
      rw [←sizes i]
      exact within _ hk
    have keep : M.mark≠some (o (slot w i k)) := fun hz => clear ((mark_eq C hB _ _ _).mpr hz)
    change VoronoiAdjacent C.center (C.boundary.owner (o (slot w i k))) (D.vertex (e i))
    rw [locate i k hk] at keep ⊢
    exact M.unmarked (e i) _ bound keep
  · intro p mark
    have skip := M.markedEdge _ ((mark_eq C hB _ _ _).mp mark)
    rw [outSite,outSite]
    change VoronoiAdjacent C.center (C.boundary.owner (o (prev p))) (C.boundary.owner (o (nextOuter p)))
    dsimp only [o]
    rcases neighbor_labels C hB outer p with ⟨l,r⟩|⟨l,r⟩
    · rw [l,r]; exact skip
    · rw [l,r]; exact skip.symm

end
end DiskCovering.N25.B15.NineExterior.FanBook
