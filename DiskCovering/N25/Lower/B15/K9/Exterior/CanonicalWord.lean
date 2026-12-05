module

public import DiskCovering.Exact.Root.BoundedCompositions
public import DiskCovering.N25.Lower.B15.K9.Exterior.CommonSupport
public import DiskCovering.N25.Lower.B15.K9.Exterior.Relabel

@[expose] public section

/-! All rotations and reflections of a shell word come from an honest
relabeling of the original covering. Only a minimal representative needs
a numerical certificate. -/

namespace DiskCovering.N25.B15.NineExterior.CanonicalWord

open Classification CentralPatchBoundary BoundaryPhase
open scoped BigOperators

def atShell (m : CyclicMap 9) (w : Word) : Word := fun j => w (Relabel.rim m j)

def composed (a b : CyclicMap 9) : CyclicMap 9 :=
  ⟨Relabel.rim a b.shift,if a.reversed then !b.reversed else b.reversed⟩

theorem rim_composed (a b : CyclicMap 9) (i : Fin 9) :
    Relabel.rim (composed a b) i=Relabel.rim a (Relabel.rim b i) := by
  apply Fin.ext
  have := a.shift.isLt
  have := b.shift.isLt
  have := i.isLt
  cases f : a.reversed <;> cases g : b.reversed <;>
    simp [composed,Relabel.rim,CyclicMap.index,f,g] <;> omega

theorem image_image (a b : CyclicMap 9) (w : Word) :
    atShell b (atShell a w)=atShell (composed a b) w := by
  funext i
  simp only [atShell,rim_composed]

theorem rim_injective (m : CyclicMap 9) : Function.Injective (Relabel.rim m) := by
  intro i j h
  have hv := congrArg Fin.val h
  apply Fin.ext
  have := m.shift.isLt
  have := i.isLt
  have := j.isLt
  cases hr : m.reversed <;> simp only [Relabel.rim,CyclicMap.index,hr,Bool.false_eq_true,
    ite_false,ite_true,Fin.val_mk] at hv <;> omega

theorem sum_image (m : CyclicMap 9) (w : Word) : (∑ j,atShell m w j)=∑j,w j :=
  Equiv.sum_comp (Equiv.ofBijective (Relabel.rim m)
    ⟨rim_injective m,Finite.surjective_of_injective (rim_injective m)⟩) w

@[irreducible] def admissible : Finset Word := Exact.BoundedCompositions.words 4 9 15

theorem member {w : Word} (bounded : ∀j,w j≤4) (total : (∑ j,w j)=15)
    (m : CyclicMap 9) : atShell m w∈admissible := by
  unfold admissible
  rw [Exact.BoundedCompositions.mem_words]
  exact ⟨fun i => bounded (Relabel.rim m i),(sum_image m w).trans total⟩

def code (w : Word) : Nat := ∑ i : Fin 9,w i*5^(8-i.val)

def Minimal (w : Word) : Prop := ∀m : CyclicMap 9,code w≤code (atShell m w)

theorem least (w : Word) : ∃m : CyclicMap 9,Minimal (atShell m w) := by
  classical
  let map := fun p : Fin 9 × Bool => (⟨p.1,p.2⟩ : CyclicMap 9)
  let eval := fun p => code (atShell (map p) w)
  obtain ⟨p,_,best⟩ := (Finset.univ : Finset (Fin 9 × Bool)).exists_min_image eval Finset.univ_nonempty
  refine ⟨map p,fun m => ?_⟩
  rw [image_image]
  let g := composed (map p) m
  exact best (g.shift,g.reversed) (Finset.mem_univ _)

def orientation (m : CyclicMap 9) (rev : Bool) : Bool := if m.reversed then !rev else rev

private theorem end_forward (m : CyclicMap 9) (i : Fin 9) (h : m.reversed=false) :
    Relabel.edgeLabel m (prevShell i)=prevShell (Relabel.rim m i) := by
  apply Fin.ext
  have := m.shift.isLt
  have := i.isLt
  simp [Relabel.edgeLabel,Relabel.rim,CyclicMap.index,prevShell,h]
  omega

private theorem end_backward (m : CyclicMap 9) (i : Fin 9) (h : m.reversed=true) :
    Relabel.edgeLabel m i=prevShell (Relabel.rim m i) := by
  apply Fin.ext
  have := m.shift.isLt
  have := i.isLt
  simp [Relabel.edgeLabel,Relabel.rim,CyclicMap.index,prevShell,nextShell,h]
  omega

private theorem prior_backward (m : CyclicMap 9) (i : Fin 9) (h : m.reversed=true) :
    Relabel.edgeLabel m (prevShell i)=Relabel.rim m i := by
  apply Fin.ext
  have := m.shift.isLt
  have := i.isLt
  simp [Relabel.edgeLabel,Relabel.rim,CyclicMap.index,prevShell,nextShell,h]
  omega

theorem first_shift (s : Fin 9 → Fin 15) (m : CyclicMap 9) (rev : Bool) (i : Fin 9) :
    SectorWord.first (fun j => s (Relabel.edgeLabel m j)) (orientation m rev) i =
      SectorWord.first s rev (Relabel.rim m i) := by
  cases hr : m.reversed
  · cases rev <;> simp only [orientation,hr,Bool.false_eq_true,ite_false,ite_true,SectorWord.first]
    · rw [end_forward m i hr]
    · simp only [Relabel.edgeLabel,hr,Bool.false_eq_true,ite_false]
  · cases rev <;> simp only [orientation,hr,ite_true,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,ite_false,SectorWord.first,prior_backward m i hr,end_backward m i hr]

theorem physical_shift (s : Fin 9 → Fin 15) (m : CyclicMap 9) (rev : Bool) :
    PhysicalWord.word (fun i => s (Relabel.edgeLabel m i)) (orientation m rev)=
      atShell m (PhysicalWord.word s rev) := by
  funext i
  rw [atShell,SectorWord.gap,SectorWord.gap]
  cases hr : m.reversed
  · cases rev <;> simp only [orientation,hr,Bool.false_eq_true,ite_false,ite_true,
      SectorWord.first,SectorWord.last]
    · rw [end_forward m i hr]; simp only [Relabel.edgeLabel,hr,Bool.false_eq_true,ite_false]
    · rw [end_forward m i hr]; simp only [Relabel.edgeLabel,hr,Bool.false_eq_true,ite_false]
  · cases rev <;> simp only [orientation,hr,ite_true,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,ite_false,SectorWord.first,SectorWord.last,prior_backward m i hr,end_backward m i hr]

noncomputable section
variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
    (P : NineCore.Actual.Parameters C) (hB : C.boundary.count=15)

theorem actual (rev : Bool) :
    ∃m : CyclicMap 9, Minimal (Relabel.word C D P hB m (orientation m rev)) ∧
      Relabel.word C D P hB m (orientation m rev)=
        atShell m (PhysicalWord.word (PhysicalWord.supporter C D P hB) rev) := by
  obtain ⟨m,hm⟩ := least (PhysicalWord.word (PhysicalWord.supporter C D P hB) rev)
  have eqn := physical_shift (PhysicalWord.supporter C D P hB) m rev
  refine ⟨m,?_,eqn⟩
  change Minimal (PhysicalWord.word (fun i => PhysicalWord.supporter C D P hB (Relabel.edgeLabel m i))
    (orientation m rev))
  rw [eqn]
  exact hm

end
end DiskCovering.N25.B15.NineExterior.CanonicalWord
