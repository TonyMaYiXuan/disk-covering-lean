module

public import DiskCovering.Exact.Root.BoundedCompositions
public import DiskCovering.N25.Lower.B15.K9.Exterior.CommonSupport
public import DiskCovering.N25.Lower.B15.K9.Exterior.Relabel

@[expose] public section

/-! All rotations and reflections of a shell word come from an honest
relabeling of the original covering. Only a minimal representative needs
a numerical certificate. -/

namespace DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.CanonicalWord

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.BoundaryPhase DiskCovering.Geometry.Radial.BoundaryPhase
open scoped BigOperators

def atShell (m : CyclicMap 9) (w : Word) : Word := fun j => w (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim m j)

def composed (a b : CyclicMap 9) : CyclicMap 9 :=
  ⟨DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim a b.shift,if a.reversed then !b.reversed else b.reversed⟩

theorem rim_composed (a b : CyclicMap 9) (i : Fin 9) :
    DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim (composed a b) i=DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim a (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim b i) := by
  apply Fin.ext
  have := a.shift.isLt
  have := b.shift.isLt
  have := i.isLt
  cases f : a.reversed <;> cases g : b.reversed <;>
    simp [composed,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,f,g] <;> omega

theorem image_image (a b : CyclicMap 9) (w : Word) :
    atShell b (atShell a w)=atShell (composed a b) w := by
  funext i
  simp only [atShell,rim_composed]

theorem rim_injective (m : CyclicMap 9) : Function.Injective (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim m) := by
  intro i j h
  have hv := congrArg Fin.val h
  apply Fin.ext
  have := m.shift.isLt
  have := i.isLt
  have := j.isLt
  cases hr : m.reversed <;> simp only [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,hr,Bool.false_eq_true,
    ite_false,ite_true,Fin.val_mk] at hv <;> omega

theorem sum_image (m : CyclicMap 9) (w : Word) : (∑ j,atShell m w j)=∑j,w j :=
  Equiv.sum_comp (Equiv.ofBijective (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim m)
    ⟨rim_injective m,Finite.surjective_of_injective (rim_injective m)⟩) w

@[irreducible] def admissible : Finset Word := Exact.Root.BoundedCompositions.words 4 9 15

theorem member {w : Word} (bounded : ∀j,w j≤4) (total : (∑ j,w j)=15)
    (m : CyclicMap 9) : atShell m w∈admissible := by
  unfold admissible
  rw [Exact.Root.BoundedCompositions.mem_words]
  exact ⟨fun i => bounded (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim m i),(sum_image m w).trans total⟩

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
    DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.edgeLabel m (prevShell i)=prevShell (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim m i) := by
  apply Fin.ext
  have := m.shift.isLt
  have := i.isLt
  simp [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.edgeLabel,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,prevShell,h]
  omega

private theorem end_backward (m : CyclicMap 9) (i : Fin 9) (h : m.reversed=true) :
    DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.edgeLabel m i=prevShell (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim m i) := by
  apply Fin.ext
  have := m.shift.isLt
  have := i.isLt
  simp [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.edgeLabel,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,prevShell,nextShell,h]
  omega

private theorem prior_backward (m : CyclicMap 9) (i : Fin 9) (h : m.reversed=true) :
    DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.edgeLabel m (prevShell i)=DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim m i := by
  apply Fin.ext
  have := m.shift.isLt
  have := i.isLt
  simp [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.edgeLabel,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,prevShell,nextShell,h]
  omega

theorem first_shift (s : Fin 9 → Fin 15) (m : CyclicMap 9) (rev : Bool) (i : Fin 9) :
    DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SectorWord.first (fun j => s (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.edgeLabel m j)) (orientation m rev) i =
      DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SectorWord.first s rev (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim m i) := by
  cases hr : m.reversed
  · cases rev <;> simp only [orientation,hr,Bool.false_eq_true,ite_false,ite_true,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SectorWord.first]
    · rw [end_forward m i hr]
    · simp only [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.edgeLabel,hr,Bool.false_eq_true,ite_false]
  · cases rev <;> simp only [orientation,hr,ite_true,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,ite_false,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SectorWord.first,prior_backward m i hr,end_backward m i hr]

theorem physical_shift (s : Fin 9 → Fin 15) (m : CyclicMap 9) (rev : Bool) :
    DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.word (fun i => s (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.edgeLabel m i)) (orientation m rev)=
      atShell m (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.word s rev) := by
  funext i
  rw [atShell,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SectorWord.gap,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SectorWord.gap]
  cases hr : m.reversed
  · cases rev <;> simp only [orientation,hr,Bool.false_eq_true,ite_false,ite_true,
      DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SectorWord.first,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SectorWord.last]
    · rw [end_forward m i hr]; simp only [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.edgeLabel,hr,Bool.false_eq_true,ite_false]
    · rw [end_forward m i hr]; simp only [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.edgeLabel,hr,Bool.false_eq_true,ite_false]
  · cases rev <;> simp only [orientation,hr,ite_true,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,ite_false,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SectorWord.first,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SectorWord.last,prior_backward m i hr,end_backward m i hr]

noncomputable section
variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
    (P : Core.NineCore.Actual.Parameters C) (hB : C.boundary.count=15)

theorem actual (rev : Bool) :
    ∃m : CyclicMap 9, Minimal (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.word C D P hB m (orientation m rev)) ∧
      DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.word C D P hB m (orientation m rev)=
        atShell m (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.word (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB) rev) := by
  obtain ⟨m,hm⟩ := least (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.word (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB) rev)
  have eqn := physical_shift (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB) m rev
  refine ⟨m,?_,eqn⟩
  change Minimal (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.word (fun i => DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.edgeLabel m i))
    (orientation m rev))
  rw [eqn]
  exact hm

end
end DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.CanonicalWord
