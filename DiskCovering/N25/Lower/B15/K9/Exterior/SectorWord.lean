module

public import DiskCovering.N25.Lower.B15.K9.Exterior.WindowProgram

@[expose] public section

/-! Recover the six- and eight-rod window layout from the original gap word,
an outer boundary frame and the two finite central edge sets. -/

namespace DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SectorWord

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SwitchPaths DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WindowReplay DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WindowProgram SupportOrder.NineExterior
open scoped BigOperators

def first (s : Fin 9 → Fin 15) (rev : Bool) (j : Fin 9) : Fin 15 :=
  if rev then s j else s (prevShell j)

def last (s : Fin 9 → Fin 15) (rev : Bool) (j : Fin 9) : Fin 15 :=
  if rev then s (prevShell j) else s j

theorem gap (s : Fin 9 → Fin 15) (rev : Bool) (j : Fin 9) :
    DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.word s rev j=SupportOrder.NineExterior.Arc.position (first s rev j) (last s rev j) := by
  have := (s 8).isLt
  have := (s j).isLt
  have := (s (prevShell j)).isLt
  cases rev <;> simp [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.word,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.coordinate,SupportOrder.NineExterior.Arc.position,first,last] <;> omega

theorem end_point (s : Fin 9 → Fin 15) (rev : Bool) (j : Fin 9) :
    SupportOrder.NineExterior.Arc.point (first s rev j) (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.word s rev j)=last s rev j := by rw [gap,SupportOrder.NineExterior.Arc.point_position]

def endpoint (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (w : Word) (i : Fin 9) : Fin 15 :=
  ⟨m.index (fanEnd w i).val,m.index_lt _⟩

def layout (w : Word) (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15)
    (chords : Finset Core.NineCore.Edge) (hub : Finset Nat) : Layout where
  first := first (endpoint m w) m.reversed
  steps := w
  linked i j := decide (Core.NineCore.Adj chords hub (Core.NineCore.shellVertex i) (Core.NineCore.shellVertex j))

noncomputable section
variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
    (P : Core.NineCore.Actual.Parameters C) (hB : C.boundary.count=15)

theorem prior (j : Fin 9) :
    DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.edge C D P (prevShell j)=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.edge C D P j) := by
  apply (finRotate D.size).injective
  rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.next_previous,←DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.edge_next]
  apply congrArg (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.edge C D P)
  apply Fin.ext
  have := j.isLt
  change ((j.val+8)%9+1)%9=j.val
  omega

theorem lift_point (a : Fin 15) (n : Nat) :
    SupportOrder.NineExterior.Arc.point (original C hB a) n=original C hB (SupportOrder.NineExterior.Arc.point a n) := by
  apply Fin.ext
  simp only [original,SupportOrder.NineExterior.Arc.point,Fin.val_cast,Fin.val_mk,hB]

def raw (rev : Bool) (short : ∀j,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.word (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB) rev j≤4)
    (i : Fin D.size) : Sector C D i := by
  let j := Fin.cast (Core.NineCore.Actual.boundary_size C D P) i
  let s := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB
  have eqn : DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.edge C D P j=i := Fin.ext rfl
  have labels (k : Fin 9) : original C hB (s k)=C.centralSupporter D (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.edge C D P k) :=
    Fin.ext rfl
  refine ⟨original C hB (first s rev j),DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.word s rev j,short j,?_⟩
  rw [lift_point,end_point]
  cases rev
  · left
    simp only [first,last,Bool.false_eq_true,ite_false,labels,prior,eqn]
    exact ⟨trivial,trivial⟩
  · right
    simp only [first,last,ite_true,labels,prior,eqn]
    exact ⟨trivial,trivial⟩

theorem chart (rev : Bool) (short : ∀j,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.word (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB) rev j≤4) :
    let s := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB
    Attached C D P (raw C D P hB rev short)
      (layout (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.word s rev) (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.order s rev)
        (Core.NineCore.Actual.chords C D P) (Core.NineCore.Actual.neighbors C D P)) := by
  dsimp only
  let s := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB
  have endpoints : endpoint (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.order s rev) (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.word s rev)=s := by
    funext i
    apply Fin.ext
    exact DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.original_end s rev i
  constructor
  · intro i
    have hcast : Fin.cast (Core.NineCore.Actual.boundary_size C D P) (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.edge C D P i) = i := Fin.ext rfl
    change (first (endpoint (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.order s rev) (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.word s rev))
      (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.order s rev).reversed i).val =
      (original C hB (first s rev (Fin.cast (Core.NineCore.Actual.boundary_size C D P)
        (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.edge C D P i)))).val
    rw [endpoints,hcast]
    rfl
  · intro i
    rfl
  · intro i j e
    dsimp only [layout] at e
    have adj : Core.NineCore.Adj (Core.NineCore.Actual.chords C D P) (Core.NineCore.Actual.neighbors C D P)
        (Core.NineCore.shellVertex i) (Core.NineCore.shellVertex j) := of_decide_eq_true e
    have h := (Core.NineCore.Actual.actual_adjacency C D P (Core.NineCore.shellVertex i) (Core.NineCore.shellVertex j)).mp adj
    change DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent C.center (Core.NineCore.Actual.label C D P (Core.NineCore.shellVertex i))
      (Core.NineCore.Actual.label C D P (Core.NineCore.shellVertex j)) at h
    simpa only [Core.NineCore.Actual.label_shell,Core.NineCore.Actual.shellLabel,
      Classification.GeneralCentralCoreActual.shellLabel,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.edge] using h

/-- A finite circuit may now be evaluated directly from a candidate model.
The geometry supplies its actual word and original central graph explicitly. -/
theorem component (two : TwoSteps C) :
    let s := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB
    ∃ rev, (∑ j, DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.word s rev j)=15 ∧ (∀j,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.word s rev j≤4) ∧
      fails (program (layout (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.word s rev) (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.order s rev)
        (Core.NineCore.Actual.chords C D P) (Core.NineCore.Actual.neighbors C D P)))=false := by
  dsimp only
  obtain ⟨rev,total,short,_⟩ := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.ordered_word C D P hB
  refine ⟨rev,total,short,?_⟩
  let src := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB
  cases h : fails (program (layout (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.word src rev) (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.order src rev)
      (Core.NineCore.Actual.chords C D P) (Core.NineCore.Actual.neighbors C D P)))
  · rfl
  · exact (excludes C D P hB two (chart C D P hB rev short) h).elim

end
end DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SectorWord
