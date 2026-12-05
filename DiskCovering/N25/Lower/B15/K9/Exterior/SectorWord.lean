module

public import DiskCovering.N25.Lower.B15.K9.Exterior.WindowProgram

@[expose] public section

/-! Recover the six- and eight-rod window layout from the original gap word,
an outer boundary frame and the two finite central edge sets. -/

namespace DiskCovering.N25.B15.NineExterior.SectorWord

open Classification CentralPatchBoundary SwitchPaths WindowReplay WindowProgram SupportOrder
open scoped BigOperators

def first (s : Fin 9 → Fin 15) (rev : Bool) (j : Fin 9) : Fin 15 :=
  if rev then s j else s (prevShell j)

def last (s : Fin 9 → Fin 15) (rev : Bool) (j : Fin 9) : Fin 15 :=
  if rev then s (prevShell j) else s j

theorem gap (s : Fin 9 → Fin 15) (rev : Bool) (j : Fin 9) :
    PhysicalWord.word s rev j=Arc.position (first s rev j) (last s rev j) := by
  have := (s 8).isLt
  have := (s j).isLt
  have := (s (prevShell j)).isLt
  cases rev <;> simp [PhysicalWord.word,PhysicalWord.coordinate,Arc.position,first,last] <;> omega

theorem end_point (s : Fin 9 → Fin 15) (rev : Bool) (j : Fin 9) :
    Arc.point (first s rev j) (PhysicalWord.word s rev j)=last s rev j := by rw [gap,Arc.point_position]

def endpoint (m : BoundaryPhase.CyclicMap 15) (w : Word) (i : Fin 9) : Fin 15 :=
  ⟨m.index (fanEnd w i).val,m.index_lt _⟩

def layout (w : Word) (m : BoundaryPhase.CyclicMap 15)
    (chords : Finset NineCore.Edge) (hub : Finset Nat) : Layout where
  first := first (endpoint m w) m.reversed
  steps := w
  linked i j := decide (NineCore.Adj chords hub (NineCore.shellVertex i) (NineCore.shellVertex j))

noncomputable section
variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
    (P : NineCore.Actual.Parameters C) (hB : C.boundary.count=15)

theorem prior (j : Fin 9) :
    PhysicalWord.edge C D P (prevShell j)=VoronoiAnnulusLink.previous D (PhysicalWord.edge C D P j) := by
  apply (finRotate D.size).injective
  rw [VoronoiAnnulusLink.next_previous,←PhysicalWord.edge_next]
  apply congrArg (PhysicalWord.edge C D P)
  apply Fin.ext
  have := j.isLt
  change ((j.val+8)%9+1)%9=j.val
  omega

theorem lift_point (a : Fin 15) (n : Nat) :
    Arc.point (original C hB a) n=original C hB (Arc.point a n) := by
  apply Fin.ext
  simp only [original,Arc.point,Fin.val_cast,Fin.val_mk,hB]

def raw (rev : Bool) (short : ∀j,PhysicalWord.word (PhysicalWord.supporter C D P hB) rev j≤4)
    (i : Fin D.size) : Sector C D i := by
  let j := Fin.cast (NineCore.Actual.boundary_size C D P) i
  let s := PhysicalWord.supporter C D P hB
  have eqn : PhysicalWord.edge C D P j=i := Fin.ext rfl
  have labels (k : Fin 9) : original C hB (s k)=C.centralSupporter D (PhysicalWord.edge C D P k) :=
    Fin.ext rfl
  refine ⟨original C hB (first s rev j),PhysicalWord.word s rev j,short j,?_⟩
  rw [lift_point,end_point]
  cases rev
  · left
    simp only [first,last,Bool.false_eq_true,ite_false,labels,prior,eqn]
    exact ⟨trivial,trivial⟩
  · right
    simp only [first,last,ite_true,labels,prior,eqn]
    exact ⟨trivial,trivial⟩

theorem chart (rev : Bool) (short : ∀j,PhysicalWord.word (PhysicalWord.supporter C D P hB) rev j≤4) :
    let s := PhysicalWord.supporter C D P hB
    Attached C D P (raw C D P hB rev short)
      (layout (PhysicalWord.word s rev) (PhysicalWord.order s rev)
        (NineCore.Actual.chords C D P) (NineCore.Actual.neighbors C D P)) := by
  dsimp only
  let s := PhysicalWord.supporter C D P hB
  have endpoints : endpoint (PhysicalWord.order s rev) (PhysicalWord.word s rev)=s := by
    funext i
    apply Fin.ext
    exact PhysicalWord.original_end s rev i
  constructor
  · intro i
    have hcast : Fin.cast (NineCore.Actual.boundary_size C D P) (PhysicalWord.edge C D P i) = i := Fin.ext rfl
    change (first (endpoint (PhysicalWord.order s rev) (PhysicalWord.word s rev))
      (PhysicalWord.order s rev).reversed i).val =
      (original C hB (first s rev (Fin.cast (NineCore.Actual.boundary_size C D P)
        (PhysicalWord.edge C D P i)))).val
    rw [endpoints,hcast]
    rfl
  · intro i
    rfl
  · intro i j e
    dsimp only [layout] at e
    have adj : NineCore.Adj (NineCore.Actual.chords C D P) (NineCore.Actual.neighbors C D P)
        (NineCore.shellVertex i) (NineCore.shellVertex j) := of_decide_eq_true e
    have h := (NineCore.Actual.actual_adjacency C D P (NineCore.shellVertex i) (NineCore.shellVertex j)).mp adj
    change UnitDiskVoronoi.VoronoiAdjacent C.center (NineCore.Actual.label C D P (NineCore.shellVertex i))
      (NineCore.Actual.label C D P (NineCore.shellVertex j)) at h
    simpa only [NineCore.Actual.label_shell,NineCore.Actual.shellLabel,
      GeneralCentralCoreActual.shellLabel,PhysicalWord.edge] using h

/-- A finite circuit may now be evaluated directly from a candidate model.
The geometry supplies its actual word and original central graph explicitly. -/
theorem component (two : TwoSteps C) :
    let s := PhysicalWord.supporter C D P hB
    ∃ rev, (∑ j, PhysicalWord.word s rev j)=15 ∧ (∀j,PhysicalWord.word s rev j≤4) ∧
      fails (program (layout (PhysicalWord.word s rev) (PhysicalWord.order s rev)
        (NineCore.Actual.chords C D P) (NineCore.Actual.neighbors C D P)))=false := by
  dsimp only
  obtain ⟨rev,total,short,_⟩ := PhysicalWord.ordered_word C D P hB
  refine ⟨rev,total,short,?_⟩
  let src := PhysicalWord.supporter C D P hB
  cases h : fails (program (layout (PhysicalWord.word src rev) (PhysicalWord.order src rev)
      (NineCore.Actual.chords C D P) (NineCore.Actual.neighbors C D P)))
  · rfl
  · exact (excludes C D P hB two (chart C D P hB rev short) h).elim

end
end DiskCovering.N25.B15.NineExterior.SectorWord
