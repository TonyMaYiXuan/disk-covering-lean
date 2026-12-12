module

public import DiskCovering.N27.Lower.B16.Elimination.Bundle00
meta import DiskCovering.N27.Lower.B16.Elimination.Bundle00
public import DiskCovering.N27.Lower.Residual.PhaseCyclicBounds
meta import DiskCovering.N27.Lower.Residual.PhaseCyclicBounds
public import DiskCovering.N27.Lower.Residual.ProjectionCover
meta import DiskCovering.N27.Lower.Residual.ProjectionCover

@[expose] public section


/-! The original B16[2245] four closed pieces use one physical geometry.
The remaining obligation is to check each piece's continuous certificate. -/
namespace DiskCovering.N27.Lower.B16.Elimination.Residual.B16CompoundCover
open DiskCovering.N27.Lower.Residual (Data Placement)
open DiskCovering.N27.Lower.Residual.PhaseLeaf DiskCovering.N27.Lower.Residual.SourcePathDomain DiskCovering.N27.Lower.Residual.ProjectionCover
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def alternative (i : Fin 4) : Data :=
  (b16CompoundAlternatives[i.val]?).getD b16CompoundReference

def vector (i : Fin 3) : QVec 15 :=
  DiskCovering.N27.Lower.Residual.SourcePhysical.frequency ((b16CompoundCuts i).left, (b16CompoundCuts i).right)

def rootBox : Box 3 := fun _ => ⟨0, 1⟩

def box1 : Box 3 := rightBox rootBox 0 (b16CompoundCuts 0).upper
def box2 : Box 3 := rightBox box1 1 (b16CompoundCuts 1).upper

def pieceBox : Fin 4 → Box 3 := ![
  leftBox rootBox 0 (b16CompoundCuts 0).upper,
  leftBox box1 1 (b16CompoundCuts 1).upper,
  leftBox box2 2 (b16CompoundCuts 2).upper,
  rightBox box2 2 (b16CompoundCuts 2).upper]

def tree : Tree 3 (Fin 4) :=
  .split 0 (b16CompoundCuts 0).upper (.leaf 0)
    (.split 1 (b16CompoundCuts 1).upper (.leaf 1)
      (.split 2 (b16CompoundCuts 2).upper (.leaf 2) (.leaf 3)))

def leafCheck (box : Box 3) (i : Fin 4) : Bool :=
  decide (∀ j, box j = pieceBox i j)

theorem tree_checked : tree.check b16CompoundReference.geometry
    (fun i => (alternative i).geometry) leafCheck rootBox = true := by native_decide

theorem left_zero (i : Fin 3) : (b16CompoundCuts i).left = 0 := by
  fin_cases i <;> decide +kernel

noncomputable section

theorem root_domain (x : RVec 15) (hcyclic : DiskCovering.N27.Lower.Residual.SourcePathDomain.Cyclic.Domain (DiskCovering.N27.Lower.Residual.SourcePhysical.turns x)) :
    Domain vector rootBox x := by
  intro i
  have h := DiskCovering.N27.Lower.Residual.SourcePathDomain.Cyclic.coordinate_bounds DiskCovering.N27.Lower.Residual.SourcePathDomain.Cyclic.check_sixteen (DiskCovering.N27.Lower.Residual.SourcePhysical.turns x)
    hcyclic (by rfl) (b16CompoundCuts i).right
  have hz : DiskCovering.N27.Lower.Residual.SourcePhysical.turns x (b16CompoundCuts i).left = 0 := by
    rw [left_zero i]
    rfl
  simp only [rootBox, DiskCovering.Exact.Interval.Contains, vector, Rat.cast_zero, Rat.cast_one]
  rw [DiskCovering.N27.Lower.Residual.SourcePhysical.frequency_dot, hz, sub_zero]
  exact h

/-- Each branch keeps its own weight, but all four branches use the same
actual centers, anchors, witnesses and closed boundary points. -/
theorem exclude_of_pieces {actualCount : ℕ} (C : Fin actualCount → Point)
    (p : Placement actualCount) (s : ℝ)
    (hp : p.Premises b16CompoundReference C s)
    (hleaves : ∀ (i : Fin 4) (x : RVec 15), p.Premises (alternative i) C s →
      Domain vector (pieceBox i) x → False)
    (x : RVec 15) (hcyclic : DiskCovering.N27.Lower.Residual.SourcePathDomain.Cyclic.Domain (DiskCovering.N27.Lower.Residual.SourcePhysical.turns x)) : False := by
  apply DiskCovering.N27.Lower.Residual.ProjectionCover.Tree.check_sound vector b16CompoundReference.geometry
    (fun i => (alternative i).geometry) leafCheck (fun _ => True) ?_
    tree rootBox x tree_checked (root_domain x hcyclic) trivial
  intro box i hgeometry hcheck y hy _
  have hbox : box = pieceBox i := by
    funext j
    exact (of_decide_eq_true hcheck) j
  have hp' : p.Premises (alternative i) C s :=
    DiskCovering.N27.Lower.Residual.Placement.transport_full b16CompoundReference_full hgeometry.symm hp
  exact hleaves i y hp' (by simpa only [hbox] using hy)


end
end DiskCovering.N27.Lower.B16.Elimination.Residual.B16CompoundCover
