module

public import DiskCovering.Geometry.Rod.CyclicBoundaryFrame
public import DiskCovering.Exact.Root.ClosedBox

@[expose] public section

namespace DiskCovering.Geometry.Basic.CyclicRepresentative
open Exact.Root (DifferenceBounds)

open Rod.BoundaryPhase Radial.BoundaryPhase

variable {b : Nat}

def sourceAnchor (frame : CyclicMap b) (i : Fin b) : Fin b :=
  ⟨frame.index i, frame.index_lt i⟩

def wrap (frame : CyclicMap b) (i : Fin b) : ℚ :=
  if frame.reversed then (if frame.shift.val < i.val then 1 else 0)
  else (if b ≤ frame.shift.val + i.val then 1 else 0)

noncomputable def turns (frame : CyclicMap b) (source : Fin b → ℝ) (i : Fin b) : ℝ :=
  frame.turn (fun j => source ⟨j % b, Nat.mod_lt _ (Nat.zero_lt_of_lt frame.shift.isLt)⟩) i

noncomputable def placement {V W : Type*} (frame : CyclicMap b) (source : Fin b → ℝ)
    (nodeMap : W → V) (point : V → Point) (v : W) : Point :=
  frame.frame (fun j => source ⟨j % b, Nat.mod_lt _ (Nat.zero_lt_of_lt frame.shift.isLt)⟩)
    (point (nodeMap v))

/-- The certificate's node map must use the cyclic frame's source anchor on
the boundary. Interior nodes and witnesses use this same node map in `rod`. -/
theorem anchor {V W : Type*} (frame : CyclicMap b) (source : Fin b → ℝ)
    (nodeMap : W → V) (point : V → Point) (sourceAnchors : Fin b → V) (targetAnchors : Fin b → W)
    (onAnchors : ∀ i, nodeMap (targetAnchors i) = sourceAnchors (sourceAnchor frame i))
    (actual : ∀ i, point (sourceAnchors i) = DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint (source i)) (i : Fin b) :
    placement frame source nodeMap point (targetAnchors i) =
      DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint (turns frame source i) := by
  rw [placement, onAnchors, actual]
  simpa only [sourceAnchor, Fin.mk.injEq, Nat.mod_eq_of_lt (frame.index_lt i), turns] using
    frame.frame_point
      (fun j => source ⟨j % b, Nat.mod_lt _ (Nat.zero_lt_of_lt frame.shift.isLt)⟩) i

theorem rod {V W : Type*} (frame : CyclicMap b) (source : Fin b → ℝ)
    (nodeMap : W → V) (point : V → Point) (u v : W) :
    sqDist (placement frame source nodeMap point u) (placement frame source nodeMap point v) =
      sqDist (point (nodeMap u)) (point (nodeMap v)) :=
  frame.frame_sqDist _ _ _

def bound (frame : CyclicMap b) (matrix : Fin b → Fin b → ℚ) (i j : Fin b) : ℚ :=
  (if frame.reversed then matrix (sourceAnchor frame j) (sourceAnchor frame i)
    else matrix (sourceAnchor frame i) (sourceAnchor frame j)) + (wrap frame j - wrap frame i)

def checkMatrix (frame : CyclicMap b) (source target : Fin b → Fin b → ℚ) : Bool :=
  (List.finRange b).all fun i => (List.finRange b).all fun j => decide (bound frame source i j ≤ target i j)

theorem checkMatrix_iff (frame : CyclicMap b) (source target : Fin b → Fin b → ℚ) :
    checkMatrix frame source target = true ↔ ∀ i j, bound frame source i j ≤ target i j := by
  simp [checkMatrix, List.all_eq_true]

/-- The bound on a target pair uses the same frame that moves its anchorNode. -/
theorem difference_le_bound (frame : CyclicMap b) (source : Fin b → Fin b → ℚ)
    (θ : Fin b → ℝ)
    (holds : DifferenceBounds (fun i j => (source i j : ℝ)) θ) (i j : Fin b) :
    turns frame θ j - turns frame θ i ≤ (bound frame source i j : ℝ) := by
  have phase (k : Fin b) : turns frame θ k =
      (if frame.reversed then θ frame.shift - θ (sourceAnchor frame k)
        else θ (sourceAnchor frame k) - θ frame.shift) + (wrap frame k : ℝ) := by
    unfold turns Rod.BoundaryPhase.CyclicMap.turn sourceAnchor wrap
    simp only [Nat.mod_eq_of_lt frame.shift.isLt, Nat.mod_eq_of_lt (frame.index_lt k)]
    cases frame.reversed <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
      split_ifs <;> norm_num
  rw [phase i, phase j]
  cases h : frame.reversed
  · have hij := holds (sourceAnchor frame i) (sourceAnchor frame j)
    simp only [bound, h, Bool.false_eq_true, ite_false, Rat.cast_add, Rat.cast_sub]
    linarith
  · have hji := holds (sourceAnchor frame j) (sourceAnchor frame i)
    simp only [bound, h, ite_true, Rat.cast_add, Rat.cast_sub]
    linarith

/-- The checked comparison covers every target pair, with the reversed
indices and turn offsets from the very frame that moved the points. -/
theorem matrix_sound (frame : CyclicMap b) (source target : Fin b → Fin b → ℚ)
    (θ : Fin b → ℝ) (checked : checkMatrix frame source target = true)
    (holds : DifferenceBounds (fun i j => (source i j : ℝ)) θ) :
    DifferenceBounds (fun i j => (target i j : ℝ)) (turns frame θ) := by
  intro i j
  have row := List.all_eq_true.mp checked i (List.mem_finRange i)
  have cmp : bound frame source i j ≤ target i j :=
    of_decide_eq_true (List.all_eq_true.mp row j (List.mem_finRange j))
  apply le_trans _ (show (bound frame source i j : ℝ) ≤ (target i j : ℝ) by exact_mod_cast cmp)
  exact difference_le_bound frame source θ holds i j

/-- Assemble all three parts with the same placement and turn vector.
The original-row incidence proof supplies `rodBounds` on the images of
the representative's endpoints under this same node map. -/
theorem transport {V W E : Type*} (frame : CyclicMap b)
    (θ : Fin b → ℝ) (point : V → Point) (nodeMap : W → V)
    (sourceAnchors : Fin b → V) (targetAnchors : Fin b → W) (edges : E → W × W) (ρ : ℝ)
    (source target : Fin b → Fin b → ℚ)
    (onAnchors : ∀ i, nodeMap (targetAnchors i) = sourceAnchors (sourceAnchor frame i))
    (actual : ∀ i, point (sourceAnchors i) = DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint (θ i))
    (rodBounds : ∀ e, sqDist (point (nodeMap (edges e).1)) (point (nodeMap (edges e).2)) ≤ ρ ^ 2)
    (checked : checkMatrix frame source target = true)
    (holds : DifferenceBounds (fun i j => (source i j : ℝ)) θ) :
    (∀ i, placement frame θ nodeMap point (targetAnchors i) =
      DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint (turns frame θ i)) ∧
    (∀ e, sqDist (placement frame θ nodeMap point (edges e).1)
      (placement frame θ nodeMap point (edges e).2) ≤ ρ ^ 2) ∧
    DifferenceBounds (fun i j => (target i j : ℝ)) (turns frame θ) := by
  refine ⟨anchor frame θ nodeMap point sourceAnchors targetAnchors onAnchors actual, ?_,
    matrix_sound frame source target θ checked holds⟩
  intro e
  rw [rod]
  exact rodBounds e

/-- The target certificate reads these positions, angles and original rods
together. The distinguished anchor is normalized by the same cyclic map. -/
structure Realization {V E : Type*} (anchorNode : Fin b → V) (edges : E → V × V) (ρ : ℝ) where
  point : V → Point
  theta : Fin b → ℝ
  origin : ∀ i, i.val = 0 → theta i = 0
  anchors : ∀ i, point (anchorNode i) = DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint (theta i)
  rods : ∀ e, sqDist (point (edges e).1) (point (edges e).2) ≤ ρ ^ 2

theorem Realization.base {V E : Type*} {anchorNode : Fin b → V} {edges : E → V × V} {ρ : ℝ}
    (P : Realization anchorNode edges ρ) (i : Fin b) (zero : i.val = 0) :
    P.point (anchorNode i) = (1, 0) := by
  rw [P.anchors, P.origin i zero]
  simp [DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint]

theorem Realization.rod_length {V E : Type*} {anchorNode : Fin b → V} {edges : E → V × V} {ρ : ℝ}
    (P : Realization anchorNode edges ρ) (nonneg : 0 ≤ ρ) (e : E) :
    length (vsub (P.point (edges e).1) (P.point (edges e).2)) ≤ ρ :=
  length_le_of_sq_le nonneg (P.rods e)

/-- Construct the target model and its complete matrix domain together.
The rod correspondence is expressed on the source placement before applying
the frame, so the target geometry and its certificate share every endpoint. -/
noncomputable def ofChecked {V W E : Type*} (frame : CyclicMap b)
    (θ : Fin b → ℝ) (point : V → Point) (nodeMap : W → V)
    (sourceAnchors : Fin b → V) (targetAnchors : Fin b → W) (edges : E → W × W) (ρ : ℝ)
    (source target : Fin b → Fin b → ℚ)
    (onAnchors : ∀ i, nodeMap (targetAnchors i) = sourceAnchors (sourceAnchor frame i))
    (actual : ∀ i, point (sourceAnchors i) = DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint (θ i))
    (rodBounds : ∀ e, sqDist (point (nodeMap (edges e).1)) (point (nodeMap (edges e).2)) ≤ ρ ^ 2)
    (checked : checkMatrix frame source target = true)
    (holds : DifferenceBounds (fun i j => (source i j : ℝ)) θ) :
    {P : Realization targetAnchors edges ρ // DifferenceBounds (fun i j => (target i j : ℝ)) P.theta} := by
  have facts := transport frame θ point nodeMap sourceAnchors targetAnchors edges ρ source target
    onAnchors actual rodBounds checked holds
  refine ⟨⟨placement frame θ nodeMap point, turns frame θ, ?_, facts.1, facts.2.1⟩, facts.2.2⟩
  intro i zero
  unfold turns
  rw [zero, Rod.BoundaryPhase.CyclicMap.turn_zero]

end DiskCovering.Geometry.Basic.CyclicRepresentative
