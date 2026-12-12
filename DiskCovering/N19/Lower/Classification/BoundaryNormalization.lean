module

public import DiskCovering.N19.Lower.Classification.PositiveCycle
public import DiskCovering.Geometry.Radial.BoundaryPhase
public import DiskCovering.N19.Lower.Geometry.PreparedCoverIsometry

@[expose] public section

/-!
The actual site bijection and single rotation used by RawCircle.
Boundary labels retain the original cyclic owner order; interior labels
enumerate the complete original interior set.  The seam is moved to angle
zero by one common rotation of sites, witnesses and all boundary points.
-/

namespace DiskCovering.N19.Lower.Classification.BoundaryNormalization
open DiskCovering.N19.Lower.Geometry (boundaryCell_isometry voronoiCell_isometry)
open DiskCovering.Geometry.Basic (PerturbationCurve PreparedRadialCover Rotation cross vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell unitBoundaryCells)

open DiskCovering.N19.Lower.Classification.Model DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
noncomputable section

variable {n : ℕ} {ρ : ℝ} (C : PreparedRadialCover n ρ)
  (P : BoundaryCycle C.center)

def innerCount : ℕ := (interiorSites C.center).card

def oldLabel (i : Fin (P.count + innerCount C)) : Fin C.m :=
  if hi : i.val < P.count then P.owner ⟨i.val, hi⟩
  else ((interiorSites C.center).equivFin.symm
    ⟨i.val - P.count, by have := i.isLt; change i.val - P.count < innerCount C; omega⟩).val

theorem oldLabel_boundary (i : Fin P.count) :
    oldLabel C P (boundaryIndex P.count (innerCount C) i) = P.owner i := by
  simp [oldLabel, boundaryIndex, i.isLt]

theorem oldLabel_inner (i : Fin (innerCount C)) :
    oldLabel C P (innerIndex P.count (innerCount C) i) =
      ((interiorSites C.center).equivFin.symm i).val := by
  simp [oldLabel, innerIndex, Nat.not_lt.mpr (Nat.le_add_right _ _)]
  congr 1

theorem oldLabel_boundary_iff (i : Fin (P.count + innerCount C)) :
    oldLabel C P i ∈ unitBoundaryCells C.center ↔ i.val < P.count := by
  classical
  by_cases hi : i.val < P.count
  · simp only [oldLabel, dite_eq_left hi]
    exact iff_of_true ((P.owner_range _).mpr ⟨⟨i.val, hi⟩, rfl⟩) hi
  · have hmem := ((interiorSites C.center).equivFin.symm
        ⟨i.val - P.count, by have := i.isLt; change i.val - P.count < innerCount C; omega⟩).prop
    have hnot := mem_interiorSites.mp hmem
    simpa only [oldLabel, dite_eq_right hi] using iff_of_false hnot hi

theorem oldLabel_injective : Function.Injective (oldLabel C P) := by
  intro i j hij
  have hsame : i.val < P.count ↔ j.val < P.count := by
    rw [← oldLabel_boundary_iff C P i, ← oldLabel_boundary_iff C P j, hij]
  by_cases hi : i.val < P.count
  · have hj := hsame.mp hi
    simp only [oldLabel, dite_eq_left hi, dite_eq_left hj] at hij
    have he := congrArg Fin.val (P.owner_injective hij)
    exact Fin.ext he
  · have hj : ¬ j.val < P.count := fun h => hi (hsame.mpr h)
    simp only [oldLabel, dite_eq_right hi, dite_eq_right hj] at hij
    have he := (interiorSites C.center).equivFin.symm.injective (Subtype.ext hij)
    have hv := congrArg Fin.val he
    apply Fin.ext
    have hi' := i.isLt
    have hj' := j.isLt
    dsimp only at hv
    omega

theorem oldLabel_surjective : Function.Surjective (oldLabel C P) := by
  intro i
  by_cases hi : i ∈ unitBoundaryCells C.center
  · obtain ⟨j, hj⟩ := (P.owner_range i).mp hi
    exact ⟨boundaryIndex P.count (innerCount C) j,
      (oldLabel_boundary C P j).trans hj⟩
  · have hI : i ∈ interiorSites C.center := mem_interiorSites.mpr hi
    let j : Fin (innerCount C) := (interiorSites C.center).equivFin ⟨i, hI⟩
    refine ⟨innerIndex P.count (innerCount C) j, ?_⟩
    rw [oldLabel_inner]
    exact congrArg Subtype.val ((interiorSites C.center).equivFin.symm_apply_apply ⟨i, hI⟩)

def labels : Fin (P.count + innerCount C) ≃ Fin C.m :=
  Equiv.ofBijective (oldLabel C P) ⟨oldLabel_injective C P, oldLabel_surjective C P⟩

theorem labels_card : P.count + innerCount C = C.m := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (labels C P)

def seam : ℝ := P.turns ⟨0, by omega⟩

def rotation : Rotation := DiskCovering.N19.Lower.Geometry.Rotation.ofTurn (-seam C P)

def normalized : PreparedRadialCover n ρ := (DiskCovering.N19.Lower.Geometry.PreparedRadialCover.isometric C) (labels C P) (rotation C P)

theorem normalized_center (i : Fin (P.count + innerCount C)) :
    (normalized C P).center i = (rotation C P).apply (C.center (oldLabel C P i)) := rfl

theorem boundary_label_iff (i : Fin (P.count + innerCount C)) :
    i ∈ unitBoundaryCells (normalized C P).center ↔ i.val < P.count := by
  change i ∈ unitBoundaryCells (fun j : Fin (P.count + innerCount C) =>
    (rotation C P).apply (C.center ((labels C P) j))) ↔ _
  rw [boundaryCell_isometry C.center (labels C P) (rotation C P) i]
  change oldLabel C P i ∈ unitBoundaryCells C.center ↔ _
  exact oldLabel_boundary_iff C P i

theorem interior_label_iff (i : Fin (P.count + innerCount C)) :
    i ∈ interiorSites (normalized C P).center ↔ P.count ≤ i.val := by
  change i ∈ interiorSites (fun j : Fin (P.count + innerCount C) =>
    (rotation C P).apply (C.center ((labels C P) j))) ↔ _
  rw [mem_interiorSites, boundaryCell_isometry C.center (labels C P) (rotation C P) i]
  change (oldLabel C P i ∉ unitBoundaryCells C.center) ↔ _
  rw [oldLabel_boundary_iff C P i]
  exact not_lt

theorem normalized_nonzero (hzero : ∀ i, C.center i ≠ (0, 0)) :
    ∀ i, (normalized C P).center i ≠ (0, 0) := by
  intro i hi
  apply hzero (oldLabel C P i)
  apply (DiskCovering.N19.Lower.Geometry.Rotation.apply_injective (rotation C P))
  rw [DiskCovering.N19.Lower.Geometry.Rotation.apply_zero]
  exact (normalized_center C P i).symm.trans hi

theorem normalized_origin_generic
    (hline : ∀ i j, i ≠ j → orientation (0, 0) (C.center i) (C.center j) ≠ 0) :
    ∀ i j, i ≠ j → orientation (0, 0)
      ((normalized C P).center i) ((normalized C P).center j) ≠ 0 := by
  intro i j hij
  have he : orientation (0, 0) ((normalized C P).center i) ((normalized C P).center j) =
      orientation (0, 0) (C.center (oldLabel C P i)) (C.center (oldLabel C P j)) := by
    change orientation (0, 0) ((rotation C P).apply (C.center (oldLabel C P i)))
        ((rotation C P).apply (C.center (oldLabel C P j))) = _
    simpa only [DiskCovering.N19.Lower.Geometry.Rotation.apply_zero, orientation,
      DiskCovering.Geometry.Basic.PerturbationCurve.orientation, cross, vsub, sub_zero] using
      (DiskCovering.N19.Lower.Geometry.Rotation.orientation_apply (rotation C P)) (0, 0)
        (C.center (oldLabel C P i)) (C.center (oldLabel C P j))
  rw [he]
  exact hline _ _ ((oldLabel_injective C P).ne hij)

def cycle : BoundaryCycle (normalized C P).center where
  count := P.count
  count_pos := P.count_pos
  turns := fun i => P.turns i - seam C P
  turns_strict := fun _ _ hij => sub_lt_sub_right (P.turns_strict hij) _
  period := by
    change P.turns (Fin.last P.count) - seam C P =
      (P.turns ⟨0, by omega⟩ - seam C P) + 1
    rw [P.period]
    ring
  owner := boundaryIndex P.count (innerCount C)
  owner_injective := by
    intro i j hij
    have hv : (boundaryIndex P.count (innerCount C) i).val =
        (boundaryIndex P.count (innerCount C) j).val := congrArg Fin.val hij
    exact Fin.ext hv
  owner_range := by
    intro i
    let idx : Fin (P.count + innerCount C) := i
    change idx ∈ unitBoundaryCells (fun j : Fin (P.count + innerCount C) =>
      (rotation C P).apply (C.center ((labels C P) j))) ↔
        ∃ k, boundaryIndex P.count (innerCount C) k = idx
    rw [boundaryCell_isometry C.center (labels C P) (rotation C P) idx]
    change oldLabel C P idx ∈ unitBoundaryCells C.center ↔ _
    rw [oldLabel_boundary_iff C P idx]
    constructor
    · intro hi
      exact ⟨⟨idx.val, hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.isLt
  owns_arc := by
    intro i u hu
    have hold := P.owns_arc i (u + seam C P)
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hlabel : (labels C P) (boundaryIndex P.count (innerCount C) i) = P.owner i := by
      change oldLabel C P (boundaryIndex P.count (innerCount C) i) = P.owner i
      exact oldLabel_boundary C P i
    have hrot := (voronoiCell_isometry C.center (labels C P) (rotation C P)
      (boundaryIndex P.count (innerCount C) i) (boundaryPoint (u + seam C P))).mpr
      (by rw [hlabel]; exact hold)
    have hpoint : (rotation C P).apply (boundaryPoint (u + seam C P)) =
        boundaryPoint u := by
      change rotatePoint (-seam C P) (boundaryPoint (u + seam C P)) = boundaryPoint u
      rw [DiskCovering.Geometry.Radial.BoundaryPhase.rotate_to_origin, add_sub_cancel_right]
    change VoronoiCell (fun j : Fin (P.count + innerCount C) =>
      (rotation C P).apply (C.center ((labels C P) j)))
        (boundaryIndex P.count (innerCount C) i) (boundaryPoint u)
    simpa only [hpoint] using hrot

theorem cycle_first : (cycle C P).turns ⟨0, by omega⟩ = 0 := by
  change P.turns ⟨0, by omega⟩ - seam C P = 0
  simp only [seam, sub_self]

theorem cycle_last : (cycle C P).turns (Fin.last P.count) = 1 := by
  change P.turns (Fin.last P.count) - seam C P = 1
  rw [P.period]
  simp only [seam, add_sub_cancel_left]

def angles : Fin (P.count + 1) → ℝ := fun i => 2 * Real.pi * (cycle C P).turns i

theorem angles_first : angles C P ⟨0, by omega⟩ = 0 := by
  change 2 * Real.pi * (P.turns ⟨0, by omega⟩ - seam C P) = 0
  simp only [seam, sub_self, mul_zero]

theorem angles_last : angles C P (Fin.last P.count) = 2 * Real.pi := by
  change 2 * Real.pi * (P.turns (Fin.last P.count) - seam C P) = 2 * Real.pi
  rw [P.period]
  simp only [seam, add_sub_cancel_left, mul_one]

theorem angles_strictMono : StrictMono (angles C P) := by
  intro i j hij
  exact mul_lt_mul_of_pos_left ((cycle C P).turns_strict hij) (by positivity)

theorem responsibility_eq (i : Fin P.count) :
    responsibility (angles C P) i = (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare (cycle C P)) i := by
  change (2 * Real.pi * (cycle C P).turns i.succ -
      2 * Real.pi * (cycle C P).turns i.castSucc) / (2 * Real.pi) =
    (cycle C P).turns i.succ - (cycle C P).turns i.castSucc
  field_simp [Real.pi_ne_zero]

theorem unitPoint_left (i : Fin P.count) :
    unitPoint (leftAngle (angles C P) i) =
      boundaryPoint ((cycle C P).turns i.castSucc) := rfl

theorem unitPoint_right (i : Fin P.count) :
    unitPoint (rightAngle (angles C P) i) =
      boundaryPoint ((cycle C P).turns i.succ) := rfl

/-- Full nearest responsibility, including both endpoints of every arc. -/
theorem responsibility_nearest (i : Fin P.count) (θ : ℝ)
    (hl : leftAngle (angles C P) i ≤ θ)
    (hr : θ ≤ rightAngle (angles C P) i) :
    ∀ j, sqDist (unitPoint θ) ((normalized C P).center
      (boundaryIndex P.count (innerCount C) i)) ≤
      sqDist (unitPoint θ) ((normalized C P).center j) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have harg : θ / (2 * Real.pi) ∈ Set.Icc
      ((cycle C P).turns i.castSucc) ((cycle C P).turns i.succ) := by
    constructor
    · apply (le_div_iff₀ hpi).mpr
      change 2 * Real.pi * (cycle C P).turns i.castSucc ≤ θ at hl
      linarith
    · apply (div_le_iff₀ hpi).mpr
      change θ ≤ 2 * Real.pi * (cycle C P).turns i.succ at hr
      linarith
  have h := ((cycle C P).owns_arc i _ harg).2
  have hp : boundaryPoint (θ / (2 * Real.pi)) = unitPoint θ := by
    unfold boundaryPoint unitPoint
    congr 1 <;> field_simp
  change ∀ j, sqDist (unitPoint θ) ((normalized C P).center ((cycle C P).owner i)) ≤
    sqDist (unitPoint θ) ((normalized C P).center j)
  simpa only [hp] using h

end
end DiskCovering.N19.Lower.Classification.BoundaryNormalization
