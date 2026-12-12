module

public import DiskCovering.N14.Lower.Classification.StrictCover
public import DiskCovering.Geometry.Radial.BoundaryPhase
public import DiskCovering.Geometry.Basic.Rotation

@[expose] public section

/-! A single physical rotation supplies the complete boundary angle domain.
The left endpoint of arc i is assigned to owner pred(i) and owner i, so that
anchor i has the original rod convention (owner i, owner i+1) after the
explicit owner shift. No symmetry of the competing cover is assumed. -/

namespace DiskCovering.N14.Lower.Classification
open Geometry.Basic (Rotation length length_le_of_sq_le vsub)

open scoped BigOperators
open Geometry.Rod.UnitDiskVoronoi Geometry.UnitDiskVoronoi
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle

noncomputable section

private theorem interval_increment_le {b : ℕ} (t : ℕ → ℝ) (A : ℝ)
    (hgap : ∀ i, i < b → t (i + 1) - t i ≤ A)
    (i d : ℕ) (hid : i + d ≤ b) :
    t (i + d) - t i ≤ (d : ℝ) * A := by
  induction d generalizing i with
  | zero => simp
  | succ d ih =>
      have hprev := ih i (by omega : i + d ≤ b)
      have hlast := hgap (i + d) (by omega)
      have he : i + (d + 1) = i + d + 1 := by omega
      rw [he]
      push_cast
      linarith

/-- All prefix and suffix bounds follow from the full gap domain. This
includes every zero gap and every closed endpoint needed by certificates. -/
theorem normalized_turn_bounds {b : ℕ} (t : ℕ → ℝ) (A : ℝ)
    (hperiod : t b = t 0 + 1)
    (hgap : ∀ i, i < b → t (i + 1) - t i ≤ A)
    (i : ℕ) (hi : i ≤ b) :
    (i : ℝ) * A - ((b : ℝ) * A - 1) ≤ t i - t 0 ∧
      t i - t 0 ≤ (i : ℝ) * A := by
  have hlo := interval_increment_le t A hgap i (b - i) (by omega)
  have hhi : t i - t 0 ≤ (i : ℝ) * A := by
    simpa only [Nat.zero_add] using
      interval_increment_le t A hgap 0 i (by simpa only [Nat.zero_add] using hi)
  have hsum : i + (b - i) = b := by omega
  have hcast : ((b - i : ℕ) : ℝ) = (b : ℝ) - (i : ℝ) := by
    exact Nat.cast_sub hi
  rw [hsum, hperiod, hcast] at hlo
  constructor <;> nlinarith

namespace ActualBoundaryData
open Geometry.Basic (Rotation length length_le_of_sq_le vsub)

variable {ρ : ℝ} (D : ActualBoundaryData ρ)

def previous (i : Fin D.boundaryCount) : Fin D.boundaryCount :=
  if hi : i.val = 0 then ⟨D.boundaryCount - 1, by have := D.cycle.count_pos; omega⟩
  else ⟨i.val - 1, by omega⟩

theorem next_previous (i : Fin D.boundaryCount) : D.cycle.next (D.previous i) = i := by
  apply Fin.ext
  by_cases hi : i.val = 0
  · have hb : D.boundaryCount - 1 + 1 = D.boundaryCount := by
      have := D.cycle.count_pos
      omega
    simp [previous, hi, Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next, hb]
  · have hv : i.val - 1 + 1 = i.val := by omega
    simp [previous, hi, Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next, hv,
      Nat.mod_eq_of_lt i.isLt]

theorem previous_next (i : Fin D.boundaryCount) : D.previous (D.cycle.next i) = i := by
  apply D.cycle.next_injective
  exact D.next_previous (D.cycle.next i)

def liftedTurn (k : ℕ) : ℝ :=
  if hk : k < D.boundaryCount + 1 then D.cycle.turns ⟨k, hk⟩ else 0

theorem liftedTurn_at (k : Fin (D.boundaryCount + 1)) :
    D.liftedTurn k.val = D.cycle.turns k := by
  simp only [liftedTurn, dite_eq_left k.isLt]

theorem liftedTurn_period :
    D.liftedTurn D.boundaryCount = D.liftedTurn 0 + 1 := by
  have hzero := D.liftedTurn_at ⟨0, by omega⟩
  have hlast := D.liftedTurn_at (Fin.last D.boundaryCount)
  change D.liftedTurn D.boundaryCount = _ at hlast
  rw [hlast, hzero]
  exact D.cycle.period

theorem liftedTurn_gap (i : Fin D.boundaryCount) :
    D.liftedTurn (i.val + 1) - D.liftedTurn i.val = D.responsibility i := by
  rw [show i.val + 1 = i.succ.val by rfl, D.liftedTurn_at i.succ,
    show i.val = i.castSucc.val by rfl, D.liftedTurn_at i.castSucc]
  rfl

/-- `angle` is in turns, matching `boundaryPoint`; multiply by 2*pi for
radian-valued energy expressions. -/
def angle (i : Fin D.boundaryCount) : ℝ :=
  D.liftedTurn i.val - D.liftedTurn 0

def frame (p : Point) : Point := rotatePoint (-D.liftedTurn 0) p

def centerFrame (i : Fin D.prepared.m) : Point := D.frame (D.prepared.center i)

def anchorFrame (i : Fin D.boundaryCount) : Point :=
  D.frame (boundaryPoint (D.cycle.turns i.castSucc))

def ownerFrame (i : Fin D.boundaryCount) : Point :=
  D.centerFrame (D.cycle.owner (D.previous i))

theorem anchorFrame_eq (i : Fin D.boundaryCount) :
    D.anchorFrame i = boundaryPoint (D.angle i) := by
  unfold anchorFrame frame angle
  rw [Geometry.Radial.BoundaryPhase.rotate_to_origin]
  have hi := D.liftedTurn_at i.castSucc
  change D.liftedTurn i.val = _ at hi
  rw [hi]

theorem first_anchorFrame :
    D.anchorFrame ⟨0, D.cycle.count_pos⟩ = (1, 0) := by
  rw [D.anchorFrame_eq]
  simp [angle, boundaryPoint]

theorem frame_sqDist (p q : Point) : sqDist (D.frame p) (D.frame q) = sqDist p q :=
  Geometry.Radial.BoundaryPhase.sqDist_rotatePoint (-D.liftedTurn 0) p q

theorem frame_length (p q : Point) :
    length (vsub (D.frame p) (D.frame q)) = length (vsub p q) :=
  length_vsub_rotatePoint (-D.liftedTurn 0) p q

/-- The exact same physical rotation acts on all sites and preserves the
whole unit-disk covering, not only the selected rods. -/
theorem frame_cover : covers D.prepared.m D.centerFrame ρ := by
  let t := -D.liftedTurn 0
  let Q : Rotation := ⟨Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t),
    Real.cos_sq_add_sin_sq _⟩
  have he : (fun i => Q.apply (D.prepared.center i)) = D.centerFrame := by
    funext i
    rfl
  rw [← he]
  exact (Q.covers_apply D.prepared.center ρ).2 D.prepared.cover

/-- The owner shift is explicit: anchor i belongs to owner pred(i) and i
in the unshifted cycle, hence to i and next(i) in `ownerFrame`. -/
theorem anchorFrame_rods (i : Fin D.boundaryCount) :
    length (vsub (D.anchorFrame i) (D.ownerFrame i)) ≤ ρ ∧
      length (vsub (D.anchorFrame i) (D.ownerFrame (D.cycle.next i))) ≤ ρ := by
  have hs := D.cycle.switch_eq_next_start (D.previous i)
  rw [D.next_previous] at hs
  have hr := (Geometry.Rod.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch_rods D.cycle) D.prepared.cover (D.previous i)
  rw [hs, D.next_previous] at hr
  constructor
  · unfold anchorFrame ownerFrame centerFrame
    rw [D.frame_length]
    exact length_le_of_sq_le D.prepared.cover.1 hr.1
  · unfold anchorFrame ownerFrame centerFrame
    rw [D.previous_next, D.frame_length]
    exact length_le_of_sq_le D.prepared.cover.1 hr.2

theorem faceFrame_rods (f : D.prepared.toPreparedCover.Face)
    {i : Fin D.prepared.m} (hi : i ∈ f.val) :
    length (vsub (D.frame (D.prepared.toPreparedCover.faceWitness f))
      (D.centerFrame i)) ≤ ρ := by
  unfold centerFrame
  rw [D.frame_length]
  exact length_le_of_sq_le D.prepared.cover.1 (D.actual_face_rods f hi)

theorem complete_angle_domain (hρ : ρ < radiusMajorant) :
    (∀ i : Fin D.boundaryCount, 0 < D.responsibility i ∧
      D.responsibility i ≤ responsibilityCap) ∧
    (∑ i, D.responsibility i) = 1 ∧
    ∀ i : Fin D.boundaryCount,
      (i.val : ℝ) * responsibilityCap -
          ((D.boundaryCount : ℝ) * responsibilityCap - 1) ≤ D.angle i ∧
      D.angle i ≤ (i.val : ℝ) * responsibilityCap := by
  refine ⟨fun i => ⟨D.responsibility_pos i, (D.responsibility_lt_cap hρ i).le⟩,
    D.responsibility_sum, ?_⟩
  intro i
  apply normalized_turn_bounds D.liftedTurn responsibilityCap D.liftedTurn_period
    (fun j hj => ?_) i.val i.isLt.le
  rw [D.liftedTurn_gap ⟨j, hj⟩]
  exact (D.responsibility_lt_cap hρ ⟨j, hj⟩).le

end ActualBoundaryData
end
end DiskCovering.N14.Lower.Classification
