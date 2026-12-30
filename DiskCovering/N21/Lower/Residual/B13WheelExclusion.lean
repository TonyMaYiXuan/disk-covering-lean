module

public import DiskCovering.N21.Lower.Residual.B13WheelExclusion.Checks
meta import DiskCovering.N21.Lower.Residual.B13WheelExclusion.Checks
public import DiskCovering.N21.Lower.Residual.PhysicalGraphs
meta import DiskCovering.N21.Lower.Residual.PhysicalGraphs

@[expose] public section

/-! Complete finite wheel-family gates with the original physical labels.
Lean runs the finite checks while compiling this module. -/

namespace DiskCovering.N21.Lower.Residual.B13WheelExclusion

open scoped BigOperators
open DiskCovering.N21.Lower.Residual.B13WheelData DiskCovering.N21.Lower.Residual.B13WheelExclusion.B13WheelData

def bigSteps (j : Fin 396) (i : Fin 7) : ℕ :=
  (DiskCovering.N21.Lower.Residual.B13WheelData.Bigfan.steps.getD j.val #[]).getD i.val 0

def earSteps (j : Fin 3) (i : Fin 7) : ℕ :=
  (DiskCovering.N21.Lower.Residual.B13WheelData.OuterEar.steps.getD j.val #[]).getD i.val 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bigfan_maps_complete : ∀ steps : Fin 7 → Fin 4,
    (steps 0).val = 3 → (∑ i, (steps i).val) = 13 →
    6 ≤ (Finset.univ.filter (fun i => 0 < (steps i).val)).card →
    ∃ j : Fin 396, ∀ i, bigSteps j i = (steps i).val := by
  native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bigfan_rods_binding : ∀ (j : Fin 396) (k : Fin 77),
    ((DiskCovering.N21.Lower.Residual.B13WheelData.Bigfan.rods j k).1.val, (DiskCovering.N21.Lower.Residual.B13WheelData.Bigfan.rods j k).2.val) =
      DiskCovering.N21.Lower.Residual.PhysicalGraphs.wheelRod (bigSteps j) none k.val := by
  native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ear_rods_binding : ∀ (j : Fin 3) (k : Fin 74),
    ((DiskCovering.N21.Lower.Residual.B13WheelData.OuterEar.rods j k).1.val, (DiskCovering.N21.Lower.Residual.B13WheelData.OuterEar.rods j k).2.val) =
      DiskCovering.N21.Lower.Residual.PhysicalGraphs.wheelRod (earSteps j)
        (some (DiskCovering.N21.Lower.Residual.B13WheelData.OuterEar.positions.getD j.val 0)) k.val := by
  native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ear_positions_complete : ∀ p : Fin 4, 0 < p.val →
    ∃ j : Fin 3, DiskCovering.N21.Lower.Residual.B13WheelData.OuterEar.positions.getD j.val 0 = p.val := by
  native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actual_bigfan_check : ∀ j : Fin 396, DiskCovering.N21.Lower.Residual.check (DiskCovering.N21.Lower.Residual.B13WheelData.Bigfan.actual j) = true := by
  intro j
  apply Bool.and_eq_true_iff.mpr
  refine ⟨bigfan_network_check j, ?_⟩
  change DiskCovering.N21.Lower.Residual.AngleEnergy.check (DiskCovering.N21.Lower.Residual.B13WheelData.Bigfan.angles j) = true
  rw [DiskCovering.N21.Lower.Residual.B13WheelData.Bigfan.angles_eq_shared]
  exact shared_angle_check (DiskCovering.N21.Lower.Residual.B13WheelData.Bigfan.witnessIndex j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actual_ear_check : ∀ j : Fin 3, DiskCovering.N21.Lower.Residual.check (DiskCovering.N21.Lower.Residual.B13WheelData.OuterEar.actual j) = true := by
  intro j
  apply Bool.and_eq_true_iff.mpr
  refine ⟨ear_network_check j, ?_⟩
  change DiskCovering.N21.Lower.Residual.AngleEnergy.check (DiskCovering.N21.Lower.Residual.B13WheelData.OuterEar.angles j) = true
  rw [DiskCovering.N21.Lower.Residual.B13WheelData.OuterEar.angles_eq_shared]
  exact shared_angle_check (DiskCovering.N21.Lower.Residual.B13WheelData.OuterEar.witnessIndex j)

theorem bigfan_not_realizable (j : Fin 396) (x : Fin 13 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1)
    (z : Fin 51 → Point) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hsmall : ρ ≤ (U : ℝ))
    (hanchor : ∀ i, z ((DiskCovering.N21.Lower.Residual.B13WheelData.Bigfan.actual j).anchor i) =
      DiskCovering.N21.Lower.Residual.AngleEnergy.point (DiskCovering.N21.Lower.Residual.B13WheelData.Bigfan.angles j) x i)
    (hrods : ∀ k, sqDist (z (DiskCovering.N21.Lower.Residual.B13WheelData.Bigfan.rods j k).1) (z (DiskCovering.N21.Lower.Residual.B13WheelData.Bigfan.rods j k).2) ≤ ρ ^ 2) :
    False := by
  apply DiskCovering.N21.Lower.Residual.excludes (DiskCovering.N21.Lower.Residual.B13WheelData.Bigfan.actual j) (actual_bigfan_check j) x hx hs z (ρ ^ 2)
    hanchor hrods
  change ρ ^ 2 ≤ ((U ^ 2 : ℚ) : ℝ)
  push_cast
  exact pow_le_pow_left₀ hρ hsmall 2

theorem outerear_not_realizable (j : Fin 3) (x : Fin 13 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1)
    (z : Fin 50 → Point) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hsmall : ρ ≤ (U : ℝ))
    (hanchor : ∀ i, z ((DiskCovering.N21.Lower.Residual.B13WheelData.OuterEar.actual j).anchor i) =
      DiskCovering.N21.Lower.Residual.AngleEnergy.point (DiskCovering.N21.Lower.Residual.B13WheelData.OuterEar.angles j) x i)
    (hrods : ∀ k, sqDist (z (DiskCovering.N21.Lower.Residual.B13WheelData.OuterEar.rods j k).1) (z (DiskCovering.N21.Lower.Residual.B13WheelData.OuterEar.rods j k).2) ≤ ρ ^ 2) :
    False := by
  apply DiskCovering.N21.Lower.Residual.excludes (DiskCovering.N21.Lower.Residual.B13WheelData.OuterEar.actual j) (actual_ear_check j) x hx hs z (ρ ^ 2)
    hanchor hrods
  change ρ ^ 2 ≤ ((U ^ 2 : ℚ) : ℝ)
  push_cast
  exact pow_le_pow_left₀ hρ hsmall 2

end DiskCovering.N21.Lower.Residual.B13WheelExclusion
