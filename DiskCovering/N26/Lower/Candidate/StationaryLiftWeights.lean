module

public import DiskCovering.N26.Lower.Candidate.StationaryLiftData

@[expose] public section

namespace DiskCovering.N26.Lower.Candidate.StationaryLift

open scoped BigOperators Matrix
open Exact.Interval Energy.Graph.IntervalMatrixPositive
noncomputable section
attribute [local instance] Matrix.linftyOpNormedAddCommGroup
attribute [local instance] Matrix.linftyOpNormedRing

def Y : Matrix Orbit Orbit ℝ := fun i j => (rationalY i j : ℝ)
def reference : Orbit → ℝ := fun i => (orbitMidpoint i : ℝ)
def defectBox (i j : Orbit) : Bounds :=
  subBounds (pointBounds (if i=j then 1 else 0))
    (sumBounds fun k => mulBounds (pointBounds (rationalY i k)) (frameBounds k j))
def shiftBox (j : Orbit) : Bounds :=
  subBounds (sumBounds fun k => mulBounds (frameBounds j k) (pointBounds (orbitMidpoint k)))
    (pointBounds (if j=8 then 1 else 0))
def correctedShift (i : Orbit) : Bounds :=
  sumBounds fun j => mulBounds (pointBounds (rationalY i j)) (shiftBox j)

private theorem defect_contains (i j : Orbit) :
    Contains (defectBox i j) ((1 - Y * frame Root.coordinates) i j) := by
  have hd : Contains (pointBounds (if i=j then 1 else 0)) ((1 : Matrix Orbit Orbit ℝ) i j) := by
    by_cases h : i=j <;> simp [Matrix.one_apply,h,pointBounds,Contains]
  exact subBounds_contains hd (sumBounds_contains fun k =>
    mulBounds_contains (pointBounds_contains (rationalY i k)) (frame_enclosed k j))

private theorem shift_contains (j : Orbit) :
    Contains (shiftBox j) ((frame Root.coordinates *ᵥ reference-rhs) j) := by
  have he : Contains (pointBounds (if j=8 then 1 else 0)) (rhs j) := by
    fin_cases j <;> norm_num [rhs,pointBounds,Contains]
  exact subBounds_contains (sumBounds_contains fun k =>
    mulBounds_contains (frame_enclosed j k) (pointBounds_contains (orbitMidpoint k))) he

private theorem corrected_contains (i : Orbit) :
    Contains (correctedShift i) ((Y *ᵥ (frame Root.coordinates *ᵥ reference-rhs)) i) :=
  sumBounds_contains fun j => mulBounds_contains (pointBounds_contains (rationalY i j)) (shift_contains j)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem bounds_check : (∀ i : Orbit, ∑ j, absUpper (defectBox i j) ≤ 1/2) ∧
    (∀ i : Orbit, absUpper (correctedShift i) ≤ 1/10^33) := by decide +kernel

theorem defect_small :
    Exact.Matrix.HarmonicResponse.rowNorm (1-Y*frame Root.coordinates) ≤ 1/2 := by
  apply Exact.Matrix.HarmonicResponse.rowNorm_le _ (by norm_num)
  intro i
  calc
    ∑ j, |(1-Y*frame Root.coordinates) i j| ≤ ∑ j, (absUpper (defectBox i j) : ℝ) :=
      Finset.sum_le_sum fun j _ => absUpper_sound (defect_contains i j)
    _ ≤ 1/2 := by
      have h := (Rat.cast_le (K := ℝ)).mpr (bounds_check.1 i)
      simpa only [Rat.cast_sum,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using h

theorem shift_small : ‖Y *ᵥ (frame Root.coordinates *ᵥ reference-rhs)‖ ≤ 1/10^33 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/10^33)).mpr
  intro i
  rw [Real.norm_eq_abs]
  refine (absUpper_sound (corrected_contains i)).trans ?_
  have h := (Rat.cast_le (K := ℝ)).mpr (bounds_check.2 i)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

def multipliers : Fin 36 → ℝ := fun j => orbitWeights Root.coordinates (contactOrbit j) / 4

theorem frame_solves : frame Root.coordinates *ᵥ orbitWeights Root.coordinates = rhs :=
  solve_of_residual Y defect_small

theorem original_multiplier_box (i : Fin 36) :
    |multipliers i - (referenceMultiplier i : ℝ)| < 1/10^29 := by
  have hu := bounded_solution Y reference defect_small shift_small
  have hq := (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2/10^33)).mp hu (contactOrbit i)
  change |orbitWeights Root.coordinates (contactOrbit i) - (orbitMidpoint (contactOrbit i) : ℝ)| ≤ 2/10^33 at hq
  have hm : (4:ℝ)*(referenceMultiplier i : ℝ) = (orbitMidpoint (contactOrbit i) : ℝ) := by
    exact_mod_cast reference_matches i
  rw [←hm] at hq
  obtain ⟨ha,hb⟩ := _root_.abs_le.mp hq
  unfold multipliers
  exact _root_.abs_lt.mpr ⟨by linarith,by linarith⟩

theorem multiplier_pos (i : Fin 36) : 0 < multipliers i := by
  have hq : ∀ j : Fin 36, (1/100:ℚ) < referenceMultiplier j := by decide +kernel
  have hm : (1/100:ℝ) < (referenceMultiplier i : ℝ) := by
    have h := (Rat.cast_lt (K := ℝ)).mpr (hq i)
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using h
  linarith [(_root_.abs_lt.mp (original_multiplier_box i)).1]

theorem orbit_sum : ∑ j, orbitWeights Root.coordinates j = 1 := by
  have h := congrFun frame_solves (8 : Orbit)
  simpa [Matrix.mulVec,dotProduct,frame,rhs] using h

theorem multipliers_sum : ∑ j, multipliers j = 1 := by
  rw [←orbit_sum]
  simp [multipliers,contactOrbit,Fin.sum_univ_succ]; ring

end
end DiskCovering.N26.Lower.Candidate.StationaryLift
