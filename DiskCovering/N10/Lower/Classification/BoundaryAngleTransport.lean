module

public import DiskCovering.N10.Lower.Classification.Inner.TwoInnerObstruction

@[expose] public section

/-!
This module further reduces the geometric inputs of the
eight-point obstruction. Its angle conclusions are derived from local bounds
at the two neighboring actual boundary angles and from the actual boundary-gap
capacity. It does not assume a cyclic polar order for the residual points.

The integer-indexed functions are compatible real lifts with period 8 and
increment 2*pi. Their existence and the local direction bounds must still be
extracted from the real disk configuration. This is a named transport boundary,
not an assumption that the final five distances are already separated.
-/

namespace DiskCovering.N10.Lower.Classification.BoundaryAngleTransport
open Root (radius)

open scoped BigOperators
open DiskCovering.N10.Lower.Classification.ScalarGates Geometry.Wheel.TwoDiskArcCalculus Geometry.Wheel.PolarChordDistance Inner.TwoInnerObstruction
noncomputable section

structure LocalLift (D : Data) where
  boundary : ℤ → ℝ
  residual : ℤ → ℝ
  boundary_period : ∀ z : ℤ, boundary (z + 8) = boundary z + 2 * Real.pi
  residual_period : ∀ z : ℤ, residual (z + 8) = residual z + 2 * Real.pi
  angle_eq : ∀ i : Fin 8, D.angle i = residual (i.val : ℤ)
  gap_eq : ∀ i : Fin 8,
    D.gap i = boundary ((i.val : ℤ) + 1) - boundary (i.val : ℤ)
  gap_nonneg : ∀ z : ℤ, 0 ≤ boundary (z + 1) - boundary z
  gap_cap : ∀ z : ℤ, boundary (z + 1) - boundary z ≤ 2 * a
  local_left : ∀ z : ℤ, |residual z - boundary (z - 1)| ≤ b
  local_right : ∀ z : ℤ, |residual z - boundary (z + 1)| ≤ b

theorem two_gap_bound {D : Data} (L : LocalLift D) (z : ℤ) :
    L.boundary (z + 2) - L.boundary z ≤ 4 * a := by
  have h0 := L.gap_cap z
  have h1 := L.gap_cap (z + 1)
  rw [show z + 1 + 1 = z + 2 by ring] at h1
  linarith

theorem three_gap_bound {D : Data} (L : LocalLift D) (z : ℤ) :
    L.boundary (z + 3) - L.boundary z ≤ 6 * a := by
  have h0 := two_gap_bound L z
  have h2 := L.gap_cap (z + 2)
  rw [show z + 2 + 1 = z + 3 by ring] at h2
  linarith

theorem local_three_upper {D : Data} (L : LocalLift D) (z : ℤ) :
    L.residual (z + 3) - L.residual z ≤ 2 * b + 2 * a := by
  have hu := (_root_.abs_le.mp (L.local_left (z + 3))).2
  have hl := (_root_.abs_le.mp (L.local_right z)).1
  have hg := L.gap_cap (z + 1)
  rw [show z + 3 - 1 = z + 2 by ring] at hu
  rw [show z + 1 + 1 = z + 2 by ring] at hg
  linarith

theorem local_three_lower {D : Data} (L : LocalLift D) (z : ℤ) :
    psi ≤ L.residual (z + 3) - L.residual z := by
  have hl := (_root_.abs_le.mp (L.local_right (z + 3))).1
  have hu := (_root_.abs_le.mp (L.local_left z)).2
  have hg := three_gap_bound L (z + 4)
  have hp := L.boundary_period (z - 1)
  rw [show z + 3 + 1 = z + 4 by ring] at hl
  rw [show z + 4 + 3 = z + 7 by ring] at hg
  rw [show z - 1 + 8 = z + 7 by ring] at hp
  unfold psi
  linarith

theorem local_four_upper {D : Data} (L : LocalLift D) (z : ℤ) :
    L.residual (z + 4) - L.residual z ≤ 2 * b + 4 * a := by
  have hu := (_root_.abs_le.mp (L.local_left (z + 4))).2
  have hl := (_root_.abs_le.mp (L.local_right z)).1
  have hg := two_gap_bound L (z + 1)
  rw [show z + 4 - 1 = z + 3 by ring] at hu
  rw [show z + 1 + 2 = z + 3 by ring] at hg
  linarith

theorem local_four_lower {D : Data} (L : LocalLift D) (z : ℤ) :
    xi ≤ L.residual (z + 4) - L.residual z := by
  have hl := (_root_.abs_le.mp (L.local_right (z + 4))).1
  have hu := (_root_.abs_le.mp (L.local_left z)).2
  have hg := two_gap_bound L (z + 5)
  have hp := L.boundary_period (z - 1)
  rw [show z + 4 + 1 = z + 5 by ring] at hl
  rw [show z + 5 + 2 = z + 7 by ring] at hg
  rw [show z - 1 + 8 = z + 7 by ring] at hp
  unfold xi
  linarith

theorem lifted_three_eq {D : Data} (L : LocalLift D) (i : Fin 8) :
    liftedAngle D i (advance i 3) =
      L.residual ((i.val : ℤ) + 3) - L.residual (i.val : ℤ) := by
  have hp0 := L.residual_period 0
  have hp1 := L.residual_period 1
  have hp2 := L.residual_period 2
  have h0 := L.angle_eq (⟨0, by decide⟩ : Fin 8)
  have h1 := L.angle_eq (⟨1, by decide⟩ : Fin 8)
  have h2 := L.angle_eq (⟨2, by decide⟩ : Fin 8)
  have h3 := L.angle_eq (⟨3, by decide⟩ : Fin 8)
  have h4 := L.angle_eq (⟨4, by decide⟩ : Fin 8)
  have h5 := L.angle_eq (⟨5, by decide⟩ : Fin 8)
  have h6 := L.angle_eq (⟨6, by decide⟩ : Fin 8)
  have h7 := L.angle_eq (⟨7, by decide⟩ : Fin 8)
  fin_cases i <;> norm_num [advance, liftedAngle] at * <;> linarith

theorem lifted_four_eq {D : Data} (L : LocalLift D) (i : Fin 8) :
    liftedAngle D i (advance i 4) =
      L.residual ((i.val : ℤ) + 4) - L.residual (i.val : ℤ) := by
  have hp0 := L.residual_period 0
  have hp1 := L.residual_period 1
  have hp2 := L.residual_period 2
  have hp3 := L.residual_period 3
  have h0 := L.angle_eq (⟨0, by decide⟩ : Fin 8)
  have h1 := L.angle_eq (⟨1, by decide⟩ : Fin 8)
  have h2 := L.angle_eq (⟨2, by decide⟩ : Fin 8)
  have h3 := L.angle_eq (⟨3, by decide⟩ : Fin 8)
  have h4 := L.angle_eq (⟨4, by decide⟩ : Fin 8)
  have h5 := L.angle_eq (⟨5, by decide⟩ : Fin 8)
  have h6 := L.angle_eq (⟨6, by decide⟩ : Fin 8)
  have h7 := L.angle_eq (⟨7, by decide⟩ : Fin 8)
  fin_cases i <;> norm_num [advance, liftedAngle] at * <;> linarith

/-- The finite full-circle angle sum is obtained by telescoping the actual
boundary lifts; it is not an extra global-budget input. -/
theorem gap_sum {D : Data} (L : LocalLift D) :
    (∑ i : Fin 8, D.gap i) = 2 * Real.pi := by
  have hp := L.boundary_period 0
  have h0 := L.gap_eq (⟨0, by decide⟩ : Fin 8)
  have h1 := L.gap_eq (⟨1, by decide⟩ : Fin 8)
  have h2 := L.gap_eq (⟨2, by decide⟩ : Fin 8)
  have h3 := L.gap_eq (⟨3, by decide⟩ : Fin 8)
  have h4 := L.gap_eq (⟨4, by decide⟩ : Fin 8)
  have h5 := L.gap_eq (⟨5, by decide⟩ : Fin 8)
  have h6 := L.gap_eq (⟨6, by decide⟩ : Fin 8)
  have h7 := L.gap_eq (⟨7, by decide⟩ : Fin 8)
  norm_num [Fin.sum_univ_succ, Fin.succ] at *
  linarith

/-- All four global lifted-angle bounds and the finite gap budget are
derived from the local actual-boundary data. -/
theorem geometry_of_local_lift (D : Data) (L : LocalLift D)
    (hradial : ∀ i, 0 ≤ D.radial i)
    (hpolar : ∀ i, D.point i = polarPoint (D.radial i) (D.angle i))
    (hh : ∀ i, height radius (pairArc D i) ≤ D.radial i) : Geometry D := by
  refine ⟨hradial, hpolar, ?_, ?_, gap_sum L, hh, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [L.gap_eq i]
    exact L.gap_nonneg (i.val : ℤ)
  · intro i
    rw [L.gap_eq i]
    exact L.gap_cap (i.val : ℤ)
  · intro i
    rw [lifted_three_eq L i]
    exact local_three_lower L (i.val : ℤ)
  · intro i
    rw [lifted_three_eq L i]
    exact local_three_upper L (i.val : ℤ)
  · intro i
    rw [lifted_four_eq L i]
    exact local_four_lower L (i.val : ℤ)
  · intro i
    rw [lifted_four_eq L i]
    exact local_four_upper L (i.val : ℤ)

theorem no_two_inner_disks_from_local_lift (D : Data) (L : LocalLift D)
    (hradial : ∀ i, 0 ≤ D.radial i)
    (hpolar : ∀ i, D.point i = polarPoint (D.radial i) (D.angle i))
    (hh : ∀ i, height radius (pairArc D i) ≤ D.radial i) :
    ¬ ∃ centers : Fin 2 → Point,
      ∀ i : Fin 8, ∃ j : Fin 2, sqDist (D.point i) (centers j) ≤ radius ^ 2 :=
  no_two_inner_disks D (geometry_of_local_lift D L hradial hpolar hh)

end
end DiskCovering.N10.Lower.Classification.BoundaryAngleTransport
