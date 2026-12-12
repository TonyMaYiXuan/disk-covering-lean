module

public import DiskCovering.N10.Lower.Classification.ScalarGates
public import DiskCovering.Geometry.Wheel.TwoDiskArcCalculus
public import DiskCovering.Geometry.Wheel.PolarChordDistance
public import DiskCovering.Geometry.Wheel.TwoDiskFiveCycle

@[expose] public section

/-!
A substantive geometric outlet for the eight-outer /
two-inner branch. The same exact N10.radius and actual ScalarGates are used.

Inputs are eight actual plane points, their actual polar coordinates, eight
boundary gaps summing to 2*pi, the individual two-disk h bounds, and actual
lifted polar-angle bounds. No distance-separation conclusion or False field is
supplied. This module derives the disjoint-pair arc budgets, Jensen radial-sum
bounds, step-three/step-four squared-distance inequalities, and the two-disk
odd-cycle obstruction.

OPEN GEOMETRIC TRANSPORT: extracting these points/gaps/angle lifts from an
arbitrary normalized cover, including the continuous two-circle maximization
that proves radial_lower. The paper proof does not automatically fill that gap.
-/

namespace DiskCovering.N10.Lower.Classification.Inner.TwoInnerObstruction
open Root (radius radius_coarse_bounds)

open scoped BigOperators
open DiskCovering.N10.Lower.Classification.ScalarGates Geometry.Wheel.TwoDiskArcCalculus Geometry.Wheel.PolarChordDistance
noncomputable section

def advance (i : Fin 8) (k : ℕ) : Fin 8 :=
  ⟨(i.val + k) % 8, Nat.mod_lt _ (by decide)⟩

structure Data where
  point : Fin 8 → Point
  radial : Fin 8 → ℝ
  angle : Fin 8 → ℝ
  gap : Fin 8 → ℝ

def pairArc (D : Data) (i : Fin 8) : ℝ := D.gap (advance i 7) + D.gap i

/-- This is a lift chosen from the known boundary order, not an assertion
that the residual points' own polar angles are cyclically increasing. -/
def liftedAngle (D : Data) (i j : Fin 8) : ℝ :=
  D.angle j - D.angle i + if i.val < j.val then 0 else 2 * Real.pi

structure Geometry (D : Data) : Prop where
  radial_nonneg : ∀ i, 0 ≤ D.radial i
  polar : ∀ i, D.point i = polarPoint (D.radial i) (D.angle i)
  gap_nonneg : ∀ i, 0 ≤ D.gap i
  gap_cap : ∀ i, D.gap i ≤ 2 * a
  gap_sum : (∑ i, D.gap i) = 2 * Real.pi
  radial_lower : ∀ i, height radius (pairArc D i) ≤ D.radial i
  angle3_lower : ∀ i, psi ≤ liftedAngle D i (advance i 3)
  angle3_upper : ∀ i, liftedAngle D i (advance i 3) ≤ 2 * b + 2 * a
  angle4_lower : ∀ i, xi ≤ liftedAngle D i (advance i 4)
  angle4_upper : ∀ i, liftedAngle D i (advance i 4) ≤ 2 * b + 4 * a

private theorem radius_pos : 0 < radius := by linarith [radius_coarse_bounds.1]

private theorem a_nonneg : 0 ≤ a := by
  unfold a
  simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin radius_pos.le

theorem pairArc_mem (D : Data) (G : Geometry D) (i : Fin 8) :
    pairArc D i ∈ Set.Icc (0 : ℝ) (4 * Real.arcsin radius) := by
  change 0 ≤ D.gap (advance i 7) + D.gap i ∧
    D.gap (advance i 7) + D.gap i ≤ 4 * a
  constructor <;> linarith [G.gap_nonneg (advance i 7), G.gap_nonneg i,
    G.gap_cap (advance i 7), G.gap_cap i]

/-- Exactly four omitted gaps remain, each bounded by 2*a. The eight finite
index cases establish disjointness; no unproved combinatorial census is used. -/
theorem pair_budget_three (D : Data) (G : Geometry D) (i : Fin 8) :
    2 * theta0 ≤ pairArc D i + pairArc D (advance i 3) := by
  have ht := G.gap_sum
  have h0 := G.gap_cap (⟨0, by decide⟩ : Fin 8)
  have h1 := G.gap_cap (⟨1, by decide⟩ : Fin 8)
  have h2 := G.gap_cap (⟨2, by decide⟩ : Fin 8)
  have h3 := G.gap_cap (⟨3, by decide⟩ : Fin 8)
  have h4 := G.gap_cap (⟨4, by decide⟩ : Fin 8)
  have h5 := G.gap_cap (⟨5, by decide⟩ : Fin 8)
  have h6 := G.gap_cap (⟨6, by decide⟩ : Fin 8)
  have h7 := G.gap_cap (⟨7, by decide⟩ : Fin 8)
  fin_cases i <;>
    norm_num [pairArc, advance, theta0, Fin.sum_univ_succ, Fin.succ] at * <;> linarith

theorem pair_budget_four (D : Data) (G : Geometry D) (i : Fin 8) :
    2 * theta0 ≤ pairArc D i + pairArc D (advance i 4) := by
  have ht := G.gap_sum
  have h0 := G.gap_cap (⟨0, by decide⟩ : Fin 8)
  have h1 := G.gap_cap (⟨1, by decide⟩ : Fin 8)
  have h2 := G.gap_cap (⟨2, by decide⟩ : Fin 8)
  have h3 := G.gap_cap (⟨3, by decide⟩ : Fin 8)
  have h4 := G.gap_cap (⟨4, by decide⟩ : Fin 8)
  have h5 := G.gap_cap (⟨5, by decide⟩ : Fin 8)
  have h6 := G.gap_cap (⟨6, by decide⟩ : Fin 8)
  have h7 := G.gap_cap (⟨7, by decide⟩ : Fin 8)
  fin_cases i <;>
    norm_num [pairArc, advance, theta0, Fin.sum_univ_succ, Fin.succ] at * <;> linarith

theorem theta0_mem : theta0 ∈ Set.Icc (0 : ℝ) (4 * Real.arcsin radius) := by
  have hl := DiskCovering.N10.Lower.Classification.ScalarGates.pair_angle_positive
  have hu := DiskCovering.N10.Lower.Classification.ScalarGates.pair_angle_below_four_asin_radius
  change 0 ≤ theta0 ∧ theta0 ≤ 4 * a
  constructor <;> linarith

theorem height_theta0 : height radius theta0 = pairRadial := by
  unfold height pairRadial
  ring

theorem radial_sum (D : Data) (G : Geometry D) (i j : Fin 8)
    (hbudget : 2 * theta0 ≤ pairArc D i + pairArc D j) :
    2 * pairRadial ≤ D.radial i + D.radial j := by
  have hj := height_sum_lower radius_pos radius_coarse_bounds.2
    (pairArc_mem D G i) (pairArc_mem D G j) theta0_mem hbudget
  rw [height_theta0] at hj
  linarith [G.radial_lower i, G.radial_lower j]

theorem liftedAngle_cos (D : Data) (i j : Fin 8) :
    Real.cos (liftedAngle D i j) = Real.cos (D.angle j - D.angle i) := by
  unfold liftedAngle
  split_ifs
  · simp
  · exact Real.cos_add_two_pi _

/-- Three-step separation is derived from the actual angle lift and the
certified common scalar margin, without prescribing either radial distance. -/
theorem step_three_far (D : Data) (G : Geometry D) (i : Fin 8) :
    4 * radius ^ 2 < sqDist (D.point i) (D.point (advance i 3)) := by
  have hs := radial_sum D G i (advance i 3) (pair_budget_three D G i)
  have hlow := G.angle3_lower i
  have hupp := G.angle3_upper i
  have hupPi := DiskCovering.N10.Lower.Classification.ScalarGates.psi_upper_lt_pi
  have hpsiPos := DiskCovering.N10.Lower.Classification.ScalarGates.psi_gt_half_pi
  have hpsi0 : 0 ≤ psi := by linarith [Real.pi_pos]
  have hpsiPi : psi ≤ Real.pi := by linarith
  have heta : psi ≤ liftedAngle D i (advance i 3) ∧
      liftedAngle D i (advance i 3) ≤ 2 * Real.pi - psi := by
    refine ⟨hlow, ?_⟩
    dsimp [psi]
    linarith [a_nonneg]
  have hm : 2 * radius < 2 * pairRadial * Real.sin (psi / 2) := by
    have h := DiskCovering.N10.Lower.Classification.ScalarGates.step3_distance_exceeds_diameter
    linarith
  exact sqDist_gt_of_radial_sum (G.polar i) (G.polar (advance i 3))
    (liftedAngle_cos D i (advance i 3)) radius_pos.le
    DiskCovering.N10.Lower.Classification.ScalarGates.pair_radial_positive.le hs hpsi0 hpsiPi heta hm

/-- Four-step angles may exceed pi. The common half-angle lemma handles
the full symmetric interval [xi,2*pi-xi]. -/
theorem step_four_far (D : Data) (G : Geometry D) (i : Fin 8) :
    4 * radius ^ 2 < sqDist (D.point i) (D.point (advance i 4)) := by
  have hs := radial_sum D G i (advance i 4) (pair_budget_four D G i)
  have hlow := G.angle4_lower i
  have hupp := G.angle4_upper i
  have hxiPos := DiskCovering.N10.Lower.Classification.ScalarGates.xi_gt_half_pi
  have hxiPi := DiskCovering.N10.Lower.Classification.ScalarGates.xi_lt_pi
  have hxi0 : 0 ≤ xi := by linarith [Real.pi_pos]
  have hxiUp : xi ≤ Real.pi := by linarith
  have heta : xi ≤ liftedAngle D i (advance i 4) ∧
      liftedAngle D i (advance i 4) ≤ 2 * Real.pi - xi := by
    refine ⟨hlow, ?_⟩
    dsimp [xi]
    linarith
  have hm : 2 * radius < 2 * pairRadial * Real.sin (xi / 2) := by
    have h := DiskCovering.N10.Lower.Classification.ScalarGates.step4_distance_exceeds_diameter
    linarith
  exact sqDist_gt_of_radial_sum (G.polar i) (G.polar (advance i 4))
    (liftedAngle_cos D i (advance i 4)) radius_pos.le
    DiskCovering.N10.Lower.Classification.ScalarGates.pair_radial_positive.le hs hxi0 hxiUp heta hm

/-- The complete finite obstruction outlet. All five separating edges have
been derived above from actual polar and arc data, then consumed by the
independent exact two-color five-cycle theorem. -/
theorem no_two_inner_disks (D : Data) (G : Geometry D) :
    ¬ ∃ centers : Fin 2 → Point,
      ∀ i : Fin 8, ∃ j : Fin 2, sqDist (D.point i) (centers j) ≤ radius ^ 2 := by
  apply Geometry.Wheel.TwoDiskFiveCycle.no_two_disk_cover_eight_residual_points D.point
  · simpa [advance] using step_three_far D G 0
  · simpa [advance] using step_three_far D G 3
  · simpa [advance] using step_three_far D G 6
  · simpa [advance] using step_three_far D G 1
  · simpa [advance] using step_four_far D G 4

end
end DiskCovering.N10.Lower.Classification.Inner.TwoInnerObstruction
