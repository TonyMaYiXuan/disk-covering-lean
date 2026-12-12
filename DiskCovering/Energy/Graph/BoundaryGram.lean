module

public import DiskCovering.Energy.Graph.GraphSchurElimination
public import Mathlib.Tactic

@[expose] public section

/-!
# Shared unit-circle Gram inequalities

The coefficients may have either sign.  All pair distances refer to one
and the same family of unit points.  The inequality is a sum-of-squares
identity, not an eigenvalue or numerical semidefiniteness test.
-/

namespace DiskCovering.Energy.Graph.BoundaryGram
open Geometry.Basic (sqNorm sqNorm_nonneg)

open scoped BigOperators

noncomputable section

variable {V : Type*} [Fintype V]

def barycenter (a : V → ℝ) (q : V → Point) : Point :=
  (∑ i, a i * (q i).1, ∑ i, a i * (q i).2)

/-- Ordered pairs are counted twice.  There is no positivity or nonzero
sum hypothesis on `a`. -/
theorem unit_pair_identity (a : V → ℝ) (q : V → Point)
    (hq : ∀ i, sqNorm (q i) = 1) :
    (∑ i, ∑ j, a i * a j * sqDist (q i) (q j)) =
      2 * ((∑ i, a i)^2 - sqNorm (barycenter a q)) := by
  have hd (i j : V) :
      a i * a j * sqDist (q i) (q j) =
        2 * (a i * a j) -
          2 * ((a i * (q i).1) * (a j * (q j).1)) -
          2 * ((a i * (q i).2) * (a j * (q j).2)) := by
    have hi := hq i
    have hj := hq j
    unfold sqNorm at hi hj
    have hdist : sqDist (q i) (q j) =
        2 - 2 * (q i).1 * (q j).1 - 2 * (q i).2 * (q j).2 := by
      unfold sqDist
      nlinarith
    rw [hdist]
    ring
  have hsum (f : V → ℝ) : (∑ i, ∑ j, f i * f j) = (∑ i, f i)^2 := by
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  calc
    _ = 2 * (∑ i, ∑ j, a i * a j) -
        2 * (∑ i, ∑ j, (a i * (q i).1) * (a j * (q j).1)) -
        2 * (∑ i, ∑ j, (a i * (q i).2) * (a j * (q j).2)) := by
      simp_rw [hd, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = _ := by
      rw [hsum a, hsum (fun i => a i * (q i).1),
        hsum (fun i => a i * (q i).2)]
      simp only [sqNorm, barycenter]
      ring

theorem unit_pair_le (a : V → ℝ) (q : V → Point)
    (hq : ∀ i, sqNorm (q i) = 1) :
    (1 / 2 : ℝ) * (∑ i, ∑ j, a i * a j * sqDist (q i) (q j)) ≤
      (∑ i, a i)^2 := by
  rw [unit_pair_identity a q hq]
  have hn := sqNorm_nonneg (barycenter a q)
  nlinarith

/-- A nonnegative combination of rational rank-one Gram inequalities.
The rank may be zero; no decomposition completeness claim is required. -/
theorem family_le {K : Type*} [Fintype K]
    (a : K → V → ℝ) (weight : K → ℝ) (q : V → Point)
    (hw : ∀ k, 0 ≤ weight k) (hq : ∀ i, sqNorm (q i) = 1) :
    networkEnergy (fun i j => ∑ k, weight k * a k i * a k j) q ≤
      ∑ k, weight k * (∑ i, a k i)^2 := by
  have hswap :
      (∑ i, ∑ j, ∑ k, weight k * a k i * a k j * sqDist (q i) (q j)) =
        ∑ k, weight k * (∑ i, ∑ j, a k i * a k j * sqDist (q i) (q j)) := by
    calc
      _ = ∑ i, ∑ k, ∑ j,
          weight k * a k i * a k j * sqDist (q i) (q j) := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j,
          weight k * a k i * a k j * sqDist (q i) (q j) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
  unfold networkEnergy
  simp only [Finset.sum_mul]
  rw [hswap, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  have hk := mul_le_mul_of_nonneg_left (unit_pair_le (a k) q hq) (hw k)
  nlinarith [hk]

/-- If a signed response is obtained by adding a sum of unit Gram forms,
subtract their exactly known costs.  All points are shared with the
original response. -/
theorem corrected_response_lower {K : Type*} [Fintype K]
    (W : V → V → ℝ) (a : K → V → ℝ) (weight : K → ℝ)
    (q : V → Point) (hw : ∀ k, 0 ≤ weight k)
    (hq : ∀ i, sqNorm (q i) = 1) :
    networkEnergy (fun i j => W i j + ∑ k, weight k * a k i * a k j) q -
        (∑ k, weight k * (∑ i, a k i)^2) ≤ networkEnergy W q := by
  have hg := family_le a weight q hw hq
  have he :
      networkEnergy (fun i j => W i j + ∑ k, weight k * a k i * a k j) q =
        networkEnergy W q +
          networkEnergy (fun i j => ∑ k, weight k * a k i * a k j) q := by
    simp [networkEnergy, add_mul, Finset.sum_add_distrib]
    ring
  rw [he]
  linarith

end

end DiskCovering.Energy.Graph.BoundaryGram
