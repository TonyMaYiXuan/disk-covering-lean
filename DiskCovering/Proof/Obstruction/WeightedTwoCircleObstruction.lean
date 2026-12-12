module

public import DiskCovering.Proof.Obstruction.TwoCircleCapacity

@[expose] public section

/-!
A single interior disk exposes its own entire circle to the outer family.
This reduction combines that weighted demand with the outer-circle demand
using a certificate on the same physical disk in both circles.
-/

namespace DiskCovering.Proof.Obstruction.WeightedTwoCircleObstruction
open Geometry.Basic (length length_nonneg length_sq sqNorm vsub)

open DiskCovering.Proof.Obstruction.TwoCircleObstruction DiskCovering.Proof.Obstruction.TwoCircleCapacity
open scoped BigOperators

theorem excludes {p : WeightedCap} {n fuel : ℕ}
    (hR : (2 : ℝ) < p.target) (hR' : (p.target : ℝ) ≤ 3)
    (he : (p.centralBound : ℝ) = 3 - p.target)
    (hprice : (0 : ℝ) < p.price) (hC : (0 : ℝ) < p.quadratic)
    (hpos : 0 ≤ Geometry.Circle.HarmonicCircleMass.densityMinimum p.linear p.quadratic p.centralBound)
    (hlimit : ((n-1 : ℕ) : ℝ) * (p.limit : ℝ) < (1 + (p.price : ℝ)) * Real.pi)
    (houter : globalAngleCheck p.target p.limit = true)
    (hcheck : weightedCheck p fuel ⟨p.target-1, p.target⟩ ⟨2*p.target-4, 2⟩ = true)
    {c : Fin n → Point} (hc : ClosedCover c p.target) (hproj : ∀ i, length (c i) ≤ p.target)
    (hcount : (outer c p.target).card + 1 = n) : False := by
  classical
  obtain ⟨j, hj⟩ := inner_unique hcount
  have hX : length (c j) ≤ p.centralBound := (inner_length hR' hc hj).trans he.ge
  have hout := boundary_budget (by linarith : (1 : ℝ) < p.target) hc
  have hin := weighted_inner_budget hR hR' hc hj hC he.ge hpos
  have hsummed := add_le_add hout (mul_le_mul_of_nonneg_left hin hprice.le)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib] at hsummed
  have hbound (i : Fin n) (hi : i ∈ outer c p.target) :
      halfAngle p.target (length (c i)) + (p.price : ℝ) *
        Geometry.Circle.HarmonicCircleMass.capMass p.linear p.quadratic (length (c i))
          (length (vsub (c i) (c j))) (sqNorm (c j)) ≤ (p.limit : ℝ) := by
    have hfar := mem_outer.mp hi
    by_cases hs : 2 ≤ length (vsub (c i) (c j))
    · rw [Geometry.Circle.HarmonicCircleMass.capMass_zero hs, mul_zero, add_zero]
      exact globalAngle_sound houter (by linarith)
    · have hd := difference_bounds (c i) (c j)
      apply weighted_sound hcheck
      · constructor
        · push_cast
          exact hfar
        · exact hproj i
      · constructor
        · push_cast
          linarith [(abs_le.mp hd).2]
        · exact le_of_not_ge hs
      · exact hd.trans hX
      · rw [← length_sq]
        refine ⟨?_, pow_le_pow_left₀ (length_nonneg _) hX 2⟩
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2
  have hsum := Finset.sum_le_sum hbound
  have hcard : (outer c (p.target : ℝ)).card = n-1 := by omega
  simp only [Finset.sum_const, nsmul_eq_mul, hcard] at hsum
  nlinarith only [hsummed, hsum, hlimit]

end DiskCovering.Proof.Obstruction.WeightedTwoCircleObstruction
