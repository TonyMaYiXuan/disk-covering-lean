module

public import DiskCovering.N24.Lower.Minimality.OwnerCount
public import DiskCovering.Energy.SupportCapacity.SupportCapacityThirdTangent
public import DiskCovering.Energy.SupportCapacity.SupportCapacityPointCertificate
public import DiskCovering.N24.Lower.Geometry.SupportCapacityWitness
meta import DiskCovering.N24.Lower.Minimality.OwnerCount
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityThirdTangent
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityPointCertificate
meta import DiskCovering.N24.Lower.Geometry.SupportCapacityWitness

@[expose] public section

namespace DiskCovering.N24.Lower.Minimality.SupportPrices
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Energy.SupportCapacity
open scoped BigOperators

abbrev rQ : ℚ := 1227/5000
abbrev capQ : ℚ := 1973/25000

private theorem sine_check : Exact.Interval.RationalTrig.checkSinTurn (capQ/2) (245401/1000000) 1 = true := by
  native_decide

theorem coarse_arc_bound : maxArc (rQ : ℝ) ≤ (capQ : ℝ) := by
  apply Energy.SupportCapacity.ScalarPointCertificate.arc_cap_of_sin (by norm_num [rQ]) (by norm_num [capQ])
    (by norm_num [capQ])
  exact (Energy.Analytic.RadialStrictVoronoiCover.radius_lt_sin_of_check sine_check
    (by norm_num [rQ] : rQ < 245401/1000000)).le

theorem actual_arc_domain {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hr : D.rho ≤ comparisonRadius) (i : Fin D.B) : (Energy.Analytic.RadialStrictVoronoiCover.arc D) i ∈ physicalDomain (rQ : ℝ) := by
  refine ⟨((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) i).le, (Energy.Analytic.RadialStrictVoronoiCover.arc_le_arcsin_of_le D) ?_ i⟩
  exact hr.trans (by norm_num [rQ, comparisonRadius, comparisonQ])

/-- Shifted caps have the same nonnegative price in both groups. The
strict inequality is checked once for the entire set of feasible group
counts and arcs with the given lower total resource. -/
theorem mixed_exclusion {s t : ℕ} (a : Fin s → ℝ) (b : Fin t → ℝ)
    {f g price resource : ℝ} (hp : 0 ≤ price)
    (h₁ : ∀ i, F (rQ : ℝ) (a i) ≤ f - price*a i)
    (h₂ : ∀ i, G (rQ : ℝ) (b i) ≤ g - price*b i)
    (hmin : resource ≤ (∑ i, a i) + ∑ j, b j)
    (hcover : 1 ≤ (∑ i, F (rQ : ℝ) (a i)) + ∑ j, G (rQ : ℝ) (b j))
    (hstrict : (s:ℝ)*f+(t:ℝ)*g-price*resource < 1) : False := by
  have H₁ := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin s) _ => h₁ i)
  have H₂ := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin t) _ => h₂ i)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at H₁ H₂
  have hmul := mul_le_mul_of_nonneg_left hmin hp
  rw [mul_add] at hmul
  linarith

theorem line_sound {d : Energy.SupportCapacity.TangentCertificate.Certificate}
    (h : Energy.SupportCapacity.TangentCertificate.check rQ capQ d = true) (hd : Energy.SupportCapacity.ThirdRadius.Admissible d.kind)
    {a : ℝ} (ha : a ∈ physicalDomain (rQ : ℝ)) :
    basicCapacity d.kind rQ a ≤ (d.intercept : ℝ) - (d.price : ℝ) * a :=
  Energy.SupportCapacity.TangentCertificate.sound_third h (by norm_num [rQ]) hd coarse_arc_bound ha

end DiskCovering.N24.Lower.Minimality.SupportPrices
