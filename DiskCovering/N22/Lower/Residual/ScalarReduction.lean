module

public import DiskCovering.N22.Lower.Residual.ScalarLines
public import DiskCovering.N22.Lower.Residual.CountClassification

@[expose] public section

/-!
# Scalar census from actual owner groups

The analytic support lines are discharged by the twelve actual certificates.
The remaining geometric input is stated at the level of the same owner arcs,
the number of supported cycle edges for each owner, and the winding capacity
inequality.  In particular an owner of multiplicity three is not charged
three independent copies of G.
-/

namespace DiskCovering.N22.Lower.Residual.ScalarReduction

open scoped BigOperators

def groupKind (multiplicity : ℕ) : CapacityKind :=
  if multiplicity = 1 then .single else .repeated

theorem ordinary_budget_of_groups {B k K : ℕ} (a : ArcPartition B K)
    (multiplicity : Fin K → ℕ)
    (hm : ∀ i, 1 ≤ multiplicity i) (hcount : ∑ i, multiplicity i = k)
    (hphysical : ∀ i, a.usedArc i ≤ Real.arcsin U / Real.pi)
    (hcycle : 1 ≤ ∑ i, capacity (groupKind (multiplicity i)) (a.usedArc i))
    {p f g : ℝ} (hp : 0 ≤ p) (hfg : f ≤ g)
    (hF : CapacityLine .single p f) (hG : CapacityLine .repeated p g) :
    1 ≤ ordinaryBudget B k K p f g := by
  have hKk : K ≤ k := by
    have hh : (∑ _i : Fin K, (1 : ℕ)) ≤ ∑ i, multiplicity i :=
      Finset.sum_le_sum (fun i _ => hm i)
    simpa [hcount] using hh
  have hcast : (∑ i, (multiplicity i : ℝ)) = (k : ℝ) := by exact_mod_cast hcount
  have hline (i : Fin K) :
      capacity (groupKind (multiplicity i)) (a.usedArc i) + p * a.usedArc i ≤
        f + ((multiplicity i : ℝ) - 1) * (g - f) := by
    by_cases hi : multiplicity i = 1
    · have hh := hF (a.usedArc i)
        ⟨a.used_nonneg i, hphysical i, by simp⟩
      simpa [groupKind, hi] using hh
    · have hm2 : 2 ≤ multiplicity i := by have := hm i; omega
      have hm2R : (2 : ℝ) ≤ multiplicity i := by exact_mod_cast hm2
      have hh := hG (a.usedArc i)
        ⟨a.used_nonneg i, hphysical i, by simp⟩
      have hextra : 0 ≤ ((multiplicity i : ℝ) - 2) * (g - f) :=
        mul_nonneg (by linarith) (sub_nonneg.mpr hfg)
      simp only [groupKind, ite_eq_right hi]
      nlinarith
  have hsumIntercept :
      (∑ i, (f + ((multiplicity i : ℝ) - 1) * (g - f))) =
        (K : ℝ) * f + ((k : ℝ) - (K : ℝ)) * (g - f) := by
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
      hcast, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have hs := priced_sum_le a.usedArc
    (fun i => capacity (groupKind (multiplicity i)) (a.usedArc i))
    (fun i => f + ((multiplicity i : ℝ) - 1) * (g - f)) p
    (1 - ((B - K : ℕ) : ℝ) * arcCap) hp a.used_sum_lower hline
  rw [hsumIntercept] at hs
  have htotal := le_trans hcycle hs
  simpa only [ordinaryBudget, Nat.cast_sub hKk] using htotal

/-- Full numeric B/k/K reduction, with no unproved F/G line premise. -/
theorem survives_of_groups {B k K : ℕ} (a : ArcPartition B K)
    (multiplicity : Fin K → ℕ)
    (hm : ∀ i, 1 ≤ multiplicity i) (hcount : ∑ i, multiplicity i = k)
    (hphysical : ∀ i, a.usedArc i ≤ Real.arcsin U / Real.pi)
    (hcycle : 1 ≤ ∑ i, capacity (groupKind (multiplicity i)) (a.usedArc i))
    (hB : 13 ≤ B) (hB' : B ≤ 15) (hk : k ≤ 22 - B) :
    DiskCovering.N22.Lower.Residual.CountClassification.Survives B k K := by
  have hKk : K ≤ k := by
    have hh : (∑ _i : Fin K, (1 : ℕ)) ≤ ∑ i, multiplicity i :=
      Finset.sum_le_sum (fun i _ => hm i)
    simpa [hcount] using hh
  apply DiskCovering.N22.Lower.Residual.CountClassification.survives_of_real_budget B k K hB hB' hKk hk
  interval_cases B
  · have hh := ordinary_budget_of_groups a multiplicity hm hcount hphysical hcycle
      (by norm_num : (0 : ℝ) ≤ 7 / 5)
      (by norm_num : (2387681 / 10000000 : ℝ) ≤ 1510523 / 5000000)
      DiskCovering.N22.Lower.Residual.ScalarLines.top13_F DiskCovering.N22.Lower.Residual.ScalarLines.top13_G
    simpa [DiskCovering.N22.Lower.Residual.CountClassification.price, DiskCovering.N22.Lower.Residual.CountClassification.singleIntercept,
      DiskCovering.N22.Lower.Residual.CountClassification.repeatedIntercept] using hh
  · have hh := ordinary_budget_of_groups a multiplicity hm hcount hphysical hcycle
      (by norm_num : (0 : ℝ) ≤ 4 / 5)
      (by norm_num : (494403 / 2500000 : ℝ) ≤ 656359 / 2500000)
      DiskCovering.N22.Lower.Residual.ScalarLines.top14_F DiskCovering.N22.Lower.Residual.ScalarLines.top14_G
    simpa [DiskCovering.N22.Lower.Residual.CountClassification.price, DiskCovering.N22.Lower.Residual.CountClassification.singleIntercept,
      DiskCovering.N22.Lower.Residual.CountClassification.repeatedIntercept] using hh
  · have hh := ordinary_budget_of_groups a multiplicity hm hcount hphysical hcycle
      (by norm_num : (0 : ℝ) ≤ 3 / 5)
      (by norm_num : (1868873 / 10000000 : ℝ) ≤ 1260657 / 5000000)
      DiskCovering.N22.Lower.Residual.ScalarLines.top15_F DiskCovering.N22.Lower.Residual.ScalarLines.top15_G
    simpa [DiskCovering.N22.Lower.Residual.CountClassification.price, DiskCovering.N22.Lower.Residual.CountClassification.singleIntercept,
      DiskCovering.N22.Lower.Residual.CountClassification.repeatedIntercept] using hh

end DiskCovering.N22.Lower.Residual.ScalarReduction
