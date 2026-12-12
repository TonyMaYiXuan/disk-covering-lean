module

public import DiskCovering.N11.Lower.Residual.Compressed.ScalarSound
public import DiskCovering.N11.Lower.Residual.Compressed.PolynomialSound

@[expose] public section

/-! The finite scalar table controls the true cosine on the whole simplex.
Both retained degrees use the same ordered-tuple polarization. -/
namespace DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
open Root (lower)
open scoped BigOperators
noncomputable section

def vertex {B : ℕ} (R : ℝ) (a b h : Fin B) : ℝ :=
  R*(if a.val ≤ h.val ∧ h.val < b.val then -1 else 1)

theorem table_polar_bound {B degree : ℕ} (hd : degree = 2 ∨ degree = 4)
    (t : ScalarTable B degree) (ht : checkScalarTable t = true)
    (distance a b : Fin B) (β : Fin degree → Fin B)
    (R : ℝ) (hR : Exact.Interval.Contains (radiusBounds B) R) :
    (t distance (negativeCount a b β) : ℝ) ≤
      1-DiskCovering.Energy.Simplex.QuarticSimplex.polar (vertex R a b)
        (realCoefficient degree (Real.pi+(rationalCenter B distance.val : ℝ)) R) β-
      realError degree (Real.pi+(rationalCenter B distance.val : ℝ)) R := by
  let mask : Fin degree → Bool := fun k =>
    decide (a.val ≤ (β k).val ∧ (β k).val < b.val)
  have hz (k : Fin degree) : vertex R a b (β k) =
      R*(if mask k then (-1 : ℝ) else 1) := by simp [vertex, mask]
  rw [polar_signMoment hd mask _ _ R _ hz]
  rw [← negativeCount_eq_maskCount a b β]
  exact scalarLower_sound t ht distance (negativeCount a b β) R hR

def realEnvelope (degree : ℕ) (c R z : ℝ) : ℝ :=
  if degree = 2 then quadraticCosine c R z
  else DiskCovering.Energy.Analytic.TrigonometricQuartic.cosine c R z

theorem realEnvelope_representation {I : Type*} [Fintype I] {degree : ℕ}
    (hd : degree = 2 ∨ degree = 4) (x z : I → ℝ) (hsum : ∑ i, x i = 1)
    (c R : ℝ) :
    DiskCovering.Energy.Simplex.QuarticSimplex.average x
      (DiskCovering.Energy.Simplex.QuarticSimplex.polar z (realCoefficient degree c R)) =
      realEnvelope degree c R (∑ i, x i*z i) := by
  rw [DiskCovering.Energy.Simplex.QuarticSimplex.polar_representation x z hsum]
  rcases hd with rfl | rfl <;>
    simp [Fin.sum_univ_succ, realCoefficient, cosinePart, sinePart,
      realEnvelope, quadraticCosine, DiskCovering.Energy.Analytic.TrigonometricQuartic.cosine] <;> ring

theorem realEnvelope_error {degree : ℕ} (hd : degree = 2 ∨ degree = 4)
    (c R z : ℝ) (hz : |z| ≤ R) :
    |Real.cos (c+z)-realEnvelope degree c R z| ≤ realError degree c R := by
  rcases hd with rfl | rfl
  · simpa [realEnvelope, realError] using
      quadraticCosine_error c R z hz
  · simpa [realEnvelope, realError] using
      DiskCovering.Energy.Analytic.TrigonometricQuartic.cosine_error c R z hz

theorem degree_energy_lower {I : Type*} [Fintype I] {degree : ℕ}
    (hd : degree = 2 ∨ degree = 4) (x z : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1) (c R : ℝ)
    (lower : (Fin degree → I) → ℝ) (hz : ∀ i, |z i| ≤ R)
    (hlower : ∀ β, lower β ≤ 1-DiskCovering.Energy.Simplex.QuarticSimplex.polar z
      (realCoefficient degree c R) β-realError degree c R) :
    DiskCovering.Energy.Simplex.QuarticSimplex.average x lower ≤ 1-Real.cos (c+∑ i, x i*z i) := by
  have hm := DiskCovering.Energy.Simplex.QuarticSimplex.average_mono x hx lower _ hlower
  have hi : DiskCovering.Energy.Simplex.QuarticSimplex.average x (fun β => 1-DiskCovering.Energy.Simplex.QuarticSimplex.polar z
      (realCoefficient degree c R) β-realError degree c R) =
      1-realEnvelope degree c R (∑ i, x i*z i)-realError degree c R := by
    rw [DiskCovering.Energy.Simplex.QuarticSimplex.average_sub, DiskCovering.Energy.Simplex.QuarticSimplex.average_sub,
      DiskCovering.Energy.Simplex.QuarticSimplex.average_const x hsum, DiskCovering.Energy.Simplex.QuarticSimplex.average_const x hsum,
      realEnvelope_representation hd x z hsum]
  rw [hi] at hm
  have he := (abs_le.mp (realEnvelope_error hd c R (∑ i, x i*z i)
    (DiskCovering.Energy.Simplex.QuarticSimplex.phase_abs_le x z hx hsum R hz))).2
  linarith

def angularEnergy {B : ℕ} (g : GraphCertificate B) (θ : Fin B → ℝ) : ℝ :=
  ∑ a, ∑ b, (g.conductance a b : ℝ)*(1-Real.cos (θ b-θ a))

/-- Only the telescoping phase identity remains as a premise here; the
actual OrderedDomain adapter proves it in RealizationSound11. -/
theorem table_energy_lower {B degree : ℕ} (hd : degree = 2 ∨ degree = 4)
    (g : GraphCertificate B) (t : ScalarTable B degree)
    (ht : checkScalarTable t = true)
    (hg : ∀ a b, 0 ≤ g.conductance a b ∧
      (¬ a.val < b.val → g.conductance a b = 0))
    (x θ : Fin B → ℝ) (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1)
    (R : ℝ) (hR : Exact.Interval.Contains (radiusBounds B) R)
    (hphase : ∀ a b, a.val < b.val → θ b-θ a =
      Real.pi+(rationalCenter B (b.val-a.val) : ℝ)+∑ i, x i*vertex R a b i) :
    DiskCovering.Energy.Simplex.QuarticSimplex.average x (fun β => (tupleCoefficient g t β : ℝ)) ≤
      angularEnergy g θ := by
  have h0 : (0 : ℝ) ≤ R := by
    have ht' : (∀ d k, t d k ≤ scalarLower B degree d.val k.val) ∧
      (0 ≤ (radiusBounds B).lo ∧ (radiusBounds B).hi ≤ 1 ∧
        ∀ d : Fin B, |rationalCenter B d.val| ≤ 7) := by
      simpa only [checkScalarTable, Bool.and_eq_true, decide_eq_true_eq] using ht
    exact (by exact_mod_cast ht'.2.1 : (0 : ℝ) ≤ (radiusBounds B).lo).trans hR.1
  have htuple (β : Fin degree → Fin B) :
      (tupleCoefficient g t β : ℝ) = ∑ a, ∑ b,
      if h : a.val < b.val then (g.conductance a b : ℝ)*
        (t ⟨b.val-a.val, by omega⟩ (negativeCount a b β) : ℝ) else 0 := by
    simp only [tupleCoefficient, Rat.cast_sum, apply_dite, Rat.cast_mul, Rat.cast_zero]
  simp_rw [htuple]
  rw [DiskCovering.Energy.Simplex.QuarticSimplex.average_sum]
  unfold angularEnergy
  apply Finset.sum_le_sum
  intro a ha
  rw [DiskCovering.Energy.Simplex.QuarticSimplex.average_sum]
  apply Finset.sum_le_sum
  intro b hb
  by_cases hab : a.val < b.val
  · simp only [dite_eq_left hab]
    rw [DiskCovering.Energy.Simplex.QuarticSimplex.average_smul]
    have hc := degree_energy_lower hd x (vertex R a b) hx hsum
      (Real.pi+(rationalCenter B (b.val-a.val) : ℝ)) R
      (fun β => (t ⟨b.val-a.val, by omega⟩ (negativeCount a b β) : ℝ))
      (by intro i; unfold vertex; split_ifs <;> simp [abs_of_nonneg h0])
      (fun β => table_polar_bound hd t ht ⟨b.val-a.val, by omega⟩ a b β R hR)
    rw [← hphase a b hab] at hc
    exact mul_le_mul_of_nonneg_left hc (by exact_mod_cast (hg a b).1)
  · simp [hab, (hg a b).2 hab, DiskCovering.Energy.Simplex.QuarticSimplex.average_const x hsum]

end
end DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
