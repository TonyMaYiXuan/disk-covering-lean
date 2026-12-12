module

public import DiskCovering.Energy.SupportCapacity.ComplexVectorAngle
public import DiskCovering.Geometry.Rod.TriangleWitnessContainment

@[expose] public section

/-!
A genuinely positive principal turn of three actual vectors puts the origin
strictly inside their triangle.  The integer winding is derived from the
same three vectors; no polygon, orientation or containment is postulated.
-/

namespace DiskCovering.N19.Lower.Geometry.TriangleOriginWinding
open DiskCovering.Geometry.Basic (cross length sqNorm_pos vsub)

open scoped BigOperators
noncomputable section

theorem value_lt_pi {p q : Point} (hcross : cross p q ≠ 0) :
    DiskCovering.Geometry.Basic.SignedAngle.value p q < Real.pi := by
  have hle : DiskCovering.Geometry.Basic.SignedAngle.value p q ≤ Real.pi :=
    (le_abs_self _).trans ((DiskCovering.Geometry.Basic.SignedAngle.abs_value p q).le.trans
      (DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc p q).2)
  apply lt_of_le_of_ne hle
  intro he
  apply hcross
  rw [DiskCovering.Geometry.Basic.SignedAngle.cross_value, he, Real.sin_pi, mul_zero]

theorem cross_pos_of_value_pos {p q : Point} (hcross : cross p q ≠ 0)
    (hvalue : 0 < DiskCovering.Geometry.Basic.SignedAngle.value p q) : 0 < cross p q := by
  have hnonneg : 0 ≤ cross p q := by
    by_contra hn
    have hangle := (DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc p q).1
    rw [DiskCovering.Geometry.Basic.SignedAngle.value, ite_eq_right hn] at hvalue
    linarith
  exact lt_of_le_of_ne hnonneg (Ne.symm hcross)

/-- The positive turn is the turn of these three points in this order. -/
theorem positive_turn_crosses {a b c : Point}
    (ha : a ≠ (0, 0)) (hb : b ≠ (0, 0)) (hc : c ≠ (0, 0))
    (hab : cross a b ≠ 0) (hbc : cross b c ≠ 0) (hca : cross c a ≠ 0)
    (hturn : 0 < DiskCovering.Geometry.Basic.SignedAngle.value a b + DiskCovering.Geometry.Basic.SignedAngle.value b c +
      DiskCovering.Geometry.Basic.SignedAngle.value c a) :
    0 < cross a b ∧ 0 < cross b c ∧ 0 < cross c a := by
  let p : Fin 3 → Point := ![a, b, c]
  have hp : ∀ i, p i ≠ (0, 0) := by
    intro i
    fin_cases i <;> assumption
  have hl (i : Fin 3) : 0 < length (p i) :=
    Real.sqrt_pos.mpr (sqNorm_pos _ (hp i))
  have hnext0 : finRotate 3 (0 : Fin 3) = 1 := by decide
  have hnext1 : finRotate 3 (1 : Fin 3) = 2 := by decide
  have hnext2 : finRotate 3 (2 : Fin 3) = 0 := by decide
  have hsum : (∑ i : Fin 3, DiskCovering.Geometry.Basic.AngleIncrement.signedIncrement (p i)
      (p (finRotate 3 i))) =
      DiskCovering.Geometry.Basic.SignedAngle.value a b + DiskCovering.Geometry.Basic.SignedAngle.value b c + DiskCovering.Geometry.Basic.SignedAngle.value c a := by
    simp_rw [← Energy.SupportCapacity.AngleIncrement.signed_value_eq_increment (hl _) (hl _)]
    simp [Fin.sum_univ_succ, p, add_assoc]
  obtain ⟨w, hw⟩ := Real.Angle.coe_eq_zero_iff.mp
    (DiskCovering.Geometry.Basic.AngleIncrement.cycle_sum_coe_eq_zero (finRotate 3) p hp)
  rw [zsmul_eq_mul, hsum] at hw
  have hpi : 0 < 2 * Real.pi := by positivity
  have hwR : (0 : ℝ) < (w : ℝ) := by
    apply (mul_pos_iff_of_pos_right hpi).mp
    simpa only [hw] using hturn
  have hwZ : (0 : ℤ) < w := by exact_mod_cast hwR
  have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ w by omega)
  have hlarge : 2 * Real.pi ≤ DiskCovering.Geometry.Basic.SignedAngle.value a b + DiskCovering.Geometry.Basic.SignedAngle.value b c +
      DiskCovering.Geometry.Basic.SignedAngle.value c a := by
    have hh := mul_le_mul_of_nonneg_right hw1 hpi.le
    rw [hw] at hh
    simpa only [one_mul] using hh
  have habπ := value_lt_pi hab
  have hbcπ := value_lt_pi hbc
  have hcaπ := value_lt_pi hca
  exact ⟨cross_pos_of_value_pos hab (by linarith),
    cross_pos_of_value_pos hbc (by linarith),
    cross_pos_of_value_pos hca (by linarith)⟩

theorem positive_turn_barycentric {a b c : Point}
    (ha : a ≠ (0, 0)) (hb : b ≠ (0, 0)) (hc : c ≠ (0, 0))
    (hab : cross a b ≠ 0) (hbc : cross b c ≠ 0) (hca : cross c a ≠ 0)
    (hturn : 0 < DiskCovering.Geometry.Basic.SignedAngle.value a b + DiskCovering.Geometry.Basic.SignedAngle.value b c +
      DiskCovering.Geometry.Basic.SignedAngle.value c a) :
    ∃ lam : Fin 3 → ℝ, (∀ i, 0 < lam i) ∧ (∑ i, lam i) = 1 ∧
      (∑ i, lam i * (![a, b, c] i).1) = 0 ∧
      (∑ i, lam i * (![a, b, c] i).2) = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := positive_turn_crosses ha hb hc hab hbc hca hturn
  simpa only [vsub, sub_zero] using
    (DiskCovering.Geometry.Rod.TriangleWitnessContainment.positive_barycentric_of_cross
      (v := (0, 0)) (a := a) (b := b) (c := c)
      (by simpa only [vsub, sub_zero] using h₁)
      (by simpa only [vsub, sub_zero] using h₂)
      (by simpa only [vsub, sub_zero] using h₃))

end
end DiskCovering.N19.Lower.Geometry.TriangleOriginWinding
