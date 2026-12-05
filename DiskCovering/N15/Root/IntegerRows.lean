module

public import DiskCovering.N15.Root.IntegerData

@[expose] public section

/-! Integer representations of the original certificate's row quantities. -/
namespace DiskCovering.N15.Root
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def Certificate.errorInt (c : Certificate) (i : Fin 148) : ℤ :=
  let row := c.integerJacRow i
  ∑ j : Fin 148, |(if i = j then c.qyInt * c.qxInt else 0) - row.getD j.val 0|

def Certificate.residualInt (c : Certificate) (i : Fin 148) : ℤ :=
  |∑ k : Fin 148, c.inverseInt i k * c.valueInt k|

def Certificate.curvatureInt (c : Certificate) (i : Fin 148) : ℤ :=
  ∑ k : Fin 148, |c.inverseInt i k| * c.massInt k

theorem Certificate.inverseInt_scale (c : Certificate)
    (hq : c.inverseDenominator ≠ 0) (i j : Fin 148) :
    c.inverse i j * (c.inverseDenominator : ℚ) = (c.inverseInt i j : ℚ) := by
  have hq' : (c.inverseDenominator : ℚ) ≠ 0 := by exact_mod_cast hq
  simp [Certificate.inverse, Certificate.inverseInt, hq']

theorem Certificate.integerJacRow_cast (c : Certificate)
    (hx : c.midpointDenominator ≠ 0) (hy : c.inverseDenominator ≠ 0)
    (i j : Fin 148) :
    ((c.integerJacRow i).getD j.val 0 : ℚ) =
      (∑ k : Fin 148, c.inverse i k * c.jacobian k j) *
        ((c.inverseDenominator : ℚ) * (c.midpointDenominator : ℚ)) := by
  rw [c.integerJacRow_get]
  push_cast
  calc
    (∑ k : Fin 148, (c.inverseInt i k : ℚ) * (c.partialInt k j : ℚ)) =
        ∑ k : Fin 148, (c.inverse i k * (c.inverseDenominator : ℚ)) *
          (c.jacobian k j * (c.midpointDenominator : ℚ)) := by
            apply Finset.sum_congr rfl
            intro k _
            rw [c.inverseInt_scale hy, c.partialInt_scale hx]
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring

theorem Certificate.errorInt_scale (c : Certificate)
    (hx : 0 < c.midpointDenominator) (hy : 0 < c.inverseDenominator)
    (i : Fin 148) :
    (c.errorInt i : ℚ) = c.linearError i *
      ((c.inverseDenominator : ℚ) * (c.midpointDenominator : ℚ)) := by
  have hx' : (0 : ℚ) < c.midpointDenominator := by exact_mod_cast hx
  have hy' : (0 : ℚ) < c.inverseDenominator := by exact_mod_cast hy
  have hd : (0 : ℚ) ≤ (c.inverseDenominator : ℚ) * c.midpointDenominator :=
    le_of_lt (mul_pos hy' hx')
  unfold Certificate.errorInt Certificate.linearError
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [c.integerJacRow_cast (ne_of_gt hx) (ne_of_gt hy)]
  calc
    _ = |((if i = j then 1 else 0 : ℚ) -
          ∑ k : Fin 148, c.inverse i k * c.jacobian k j) *
          ((c.inverseDenominator : ℚ) * c.midpointDenominator)| := by
            congr 1
            by_cases h : i = j <;> simp [h, Certificate.qxInt, Certificate.qyInt]
            ring
    _ = _ := by rw [abs_mul, abs_of_nonneg hd]

theorem Certificate.residualInt_scale (c : Certificate)
    (hx : 0 < c.midpointDenominator) (hy : 0 < c.inverseDenominator)
    (i : Fin 148) :
    (c.residualInt i : ℚ) = c.residual i *
      ((c.inverseDenominator : ℚ) * (c.midpointDenominator : ℚ) ^ 2) := by
  have hx' : (0 : ℚ) < c.midpointDenominator := by exact_mod_cast hx
  have hy' : (0 : ℚ) < c.inverseDenominator := by exact_mod_cast hy
  have hd : (0 : ℚ) ≤ (c.inverseDenominator : ℚ) * (c.midpointDenominator : ℚ) ^ 2 :=
    le_of_lt (mul_pos hy' (sq_pos_of_pos hx'))
  unfold Certificate.residualInt Certificate.residual
  push_cast
  calc
    _ = |(∑ k : Fin 148, c.inverse i k * c.value k) *
          ((c.inverseDenominator : ℚ) * (c.midpointDenominator : ℚ) ^ 2)| := by
            congr 1
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro k _
            rw [← c.inverseInt_scale (ne_of_gt hy), ← c.valueInt_scale (ne_of_gt hx)]
            ring
    _ = _ := by rw [abs_mul, abs_of_nonneg hd]

theorem Certificate.curvatureInt_scale (c : Certificate)
    (hy : 0 < c.inverseDenominator) (i : Fin 148) :
    (c.curvatureInt i : ℚ) = c.curvature i * (c.inverseDenominator : ℚ) := by
  have hy' : (0 : ℚ) ≤ c.inverseDenominator := by exact_mod_cast (le_of_lt hy)
  unfold Certificate.curvatureInt Certificate.curvature
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [← c.inverseInt_scale (ne_of_gt hy), c.massInt_cast, abs_mul, abs_of_nonneg hy']
  ring

end DiskCovering.N15.Root
