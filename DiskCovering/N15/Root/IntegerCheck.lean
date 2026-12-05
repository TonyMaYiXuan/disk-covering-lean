module

public import DiskCovering.N15.Root.IntegerRows
public import DiskCovering.N15.Root.IntegerDenominator

@[expose] public section

/-! A shared-denominator checker with the same two root-box row bounds. -/
namespace DiskCovering.N15.Root
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def integerRowBounds (qx qy U V W : ℤ) (e : ℕ) : Bool :=
  let R : ℤ := 10 ^ e
  decide (R * U + qx * W < R * qy * qx) &&
    decide (R ^ 2 * V + R * qx * U + qx ^ 2 * W < R * qy * qx ^ 2)

def Certificate.integerCheckRow (c : Certificate) (e : ℕ) (i : Fin 148) : Bool :=
  integerRowBounds c.qxInt c.qyInt (c.errorInt i) (c.residualInt i) (c.curvatureInt i) e

theorem Certificate.integerCheckRow_eq (c : Certificate)
    (hx : 0 < c.midpointDenominator) (hy : 0 < c.inverseDenominator)
    (e : ℕ) (i : Fin 148) :
    c.integerCheckRow e i = c.checkRow e i := by
  have hx' : (0 : ℚ) < c.midpointDenominator := by exact_mod_cast hx
  have hy' : (0 : ℚ) < c.inverseDenominator := by exact_mod_cast hy
  have hR : (0 : ℚ) < (10 : ℚ) ^ e := pow_pos (by norm_num) e
  have hu : c.linearError i = (c.errorInt i : ℚ) /
      ((c.inverseDenominator : ℚ) * c.midpointDenominator) := by
    apply (eq_div_iff (ne_of_gt (mul_pos hy' hx'))).2
    exact (c.errorInt_scale hx hy i).symm
  have hv : c.residual i = (c.residualInt i : ℚ) /
      ((c.inverseDenominator : ℚ) * (c.midpointDenominator : ℚ) ^ 2) := by
    apply (eq_div_iff (ne_of_gt (mul_pos hy' (sq_pos_of_pos hx')))).2
    exact (c.residualInt_scale hx hy i).symm
  have hw : c.curvature i = (c.curvatureInt i : ℚ) /
      (c.inverseDenominator : ℚ) := by
    apply (eq_div_iff (ne_of_gt hy')).2
    exact (c.curvatureInt_scale hy i).symm
  have hcon := contraction_clear_denominators (c.errorInt i : ℚ) (c.curvatureInt i : ℚ)
    (c.midpointDenominator : ℚ) (c.inverseDenominator : ℚ) ((10 : ℚ) ^ e) hx' hy' hR
  have hinc := inclusion_clear_denominators (c.errorInt i : ℚ) (c.residualInt i : ℚ)
    (c.curvatureInt i : ℚ) (c.midpointDenominator : ℚ) (c.inverseDenominator : ℚ)
    ((10 : ℚ) ^ e) hx' hy' hR
  unfold Certificate.integerCheckRow integerRowBounds Certificate.checkRow
  dsimp only [Certificate.qxInt, Certificate.qyInt]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [hu, hv, hw]
  constructor <;> intro h
  · constructor
    · have hc := hcon.mpr (by exact_mod_cast (of_decide_eq_true h.1))
      convert hc using 1; ring
    · have hc := hinc.mpr (by exact_mod_cast (of_decide_eq_true h.2))
      convert hc using 1; ring
  · constructor
    · apply decide_eq_true
      apply_mod_cast hcon.mp ?_
      convert h.1 using 1; ring
    · apply decide_eq_true
      apply_mod_cast hinc.mp ?_
      convert h.2 using 1; ring

end DiskCovering.N15.Root
