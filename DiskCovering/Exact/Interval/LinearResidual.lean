module

public import DiskCovering.Exact.Matrix.HarmonicResponse

@[expose] public section

/-! Bounds for an exact linear solution from a checked inverse residual.
The estimates are independent of matrix size, precision, and the source of
the entry bounds; finite certificates supply those bounds at each use. -/

namespace DiskCovering.Exact.Interval.LinearResidual

open scoped BigOperators

noncomputable section

def l1 {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := ∑ i, |x i|

theorem coord_le_l1 {ι : Type*} [Fintype ι] (x : ι → ℝ) (i : ι) :
    |x i| ≤ l1 x := by
  classical
  exact Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)

theorem mulVec_le {ι κ : Type*} [Fintype κ]
    (A : Matrix ι κ ℝ) (x : κ → ℝ) {η : ℝ}
    (hrow : ∀ i, ∑ j, |A i j| ≤ η) (i : ι) :
    |A.mulVec x i| ≤ η * l1 x := by
  classical
  calc
    |∑ j, A i j * x j| ≤ ∑ j, |A i j * x j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |A i j| * |x j| := by simp only [abs_mul]
    _ ≤ ∑ j, |A i j| * l1 x :=
      Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_left (coord_le_l1 x j) (abs_nonneg _))
    _ = (∑ j, |A i j|) * l1 x := by rw [Finset.sum_mul]
    _ ≤ η * l1 x := mul_le_mul_of_nonneg_right (hrow i)
      (Finset.sum_nonneg fun j _ => abs_nonneg (x j))

/-- Coordinate error bounds give a bound on the whole exact solution. -/
theorem l1_lt_of_error {ι : Type*} [Fintype ι]
    {x y : ι → ℝ} {η b : ℝ}
    (herror : ∀ i, |x i - y i| ≤ η * l1 x)
    (hy : l1 y < b) (hη : (Fintype.card ι : ℝ) * η < 1) :
    l1 x < b / (1 - (Fintype.card ι : ℝ) * η) := by
  classical
  have hcoord (i : ι) : |x i| ≤ |y i| + η * l1 x := by
    calc
      |x i| = |(x i - y i) + y i| := by rw [sub_add_cancel]
      _ ≤ |x i - y i| + |y i| := abs_add_le _ _
      _ ≤ |y i| + η * l1 x := by linarith [herror i]
  have hsum : l1 x ≤ l1 y + (Fintype.card ι : ℝ) * η * l1 x := by
    calc
      l1 x ≤ ∑ i, (|y i| + η * l1 x) :=
        Finset.sum_le_sum (fun i _ => hcoord i)
      _ = l1 y + (Fintype.card ι : ℝ) * η * l1 x := by
        simp [l1, Finset.sum_add_distrib, mul_assoc]
  apply (lt_div_iff₀ (sub_pos.mpr hη)).mpr
  nlinarith

/-- The same row residual that bounds the solution also proves invertibility. -/
theorem det_ne_zero_of_row_residual {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A Y : Matrix ι ι ℝ) {η : ℝ}
    (hrow : ∀ i, ∑ j, |(1 - Y * A) i j| ≤ η)
    (hη0 : 0 ≤ η) (hη : η < 1) : A.det ≠ 0 := by
  have hres := Matrix.HarmonicResponse.rowNorm_le (1 - Y * A) hη0 hrow
  have hunit := Matrix.HarmonicResponse.isUnit_of_inverse_residual A Y hres hη
  exact (A.isUnit_iff_isUnit_det.mp hunit).ne_zero

end
end DiskCovering.Exact.Interval.LinearResidual
