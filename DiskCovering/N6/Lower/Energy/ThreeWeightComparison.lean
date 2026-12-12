module

public import Mathlib.Tactic

@[expose] public section

/-!
Three nonnegative masses with antitone reference weights.  The actual
weights may each differ from the reference by at most the nonnegative
missing mass E.  If their total weight dominates four times the retained
mass, the weighted mean cannot exceed one third of the full mass.

This is a real algebraic inequality.  It has no disk count, radius, angle,
or root-box dependency; the consumer supplies the covariance and budget.
-/

namespace DiskCovering.N6.Lower.Energy.ThreeWeightComparison

theorem weighted_average_bound
    (u0 u1 u2 E D z0 z1 z2 w0 w1 w2 : ℝ)
    (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hE : 0 ≤ E)
    (hsum : u0 + u1 + u2 + E = D)
    (hweight : 4*(u0+u1+u2) ≤ w0+w1+w2)
    (hd0 : |w0 - z0| ≤ E) (hd1 : |w1 - z1| ≤ E) (hd2 : |w2 - z2| ≤ E)
    (h01 : (u0-u1)*(z0-z1) ≤ 0)
    (h02 : (u0-u2)*(z0-z2) ≤ 0)
    (h12 : (u1-u2)*(z1-z2) ≤ 0) :
    u0*w0 + u1*w1 + u2*w2 ≤ D/3 * (w0+w1+w2) := by
  let U : ℝ := u0 + u1 + u2
  have hU : 0 ≤ U := by dsimp [U]; linarith
  have hUE : U + E = D := by simpa [U] using hsum
  have hcov : 3*(u0*z0+u1*z1+u2*z2) ≤ U*(z0+z1+z2) := by
    dsimp [U]
    nlinarith [h01,h02,h12]
  have habs0 : |u0-U/3| ≤ (U+u0)/3 := by
    apply abs_le.mpr
    dsimp [U]
    constructor <;> linarith
  have habs1 : |u1-U/3| ≤ (U+u1)/3 := by
    apply abs_le.mpr
    dsimp [U]
    constructor <;> linarith
  have habs2 : |u2-U/3| ≤ (U+u2)/3 := by
    apply abs_le.mpr
    dsimp [U]
    constructor <;> linarith
  have habs : |u0-U/3| + |u1-U/3| + |u2-U/3| ≤ 4*U/3 := by
    dsimp [U] at *
    linarith
  have hdif0 : (u0-U/3)*(w0-z0) ≤ |u0-U/3| * E := by
    calc
      _ ≤ |(u0-U/3)*(w0-z0)| := le_abs_self _
      _ = |u0-U/3| * |w0-z0| := abs_mul _ _
      _ ≤ |u0-U/3| * E := mul_le_mul_of_nonneg_left hd0 (abs_nonneg _)
  have hdif1 : (u1-U/3)*(w1-z1) ≤ |u1-U/3| * E := by
    calc
      _ ≤ |(u1-U/3)*(w1-z1)| := le_abs_self _
      _ = |u1-U/3| * |w1-z1| := abs_mul _ _
      _ ≤ |u1-U/3| * E := mul_le_mul_of_nonneg_left hd1 (abs_nonneg _)
  have hdif2 : (u2-U/3)*(w2-z2) ≤ |u2-U/3| * E := by
    calc
      _ ≤ |(u2-U/3)*(w2-z2)| := le_abs_self _
      _ = |u2-U/3| * |w2-z2| := abs_mul _ _
      _ ≤ |u2-U/3| * E := mul_le_mul_of_nonneg_left hd2 (abs_nonneg _)
  have hscaled := mul_nonneg hE (sub_nonneg.mpr habs)
  have hperturb :
      (u0-U/3)*(w0-z0)+(u1-U/3)*(w1-z1)+(u2-U/3)*(w2-z2) ≤
        E*(4*U/3) := by
    nlinarith [hdif0,hdif1,hdif2,hscaled]
  have href :
      (u0-U/3)*z0+(u1-U/3)*z1+(u2-U/3)*z2 ≤ 0 := by
    nlinarith [hcov]
  have hweight' : 4*U-(w0+w1+w2) ≤ 0 := by
    dsimp [U]
    linarith
  have hfinish := mul_nonpos_of_nonneg_of_nonpos hE hweight'
  have hUEw := congrArg (fun x : ℝ => x*(w0+w1+w2)) hUE
  nlinarith [hperturb,href,hfinish,hUEw]

end DiskCovering.N6.Lower.Energy.ThreeWeightComparison
