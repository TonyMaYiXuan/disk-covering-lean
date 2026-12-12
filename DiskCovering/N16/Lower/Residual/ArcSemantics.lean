module

public import DiskCovering.N16.Lower.Residual.ForceCertificate

@[expose] public section

namespace DiskCovering.N16.Lower.Residual.Forest
open Geometry.Basic (dot)
open scoped BigOperators
noncomputable section

def unitTurnPoint (u : ℝ) : Point :=
  (Real.cos (2 * Real.pi * u), Real.sin (2 * Real.pi * u))

def ArcSupportGoal : Prop :=
  ∀ (lo hi t : ℝ),
    0 ≤ hi - lo → hi - lo ≤ 1 / 2 →
    lo ≤ t → t ≤ hi →
    Real.cos (Real.pi * (hi - lo)) ≤
      dot (unitTurnPoint ((lo + hi) / 2)) (unitTurnPoint t)

theorem arc_support_goal : ArcSupportGoal := by
  intro lo hi t hwidth hhalf hlo hthi
  let m : ℝ := (lo + hi) / 2
  have hmid : |t - m| ≤ (hi - lo) / 2 := by
    rw [abs_le]
    constructor <;> dsimp [m] <;> linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hx : 0 ≤ 2 * Real.pi * |t - m| := by positivity
  have hy : Real.pi * (hi - lo) ≤ Real.pi := by
    calc
      Real.pi * (hi - lo) ≤ Real.pi * (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hhalf hpi.le
      _ ≤ Real.pi := by nlinarith
  have hxy : 2 * Real.pi * |t - m| ≤ Real.pi * (hi - lo) := by
    have h := mul_le_mul_of_nonneg_left hmid (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    calc
      _ ≤ 2 * Real.pi * ((hi - lo) / 2) := h
      _ = Real.pi * (hi - lo) := by ring
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hx hy hxy
  have hdot :
      dot (unitTurnPoint m) (unitTurnPoint t) =
        Real.cos (2 * Real.pi * (t - m)) := by
    dsimp [unitTurnPoint, dot]
    rw [← Real.cos_sub]
    calc
      Real.cos (2 * Real.pi * m - 2 * Real.pi * t) =
          Real.cos (-(2 * Real.pi * (t - m))) := by congr 1; ring
      _ = Real.cos (2 * Real.pi * (t - m)) := by rw [Real.cos_neg]
  have habs :
      Real.cos (2 * Real.pi * (t - m)) =
        Real.cos (2 * Real.pi * |t - m|) := by
    by_cases h : 0 ≤ t - m
    · rw [abs_of_nonneg h]
    · have hn : t - m ≤ 0 := le_of_not_ge h
      rw [abs_of_nonpos hn]
      rw [show 2 * Real.pi * (t - m) =
          -(2 * Real.pi * (-(t - m))) by ring, Real.cos_neg]
  rw [hdot, habs]
  exact hcos

/-! A rounded midpoint normal loses at most two units in the dot product.
The finite certificate supplies the three hypotheses below: the two
coordinate rounding bounds and the rational lower bound for the midpoint
support. -/
theorem cap_arc_of_midpoint_bounds
    (lo hi : ℝ) (a : IntPoint) (offset : ℤ)
    (hwidth : 0 ≤ hi - lo ∧ hi - lo ≤ 1 / 2)
    (hcos : (offset : ℝ) ≤
      1000 * ((10^15 : ℝ) * Real.cos (Real.pi * (hi - lo)) - 2))
    (hx : |(a.x : ℝ) - (10^15 : ℝ) *
      Real.cos (2 * Real.pi * ((lo + hi) / 2))| ≤ 1)
    (hy : |(a.y : ℝ) - (10^15 : ℝ) *
      Real.sin (2 * Real.pi * ((lo + hi) / 2))| ≤ 1) :
    ∀ t : ℝ, lo ≤ t → t ≤ hi →
      (offset : ℝ) ≤ 1000 * dot a.real (unitTurnPoint t) := by
  intro t hlo hthi
  let m : ℝ := (lo + hi) / 2
  have hs := arc_support_goal lo hi t hwidth.1 hwidth.2 hlo hthi
  have hcx : |Real.cos (2 * Real.pi * t)| ≤ 1 := Real.abs_cos_le_one _
  have hsy : |Real.sin (2 * Real.pi * t)| ≤ 1 := Real.abs_sin_le_one _
  have hdoterr :
      |(((a.x : ℝ) - (10^15 : ℝ) * Real.cos (2 * Real.pi * m)) *
          Real.cos (2 * Real.pi * t) +
        ((a.y : ℝ) - (10^15 : ℝ) * Real.sin (2 * Real.pi * m)) *
          Real.sin (2 * Real.pi * t))| ≤ 2 := by
    calc
      _ ≤ |(a.x : ℝ) - (10^15 : ℝ) * Real.cos (2 * Real.pi * m)| *
            |Real.cos (2 * Real.pi * t)| +
          |(a.y : ℝ) - (10^15 : ℝ) * Real.sin (2 * Real.pi * m)| *
            |Real.sin (2 * Real.pi * t)| := by
              calc
                _ ≤ |((a.x : ℝ) - (10^15 : ℝ) * Real.cos (2 * Real.pi * m)) *
                      Real.cos (2 * Real.pi * t)| +
                    |((a.y : ℝ) - (10^15 : ℝ) * Real.sin (2 * Real.pi * m)) *
                      Real.sin (2 * Real.pi * t)| := abs_add_le _ _
                _ = _ := by rw [abs_mul, abs_mul]
      _ ≤ |(a.x : ℝ) - (10^15 : ℝ) * Real.cos (2 * Real.pi * m)| +
          |(a.y : ℝ) - (10^15 : ℝ) * Real.sin (2 * Real.pi * m)| := by
            gcongr
            · simpa using mul_le_mul_of_nonneg_left hcx
                (abs_nonneg ((a.x : ℝ) - (10^15 : ℝ) *
                  Real.cos (2 * Real.pi * m)))
            · simpa using mul_le_mul_of_nonneg_left hsy
                (abs_nonneg ((a.y : ℝ) - (10^15 : ℝ) *
                  Real.sin (2 * Real.pi * m)))
      _ ≤ 2 := by
        have hx' : |(a.x : ℝ) - (10^15 : ℝ) *
            Real.cos (2 * Real.pi * m)| ≤ 1 := by simpa [m] using hx
        have hy' : |(a.y : ℝ) - (10^15 : ℝ) *
            Real.sin (2 * Real.pi * m)| ≤ 1 := by simpa [m] using hy
        linarith
  have hdecomp :
      dot a.real (unitTurnPoint t) =
        (10^15 : ℝ) * dot (unitTurnPoint m) (unitTurnPoint t) +
          (((a.x : ℝ) - (10^15 : ℝ) * Real.cos (2 * Real.pi * m)) *
            Real.cos (2 * Real.pi * t) +
           ((a.y : ℝ) - (10^15 : ℝ) * Real.sin (2 * Real.pi * m)) *
            Real.sin (2 * Real.pi * t)) := by
    dsimp [IntPoint.real, unitTurnPoint, dot]
    ring
  have hdot :
      dot a.real (unitTurnPoint t) ≥
        (10^15 : ℝ) * dot (unitTurnPoint m) (unitTurnPoint t) - 2 := by
    rw [hdecomp]
    linarith [neg_le_of_abs_le hdoterr]
  nlinarith

end
end DiskCovering.N16.Lower.Residual.Forest
