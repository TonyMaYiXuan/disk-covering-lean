module

public import Mathlib.Tactic

@[expose] public section

namespace DiskCovering.N11.Lower.Exact.QuadraticNorm

/-- A finite exact certificate for a closure value in a quadratic extension.
The witnesses are exact real evaluations of the checked symbolic polynomials,
not decimal approximations to those values. -/
def ClosureCertificate (G : ℝ) : Prop :=
  ∃ A C D w W : ℝ, A^2-C^2*W = 0 ∧ w^2 = W ∧ 0 ≤ w ∧
    A*C < 0 ∧ D ≠ 0 ∧ G*D = A+C*w

theorem closure_zero {G : ℝ} (h : ClosureCertificate G) : G = 0 := by
  obtain ⟨A,C,D,w,W,hn,hw,hpos,hbranch,hD,hG⟩ := h
  have hs : (C*w)^2 = C^2*W := by rw [mul_pow,hw]
  have he : (A+C*w)*(A-C*w) = 0 := by nlinarith only [hn,hs]
  have hother : A-C*w ≠ 0 := by
    intro hz
    have ha : A = C*w := sub_eq_zero.mp hz
    have hc : 0 ≤ A*C := by
      rw [ha]
      have hb := mul_nonneg (sq_nonneg C) hpos
      nlinarith only [hb]
    exact (not_lt_of_ge hc) hbranch
  have hz := (mul_eq_zero.mp he).resolve_right hother
  rw [hz] at hG
  exact (mul_eq_zero.mp hG).resolve_right hD

end DiskCovering.N11.Lower.Exact.QuadraticNorm
