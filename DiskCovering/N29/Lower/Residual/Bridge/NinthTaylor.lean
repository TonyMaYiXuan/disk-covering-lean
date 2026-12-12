module

public import DiskCovering.Energy.Analytic.TrigonometricQuartic

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal
open Set
noncomputable section

def cosineNinth (c z : ℝ) : ℝ :=
  Real.cos c*(1-z^2/2+z^4/24-z^6/720+z^8/40320) -
    Real.sin c*(z-z^3/6+z^5/120-z^7/5040+z^9/362880)

private theorem taylor_cos_nine_eq (c x : ℝ) (hx : c ≠ x) :
    taylorWithinEval Real.cos 9 (uIcc c x) c x = cosineNinth c (x-c) := by
  have hder (j : ℕ) : iteratedDerivWithin j Real.cos (uIcc c x) c =
      iteratedDeriv j Real.cos c :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
      Real.contDiff_cos.contDiffAt left_mem_uIcc
  rw [show 9 = 8+1 from rfl, taylorWithinEval_succ,
    show 8 = 7+1 from rfl, taylorWithinEval_succ,
    show 7 = 6+1 from rfl, taylorWithinEval_succ,
    show 6 = 5+1 from rfl, taylorWithinEval_succ,
    show 5 = 4+1 from rfl, taylorWithinEval_succ,
    show 4 = 3+1 from rfl, taylorWithinEval_succ,
    show 3 = 2+1 from rfl, taylorWithinEval_succ,
    show 2 = 1+1 from rfl, taylorWithinEval_succ,
    show 1 = 0+1 from rfl, taylorWithinEval_succ, taylor_within_zero_eval]
  simp only [hder]
  norm_num [iteratedDeriv_succ, Real.deriv_cos, Real.deriv_sin,
    deriv_neg, cosineNinth, Nat.factorial]
  ring

theorem ninth_error (c z : ℝ) :
    |Real.cos (c+z)-cosineNinth c z| ≤ |z|^10/3628800 := by
  by_cases hz : z = 0
  · simp [hz, cosineNinth]
  have hne : c ≠ c+z := by intro h; apply hz; linarith
  obtain ⟨u,_,hu⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := Real.cos) (n := 9) hne Real.contDiff_cos.contDiffOn
  rw [taylor_cos_nine_eq c (c+z) hne] at hu
  have hsub : c+z-c = z := by ring
  rw [hsub] at hu
  have hder10 : iteratedDeriv 10 Real.cos u = -Real.cos u := by
    norm_num [iteratedDeriv_succ, Real.deriv_cos, Real.deriv_sin, deriv_neg]
  rw [hder10] at hu
  rw [hu, abs_div, abs_mul, abs_pow, abs_neg]
  norm_num [Nat.factorial]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one u)) (by norm_num)

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal
