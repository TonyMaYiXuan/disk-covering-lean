module

public import DiskCovering.N12.Lower.Exact.BivariatePolynomial
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

/-! Differentiate the outer variable of an executable bivariate coefficient
list. The semantic result holds for arbitrary real values of the inner variable. -/
namespace DiskCovering.N12.Lower.Exact.BivariatePolynomial

open DiskCovering.Exact.Root.BoundedPolynomialCircuit

def weightedRows : BPoly → ℕ → BPoly
  | [], _ => []
  | row :: rows, k => DiskCovering.Exact.Root.BoundedPolynomialCircuit.Coefficients.scale (k : ℤ) row :: weightedRows rows (k + 1)

def derivativeRows : BPoly → BPoly
  | [] => []
  | _ :: rows => weightedRows rows 1

theorem evalRPoly_scale (a : ℤ) (row : RPoly) (r : ℝ) :
    evalRPoly (DiskCovering.Exact.Root.BoundedPolynomialCircuit.Coefficients.scale a row) r = (a : ℝ)*evalRPoly row r := by
  rw [evalRPoly_eq_coefficients, DiskCovering.Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate_scale, ← evalRPoly_eq_coefficients]

theorem weightedRows_succ (rows : BPoly) (k : ℕ) (t r : ℝ) :
    evalBPoly (weightedRows rows (k+1)) t r =
      evalBPoly (weightedRows rows k) t r + evalBPoly rows t r := by
  induction rows generalizing k with
  | nil => simp [weightedRows, evalBPoly, dataListEval]
  | cons a rows ih =>
      simp only [weightedRows, evalBPoly, dataListEval, evalRPoly_scale]
      have hh := ih (k+1)
      dsimp only [evalBPoly] at hh
      rw [hh]
      push_cast
      ring

theorem derivativeRows_cons_eval (rows : BPoly) (t r : ℝ) :
    evalBPoly (weightedRows rows 1) t r =
      evalBPoly rows t r + t*evalBPoly (derivativeRows rows) t r := by
  cases rows with
  | nil => simp [weightedRows, derivativeRows, evalBPoly, dataListEval]
  | cons a rows =>
      simp only [weightedRows, derivativeRows, evalBPoly, dataListEval, evalRPoly_scale]
      have hh := weightedRows_succ rows 1 t r
      dsimp only [evalBPoly] at hh
      rw [hh]
      push_cast
      ring

theorem hasDerivAt_evalBPoly (rows : BPoly) (t r : ℝ) :
    HasDerivAt (fun x => evalBPoly rows x r) (evalBPoly (derivativeRows rows) t r) t := by
  induction rows with
  | nil => simpa [derivativeRows, evalBPoly, dataListEval] using hasDerivAt_const t (0 : ℝ)
  | cons a rows ih =>
      have h := HasDerivAt.add (hasDerivAt_const t (evalRPoly a r))
        (HasDerivAt.mul (hasDerivAt_id t) ih)
      have hf : (fun _ : ℝ => evalRPoly a r) +
          id * (fun x => evalBPoly rows x r) =
          (fun x => evalRPoly a r + x * evalBPoly rows x r) := by
        funext x
        rfl
      rw [hf] at h
      simp only [zero_add, one_mul, id_eq] at h
      rw [← derivativeRows_cons_eval rows t r] at h
      exact h

theorem evalBPoly_derivativeRows (rows : BPoly) (t r : ℝ) :
    evalBPoly (derivativeRows rows) t r = deriv (fun x => evalBPoly rows x r) t :=
  (hasDerivAt_evalBPoly rows t r).deriv.symm

end DiskCovering.N12.Lower.Exact.BivariatePolynomial
