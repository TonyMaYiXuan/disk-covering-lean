module

public import DiskCovering.N17.Lower.Candidate.IsolationForm
public import DiskCovering.N17.Lower.Candidate.IsolationTransform
public import DiskCovering.N17.Root.MultiplierBounds

@[expose] public section

/-! Mathematical consequences of the original 82-dimensional isolation
check. The large finite evaluation is kept in `IsolationData` so this proof
can be checked independently with the finite obligation explicit. -/

namespace DiskCovering.N17.Lower.Candidate.IsolationCriterion

open Energy.Graph.IntervalMatrixPositive DiskCovering.N17.Lower.Candidate.IsolationForm DiskCovering.N17.Lower.Candidate.IsolationTransform

def check : Bool := dominanceCheckArray transform matrixBounds

theorem positive (hcheck : check = true) (x : Fin 157 → ℝ) (hx : Root.OriginalData.Box x)
    (d : Fin 82 → ℝ) (hd : d ≠ 0) :
    0 < Energy.Graph.GramDomination.quad (matrix x) d := by
  change dominanceCheckArray transform matrixBounds = true at hcheck
  rw [dominanceCheckArray_eq] at hcheck
  exact congruence_positive transform matrixBounds triangular hcheck
    (matrix x) (matrixBounds_contains x hx) d hd

theorem weights_nonnegative (x : Fin 157 → ℝ) (hx : Root.OriginalData.Box x)
    (e : Fin 63) : 0 ≤ weight x e := by
  simpa [weight, weightIndex, Root.MultiplierBounds.rodIndex] using
    (Root.MultiplierBounds.rod_positive x hx e).le

theorem mu_lower (x : Fin 157 → ℝ) (hx : Root.OriginalData.Box x)
    (a : Fin 11) : -(nu : ℝ) ≤ mu x a := by
  simpa [mu, muIndex, nu, Root.MultiplierBounds.anchorIndex,
    Root.MultiplierBounds.anchorBound] using
    Root.MultiplierBounds.anchor_lower x hx a

theorem isolation_margin : 2*gamma*nu^2*ballSquared < lam := by
  norm_num [gamma,nu,ballSquared,lam]

end DiskCovering.N17.Lower.Candidate.IsolationCriterion
