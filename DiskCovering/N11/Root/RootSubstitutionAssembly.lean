module

public import DiskCovering.N11.Root.RootSubstitutionPow2Eval

@[expose] public section

namespace DiskCovering.N11.RootSubstitution11
open BoundedPolynomialCircuit

/-! Assemble the three accepted equations before substituting large data.
This keeps kernel elaboration from trying to unfold decoded coefficients. -/
theorem checkPow2_of_three (p a c d : List ℤ) (groups : List Group)
    (q0 q1 q2 : List ℤ) (bits : ℕ)
    (bounds : ∀ kind : Fin 3,
      (residueExpr p a c d groups (![q0,q1,q2] kind) kind).bound < 2^bits)
    (h0 : evalExprIntPow2 (residueExpr p a c d groups q0 0) bits = 0)
    (h1 : evalExprIntPow2 (residueExpr p a c d groups q1 1) bits = 0)
    (h2 : evalExprIntPow2 (residueExpr p a c d groups q2 2) bits = 0) :
    checkPow2 p a c d groups ![q0,q1,q2] bits = true := by
  simp only [checkPow2, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨bounds, ?_⟩
  intro kind
  rw [evalResidueIntPow2_eq]
  fin_cases kind
  · exact h0
  · exact h1
  · exact h2

end DiskCovering.N11.RootSubstitution11
