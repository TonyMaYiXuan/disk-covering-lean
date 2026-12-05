module

public import DiskCovering.N27.Lower.Candidate.Stress.StressChart
public import DiskCovering.N27.Root.Binding
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart
noncomputable section
open scoped BigOperators Matrix

def gradient (x : Ambient) : Matrix Equation (Fin 21) ℝ :=
![![((-2 : ℝ)*((1 : ℝ)*x 9 + (-1 : ℝ)*x 0)), ((-6 : ℝ)*((1 : ℝ)*x 10 + (-1 : ℝ)*x 1)), 0, 0, 0, 0, 0, 0, 0, ((2 : ℝ)*((1 : ℝ)*x 9 + (-1 : ℝ)*x 0)), ((6 : ℝ)*((1 : ℝ)*x 10 + (-1 : ℝ)*x 1)), 0, 0, 0, 0, 0, 0, 0, 0, 0, (-(2*x 20))], ![0, 0, 0, 0, 0, 0, ((-2 : ℝ)*((1 : ℝ)*x 9 + (-1 : ℝ)*x 6)), ((-6 : ℝ)*((1 : ℝ)*x 10 + (-1 : ℝ)*x 7)), 0, ((2 : ℝ)*((1 : ℝ)*x 9 + (-1 : ℝ)*x 6)), ((6 : ℝ)*((1 : ℝ)*x 10 + (-1 : ℝ)*x 7)), 0, 0, 0, 0, 0, 0, 0, 0, 0, (-(2*x 20))], ![0, 0, ((-2 : ℝ)*((1 : ℝ)*x 9 + (-1 : ℝ)*x 2)), ((6 : ℝ)*((1 : ℝ)*x 10 + (1 : ℝ)*x 3)), 0, 0, 0, 0, 0, ((2 : ℝ)*((1 : ℝ)*x 9 + (-1 : ℝ)*x 2)), ((6 : ℝ)*((1 : ℝ)*x 10 + (1 : ℝ)*x 3)), 0, 0, 0, 0, 0, 0, 0, 0, 0, (-(2*x 20))], ![((-2 : ℝ)*((1 : ℝ)*x 11 + (-1 : ℝ)*x 0)), ((-6 : ℝ)*((1 : ℝ)*x 12 + (-1 : ℝ)*x 1)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((2 : ℝ)*((1 : ℝ)*x 11 + (-1 : ℝ)*x 0)), ((6 : ℝ)*((1 : ℝ)*x 12 + (-1 : ℝ)*x 1)), 0, 0, 0, 0, 0, 0, 0, (-(2*x 20))], ![0, 0, 0, 0, 0, 0, ((-2 : ℝ)*((1 : ℝ)*x 11 + (-1 : ℝ)*x 6)), ((-6 : ℝ)*((1 : ℝ)*x 12 + (-1 : ℝ)*x 7)), 0, 0, 0, ((2 : ℝ)*((1 : ℝ)*x 11 + (-1 : ℝ)*x 6)), ((6 : ℝ)*((1 : ℝ)*x 12 + (-1 : ℝ)*x 7)), 0, 0, 0, 0, 0, 0, 0, (-(2*x 20))], ![0, 0, 0, 0, 0, 0, 0, 0, ((-2 : ℝ)*((1 : ℝ)*x 11 + (-1 : ℝ)*x 8)), 0, 0, ((2 : ℝ)*((1 : ℝ)*x 11 + (-1 : ℝ)*x 8)), ((6 : ℝ)*((1 : ℝ)*x 12)), 0, 0, 0, 0, 0, 0, 0, (-(2*x 20))], ![0, 0, 0, 0, ((1 : ℝ)*(((-1 / 2) : ℝ)*x 13 + ((1 / 2) : ℝ)*x 4) + (3 : ℝ)*(((-1 / 2) : ℝ)*x 13 + ((1 / 2) : ℝ)*x 4)), 0, 0, 0, 0, 0, 0, 0, 0, ((-1 : ℝ)*(((-1 / 2) : ℝ)*x 13 + ((1 / 2) : ℝ)*x 4) + (-3 : ℝ)*(((-1 / 2) : ℝ)*x 13 + ((1 / 2) : ℝ)*x 4)), 0, 0, 0, 0, 0, 0, (-(2*x 20))], ![0, 0, 0, 0, 0, 0, ((-2 : ℝ)*(((-1 / 2) : ℝ)*x 13 + (-1 : ℝ)*x 6)), ((6 : ℝ)*(((-1 / 2) : ℝ)*x 13 + (1 : ℝ)*x 7)), 0, 0, 0, 0, 0, ((-1 : ℝ)*(((-1 / 2) : ℝ)*x 13 + (-1 : ℝ)*x 6) + (-3 : ℝ)*(((-1 / 2) : ℝ)*x 13 + (1 : ℝ)*x 7)), 0, 0, 0, 0, 0, 0, (-(2*x 20))], ![0, 0, 0, 0, 0, ((1 : ℝ)*((1 : ℝ)*x 14 + ((1 / 2) : ℝ)*x 5) + (-3 : ℝ)*(((-1 / 2) : ℝ)*x 5)), 0, 0, 0, 0, 0, 0, 0, 0, ((2 : ℝ)*((1 : ℝ)*x 14 + ((1 / 2) : ℝ)*x 5)), 0, 0, 0, 0, 0, (-(2*x 20))], ![0, 0, 0, 0, 0, 0, 0, 0, ((-2 : ℝ)*((1 : ℝ)*x 14 + (-1 : ℝ)*x 8)), 0, 0, 0, 0, 0, ((2 : ℝ)*((1 : ℝ)*x 14 + (-1 : ℝ)*x 8)), 0, 0, 0, 0, 0, (-(2*x 20))], ![0, 0, 0, 0, 0, ((1 : ℝ)*(((1 / 2) : ℝ)*x 15 + ((1 / 2) : ℝ)*x 5) + (-3 : ℝ)*(((-1 / 2) : ℝ)*x 15 + ((-1 / 2) : ℝ)*x 5)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((1 : ℝ)*(((1 / 2) : ℝ)*x 15 + ((1 / 2) : ℝ)*x 5) + (-3 : ℝ)*(((-1 / 2) : ℝ)*x 15 + ((-1 / 2) : ℝ)*x 5)), 0, 0, 0, 0, (-(2*x 20))], ![0, 0, 0, 0, 0, 0, ((-2 : ℝ)*(((1 / 2) : ℝ)*x 15 + (-1 : ℝ)*x 6)), ((-6 : ℝ)*(((-1 / 2) : ℝ)*x 15 + (-1 : ℝ)*x 7)), 0, 0, 0, 0, 0, 0, 0, ((1 : ℝ)*(((1 / 2) : ℝ)*x 15 + (-1 : ℝ)*x 6) + (-3 : ℝ)*(((-1 / 2) : ℝ)*x 15 + (-1 : ℝ)*x 7)), 0, 0, 0, 0, (-(2*x 20))], ![((-2 : ℝ)*((-1 : ℝ)*x 0 + (1 : ℝ))), ((-6 : ℝ)*((-1 : ℝ)*x 1)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-(2*x 20))], ![((-2 : ℝ)*((1 : ℝ)*x 16 + (-1 : ℝ)*x 0)), ((-6 : ℝ)*((1 : ℝ)*x 17 + (-1 : ℝ)*x 1)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((2 : ℝ)*((1 : ℝ)*x 16 + (-1 : ℝ)*x 0)), ((6 : ℝ)*((1 : ℝ)*x 17 + (-1 : ℝ)*x 1)), 0, 0, (-(2*x 20))], ![0, 0, ((-2 : ℝ)*((1 : ℝ)*x 16 + (-1 : ℝ)*x 2)), ((6 : ℝ)*((1 : ℝ)*x 17 + (1 : ℝ)*x 3)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((2 : ℝ)*((1 : ℝ)*x 16 + (-1 : ℝ)*x 2)), ((6 : ℝ)*((1 : ℝ)*x 17 + (1 : ℝ)*x 3)), 0, 0, (-(2*x 20))], ![0, 0, ((-2 : ℝ)*((1 : ℝ)*x 18 + (-1 : ℝ)*x 2)), ((-6 : ℝ)*((1 : ℝ)*x 19 + (-1 : ℝ)*x 3)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((2 : ℝ)*((1 : ℝ)*x 18 + (-1 : ℝ)*x 2)), ((6 : ℝ)*((1 : ℝ)*x 19 + (-1 : ℝ)*x 3)), (-(2*x 20))], ![0, 0, 0, 0, ((1 : ℝ)*((1 : ℝ)*x 18 + ((1 / 2) : ℝ)*x 4) + (3 : ℝ)*((1 : ℝ)*x 19 + ((1 / 2) : ℝ)*x 4)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((2 : ℝ)*((1 : ℝ)*x 18 + ((1 / 2) : ℝ)*x 4)), ((6 : ℝ)*((1 : ℝ)*x 19 + ((1 / 2) : ℝ)*x 4)), (-(2*x 20))], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((2 : ℝ)*((1 : ℝ)*x 16)), ((6 : ℝ)*((1 : ℝ)*x 17)), 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((2 : ℝ)*((1 : ℝ)*x 18)), ((6 : ℝ)*((1 : ℝ)*x 19)), 0]]

def structuralMatrix : Matrix (Fin 16) Equation ℝ :=
![![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]]

def parameterIndex : Fin 5 → Fin 21 := ![5, 6, 12, 1, 20]
def eliminatedIndex : Fin 16 → Fin 21 := ![0, 2, 3, 4, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19]
def splitIndex : Fin 5 ⊕ Fin 16 → Fin 21
  | .inl i => parameterIndex i
  | .inr i => eliminatedIndex i

theorem splitIndex_bijective : Function.Bijective splitIndex := by decide
def coordinateEquiv : (Fin 5 ⊕ Fin 16) ≃ Fin 21 := Equiv.ofBijective splitIndex splitIndex_bijective

def levelMatrix (z : Root.Vector) : Matrix (Fin 3) Equation ℝ := ![
  (fun i => if i = 0 then 1/(z 4)^2 else 0),
  (fun i => if i = 1 then 1 else 0),
  (fun i => (if i = 16 then scale z else 0) - (if i = 0 then n0 z*closureFactor z else 0))]

def structuralBlock (z : Root.Vector) : Matrix (Fin 16) (Fin 16) ℝ :=
  (structuralMatrix*gradient (chartMap z)).submatrix id eliminatedIndex

-- Use derivative congruence to reduce each row to two scalar identities.
local macro "prove_constraint_derivative " proof:term : tactic =>
  `(tactic|
    refine (HasDerivAt.congr_deriv $proof ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => ?_) <;>
    simp only [
      constraints, gradient, weightedDist, Chart.weightedNorm, Chart.weightedDot,
      witness, center0, center2, center3, center14, center15, center18, center19, center20,
      anchor14, anchor2, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.reduceSucc, Fin.reduceFinMk,
      Matrix.cons_val]
    <;> norm_num
    <;> ring)

theorem constraints_hasDerivAt (v : ℝ → Ambient) (d : Ambient) (t : ℝ)
    (hd : ∀ i, HasDerivAt (fun s => v s i) (d i) t) (e : Equation) :
    HasDerivAt (fun s => constraints (v s) e)
      (∑ i, gradient (v t) e i*d i) t := by
  fin_cases e
  · prove_constraint_derivative (((((hd 9).add ((hd 0).const_mul (-1 : ℝ))).pow 2).add ((((hd 10).add ((hd 1).const_mul (-1 : ℝ))).pow 2).const_mul 3)).sub ((hd 20).pow 2))

  · prove_constraint_derivative (((((hd 9).add ((hd 6).const_mul (-1 : ℝ))).pow 2).add ((((hd 10).add ((hd 7).const_mul (-1 : ℝ))).pow 2).const_mul 3)).sub ((hd 20).pow 2))

  · prove_constraint_derivative (((((hd 9).add ((hd 2).const_mul (-1 : ℝ))).pow 2).add ((((hd 10).add (hd 3)).pow 2).const_mul 3)).sub ((hd 20).pow 2))

  · prove_constraint_derivative (((((hd 11).add ((hd 0).const_mul (-1 : ℝ))).pow 2).add ((((hd 12).add ((hd 1).const_mul (-1 : ℝ))).pow 2).const_mul 3)).sub ((hd 20).pow 2))

  · prove_constraint_derivative (((((hd 11).add ((hd 6).const_mul (-1 : ℝ))).pow 2).add ((((hd 12).add ((hd 7).const_mul (-1 : ℝ))).pow 2).const_mul 3)).sub ((hd 20).pow 2))

  · prove_constraint_derivative (((((hd 11).add ((hd 8).const_mul (-1 : ℝ))).pow 2).add (((hd 12).pow 2).const_mul 3)).sub ((hd 20).pow 2))

  · prove_constraint_derivative ((((((hd 13).const_mul ((-1 / 2) : ℝ)).add ((hd 4).const_mul ((1 / 2) : ℝ))).pow 2).add (((((hd 13).const_mul ((-1 / 2) : ℝ)).add ((hd 4).const_mul ((1 / 2) : ℝ))).pow 2).const_mul 3)).sub ((hd 20).pow 2))

  · prove_constraint_derivative ((((((hd 13).const_mul ((-1 / 2) : ℝ)).add ((hd 6).const_mul (-1 : ℝ))).pow 2).add (((((hd 13).const_mul ((-1 / 2) : ℝ)).add (hd 7)).pow 2).const_mul 3)).sub ((hd 20).pow 2))

  · prove_constraint_derivative (((((hd 14).add ((hd 5).const_mul ((1 / 2) : ℝ))).pow 2).add ((((hd 5).const_mul ((-1 / 2) : ℝ)).pow 2).const_mul 3)).sub ((hd 20).pow 2))

  · prove_constraint_derivative (((((hd 14).add ((hd 8).const_mul (-1 : ℝ))).pow 2).add (((hasDerivAt_const t (0 : ℝ)).pow 2).const_mul 3)).sub ((hd 20).pow 2))

  · prove_constraint_derivative ((((((hd 15).const_mul ((1 / 2) : ℝ)).add ((hd 5).const_mul ((1 / 2) : ℝ))).pow 2).add (((((hd 15).const_mul ((-1 / 2) : ℝ)).add ((hd 5).const_mul ((-1 / 2) : ℝ))).pow 2).const_mul 3)).sub ((hd 20).pow 2))

  · prove_constraint_derivative ((((((hd 15).const_mul ((1 / 2) : ℝ)).add ((hd 6).const_mul (-1 : ℝ))).pow 2).add (((((hd 15).const_mul ((-1 / 2) : ℝ)).add ((hd 7).const_mul (-1 : ℝ))).pow 2).const_mul 3)).sub ((hd 20).pow 2))

  · prove_constraint_derivative (((((hasDerivAt_const t (1 : ℝ)).add ((hd 0).const_mul (-1 : ℝ))).pow 2).add ((((hd 1).const_mul (-1 : ℝ)).pow 2).const_mul 3)).sub ((hd 20).pow 2))

  · prove_constraint_derivative (((((hd 16).add ((hd 0).const_mul (-1 : ℝ))).pow 2).add ((((hd 17).add ((hd 1).const_mul (-1 : ℝ))).pow 2).const_mul 3)).sub ((hd 20).pow 2))

  · prove_constraint_derivative (((((hd 16).add ((hd 2).const_mul (-1 : ℝ))).pow 2).add ((((hd 17).add (hd 3)).pow 2).const_mul 3)).sub ((hd 20).pow 2))

  · prove_constraint_derivative (((((hd 18).add ((hd 2).const_mul (-1 : ℝ))).pow 2).add ((((hd 19).add ((hd 3).const_mul (-1 : ℝ))).pow 2).const_mul 3)).sub ((hd 20).pow 2))

  · prove_constraint_derivative (((((hd 18).add ((hd 4).const_mul ((1 / 2) : ℝ))).pow 2).add ((((hd 19).add ((hd 4).const_mul ((1 / 2) : ℝ))).pow 2).const_mul 3)).sub ((hd 20).pow 2))

  · prove_constraint_derivative ((((hd 16).pow 2).add (((hd 17).pow 2).const_mul 3)).sub (hasDerivAt_const t (1 : ℝ)))

  · prove_constraint_derivative ((((hd 18).pow 2).add (((hd 19).pow 2).const_mul 3)).sub (hasDerivAt_const t (1 : ℝ)))

theorem structural_linear (x : Ambient) :
    structural x = structuralMatrix *ᵥ constraints x := by
  ext i; fin_cases i <;> simp [structural,structuralMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

end
end DiskCovering.N27.Upper.StressChart
