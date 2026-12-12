module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Integer
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Tactic

@[expose] public section

namespace DiskCovering.Exact.Matrix

/-- An exact rational LDL factorization, positive pivots, and a checked right
inverse for L prove positive definiteness over the reals. None of the rational
certificate entries are trusted without the displayed equalities. -/
theorem rational_ldl_posDef {n : Type*} [Fintype n] [DecidableEq n]
    (H L Linv : Matrix n n ℚ) (d : n → ℚ)
    (hfactor : H = L*Matrix.diagonal d*L.transpose)
    (hinverse : L*Linv = 1) (hpositive : ∀ i, 0 < d i) :
    (H.map ((↑) : ℚ → ℝ)).PosDef := by
  let LR := L.map ((↑) : ℚ → ℝ)
  let IR := Linv.map ((↑) : ℚ → ℝ)
  let DR := Matrix.diagonal (fun i => (d i : ℝ))
  have hd : (Matrix.diagonal d).map ((↑) : ℚ → ℝ) = DR := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [DR, Matrix.diagonal, Matrix.map_apply]
    · simp [DR, Matrix.diagonal, Matrix.map_apply, h]
  have h1 : (1 : Matrix n n ℚ).map ((↑) : ℚ → ℝ) = 1 := by
    ext i j
    simp [Matrix.one_apply, Matrix.map_apply, apply_ite]
  have hf := congrArg (fun M : Matrix n n ℚ => M.map ((↑) : ℚ → ℝ)) hfactor
  rw [Matrix.map_mul_ratCast, Matrix.map_mul_ratCast, hd] at hf
  change H.map ((↑) : ℚ → ℝ) = LR*DR*LR.transpose at hf
  have hi := congrArg (fun M : Matrix n n ℚ => M.map ((↑) : ℚ → ℝ)) hinverse
  rw [Matrix.map_mul_ratCast, h1] at hi
  change LR*IR = 1 at hi
  have hInjective : Function.Injective LR.vecMul := by
    intro x y hxy
    have h := congrArg (fun z => Matrix.vecMul z IR) hxy
    simpa only [Matrix.vecMul_vecMul, hi, Matrix.vecMul_one] using h
  have hp : DR.PosDef := Matrix.PosDef.diagonal
    (fun i => Rat.cast_pos.mpr (hpositive i))
  rw [hf]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hp.mul_mul_conjTranspose_same hInjective

end DiskCovering.Exact.Matrix
