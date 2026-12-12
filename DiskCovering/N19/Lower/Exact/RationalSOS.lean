module

public import DiskCovering.Exact.Matrix.RationalMatrix
public import DiskCovering.Energy.Graph.GramDomination
public import DiskCovering.Geometry.Basic.Plane
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

/-!
Exact rational LDL witnesses have a direct sum-of-squares meaning on actual
plane vectors.  This is the small semantic kernel needed by the N19 two-ear
Gram certificates: the finite certificate is about a rational matrix, while
the vectors used by the geometry remain genuinely two-dimensional.
-/

namespace DiskCovering.N19.Lower.Exact.RationalSOS
open Geometry.Basic (dot)

open Matrix

/-- A rational LDL factorization with nonnegative pivots proves positive
semidefiniteness.  Unlike `rational_ldl_posDef`, this does not require an
inverse or a nonsingularity assumption; zero pivots are allowed. -/
theorem rational_ldl_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    (A L : Matrix n n ℚ) (d : n → ℚ)
    (hfactor : A = L * Matrix.diagonal d * L.transpose)
    (hnonneg : ∀ i, 0 ≤ d i) :
    (A.map ((↑) : ℚ → ℝ)).PosSemidef := by
  let LR := L.map ((↑) : ℚ → ℝ)
  let DR := Matrix.diagonal (fun i => (d i : ℝ))
  have hd : (Matrix.diagonal d).map ((↑) : ℚ → ℝ) = DR := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [DR, Matrix.diagonal, Matrix.map_apply]
    · simp [DR, Matrix.diagonal, Matrix.map_apply, h]
  have hf := congrArg (fun M : Matrix n n ℚ => M.map ((↑) : ℚ → ℝ)) hfactor
  rw [Matrix.map_mul_ratCast, Matrix.map_mul_ratCast, hd] at hf
  change A.map ((↑) : ℚ → ℝ) = LR * DR * LR.transpose at hf
  have hp : DR.PosSemidef := Matrix.PosSemidef.diagonal
    (fun i => Rat.cast_nonneg.mpr (hnonneg i))
  rw [hf]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hp.mul_mul_conjTranspose_same LR

/-- Pairing a positive-semidefinite matrix with the Gram matrix of actual
two-dimensional vectors is nonnegative.  The proof expands only the two
coordinates; it does not infer that a higher-dimensional Gram realization
exists. -/
def pointGramPairing {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (v : n → Point) : ℝ :=
  ∑ i, ∑ j, A i j * dot (v i) (v j)

theorem pointGramPairing_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (v : n → Point) (hA : A.PosSemidef) :
    0 ≤ pointGramPairing A v := by
  let vx : n → ℝ := fun i => (v i).1
  let vy : n → ℝ := fun i => (v i).2
  have hx := hA.dotProduct_mulVec_nonneg vx
  have hy := hA.dotProduct_mulVec_nonneg vy
  have hcoord (z : n → ℝ) :
      (∑ i, ∑ j, A i j * (z i * z j)) = star z ⬝ᵥ (A *ᵥ z) := by
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_left_comm]
  have hpair : pointGramPairing A v =
      star vx ⬝ᵥ (A *ᵥ vx) + star vy ⬝ᵥ (A *ᵥ vy) := by
    unfold pointGramPairing
    simp only [dot, mul_add, Finset.sum_add_distrib]
    rw [hcoord vx, hcoord vy]
  rw [hpair]
  exact add_nonneg hx hy

/-- Interpret an LDL witness by the same quadratic sum-of-squares theorem
used for rectangular Gram factors. -/
theorem pointGramPairing_nonneg_of_ldl {n : Type*} [Fintype n] [DecidableEq n]
    (A L : Matrix n n ℚ) (d : n → ℚ) (v : n → Point)
    (hfactor : A = L * Matrix.diagonal d * L.transpose)
    (hpivots : ∀ k, 0 ≤ d k) :
    0 ≤ pointGramPairing (A.map ((↑) : ℚ → ℝ)) v := by
  have hentries (i j : n) :
      (A i j : ℝ) = ∑ k, (d k : ℝ) * (L i k : ℝ) * (L j k : ℝ) := by
    have hq : A i j = ∑ k, d k * L i k * L j k := by
      rw [hfactor, Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    exact_mod_cast hq
  have hquad (x : n → ℝ) : 0 ≤ Energy.Graph.GramDomination.quad (fun i j => (A i j : ℝ)) x :=
    Energy.Graph.GramDomination.quad_nonneg_of_gram _ (fun k i => (L i k : ℝ))
      (fun k => (d k : ℝ)) hentries (fun k => Rat.cast_nonneg.mpr (hpivots k)) x
  simpa only [pointGramPairing, dot, mul_add, Finset.sum_add_distrib, mul_assoc,
    Energy.Graph.GramDomination.quad, Matrix.map_apply] using
    add_nonneg (hquad fun i => (v i).1) (hquad fun i => (v i).2)

end DiskCovering.N19.Lower.Exact.RationalSOS
