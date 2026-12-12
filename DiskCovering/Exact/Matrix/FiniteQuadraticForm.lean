module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Finite quadratic-form identities used by exact matrix certificates.

All matrices and row families are parameters.  In particular the Gram
identity does not assume that the weights are positive: positivity belongs
to the consumer that certifies the actual quadratic form.
-/
namespace DiskCovering.Exact.Matrix.FiniteQuadraticForm

open scoped BigOperators

def quad {ι : Type*} [Fintype ι]
    (M : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, M i j * x i * x j

theorem quad_sub {ι : Type*} [Fintype ι]
    (M N : ι → ι → ℝ) (x : ι → ℝ) :
    quad (fun i j => M i j - N i j) x = quad M x - quad N x := by
  simp only [quad, sub_mul, Finset.sum_sub_distrib]

theorem quad_gram_identity {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : ι → ι → ℝ) (row : κ → ι → ℝ) (weight : κ → ℝ)
    (hM : ∀ i j, M i j = ∑ k, weight k * row k i * row k j)
    (x : ι → ℝ) :
    quad M x = ∑ k, weight k * (∑ i, row k i * x i) ^ 2 := by
  simp only [quad, hM, Finset.sum_mul]
  calc
    (∑ i, ∑ j, ∑ k, weight k * row k i * row k j * x i * x j) =
        ∑ i, ∑ k, ∑ j, weight k * row k i * row k j * x i * x j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, weight k * row k i * row k j * x i * x j :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [pow_two, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- Back substitution for a triangular matrix.  This elementary construction
avoids selecting a determinant or nonsingular-inverse convention. -/
theorem upper_mulVec_surjective : ∀ {n : Nat} (R : Fin n → Fin n → ℝ),
    (∀ i, R i i ≠ 0) →
    (∀ i j, j < i → R i j = 0) →
    Function.Surjective (Matrix.mulVec R) := by
  intro n
  induction n with
  | zero =>
    intro R _ _ d
    refine ⟨fun i => Fin.elim0 i, ?_⟩
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    intro R hdiag hupper d
    let T : Fin n → Fin n → ℝ := fun i j => R i.succ j.succ
    have hdiagT : ∀ i, T i i ≠ 0 := fun i => hdiag i.succ
    have hupperT : ∀ i j, j < i → T i j = 0 := by
      intro i j hij
      exact hupper i.succ j.succ (by simpa using hij)
    obtain ⟨y, hy⟩ := ih T hdiagT hupperT (fun i => d i.succ)
    let x : Fin (n + 1) → ℝ := Fin.cons
      ((d 0 - ∑ j : Fin n, R 0 j.succ * y j) / R 0 0) y
    refine ⟨x, ?_⟩
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · change (∑ j, R 0 j * x j) = d 0
      rw [Fin.sum_univ_succ]
      simp only [x, Fin.cons_zero, Fin.cons_succ]
      field_simp [hdiag 0]; ring
    · change (∑ j, R k.succ j * x j) = d k.succ
      rw [Fin.sum_univ_succ]
      have hz : R k.succ 0 = 0 := hupper k.succ 0 (Nat.zero_lt_succ k.val)
      rw [hz, zero_mul, zero_add]
      simpa only [x, Fin.cons_succ, Matrix.mulVec, dotProduct, T] using
        congrFun hy k

end DiskCovering.Exact.Matrix.FiniteQuadraticForm
