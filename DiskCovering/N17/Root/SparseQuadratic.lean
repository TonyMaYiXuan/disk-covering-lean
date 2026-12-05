module

public import DiskCovering.Exact.Root.PolynomialContraction

@[expose] public section
/-! Sparse rational quadratic rows, with exact expansion and a sup-norm
remainder estimate. The finite certificate evaluates these same rows over
`ℚ`; the root theorem evaluates them over `ℝ`. -/

namespace DiskCovering.N17.Root.SparseQuadratic

open scoped BigOperators Matrix

structure LinearTerm (n : ℕ) where
  coefficient : ℚ
  index : Fin n
  deriving DecidableEq, Repr

structure QuadraticTerm (n : ℕ) where
  coefficient : ℚ
  left : Fin n
  right : Fin n
  deriving DecidableEq, Repr

structure Row (n : ℕ) where
  constant : ℚ
  linear : List (LinearTerm n)
  quadratic : List (QuadraticTerm n)
  deriving DecidableEq, Repr

variable {n : ℕ} {R : Type*} [Field R]

def linearEval : List (LinearTerm n) → (Fin n → R) → R
  | [], _ => 0
  | t :: ts, x => (t.coefficient : R) * x t.index + linearEval ts x

def quadraticEval : List (QuadraticTerm n) → (Fin n → R) → R
  | [], _ => 0
  | t :: ts, x => (t.coefficient : R) * x t.left * x t.right + quadraticEval ts x

def linearJac : List (LinearTerm n) → Fin n → R
  | [], _ => 0
  | t :: ts, j => (if t.index = j then (t.coefficient : R) else 0) + linearJac ts j

def quadraticJac : List (QuadraticTerm n) → (Fin n → R) → Fin n → R
  | [], _, _ => 0
  | t :: ts, c, j =>
      (if t.left = j then (t.coefficient : R) * c t.right else 0) +
      (if t.right = j then (t.coefficient : R) * c t.left else 0) +
      quadraticJac ts c j

def eval (p : Row n) (x : Fin n → R) : R :=
  (p.constant : R) + linearEval p.linear x + quadraticEval p.quadratic x

def jac (p : Row n) (c : Fin n → R) (j : Fin n) : R :=
  linearJac p.linear j + quadraticJac p.quadratic c j

def mass : List (QuadraticTerm n) → ℚ
  | [] => 0
  | t :: ts => |t.coefficient| + mass ts

theorem mass_nonneg (ts : List (QuadraticTerm n)) : 0 ≤ mass ts := by
  induction ts with
  | nil => simp [mass]
  | cons t ts ih => exact add_nonneg (abs_nonneg _) ih

theorem linearEval_add (ts : List (LinearTerm n)) (c h : Fin n → R) :
    linearEval ts (c + h) = linearEval ts c + linearEval ts h := by
  induction ts with
  | nil => simp [linearEval]
  | cons t ts ih => simp only [linearEval, Pi.add_apply, ih]; ring

theorem linearEval_eq_sum (ts : List (LinearTerm n)) (h : Fin n → R) :
    linearEval ts h = ∑ j, linearJac ts j * h j := by
  induction ts with
  | nil => simp [linearEval, linearJac]
  | cons t ts ih =>
      simp only [linearEval, linearJac, add_mul, Finset.sum_add_distrib, ← ih]
      simp [ite_mul]

theorem quadraticEval_add (ts : List (QuadraticTerm n)) (c h : Fin n → R) :
    quadraticEval ts (c + h) = quadraticEval ts c +
      (∑ j, quadraticJac ts c j * h j) + quadraticEval ts h := by
  induction ts with
  | nil => simp [quadraticEval, quadraticJac]
  | cons t ts ih =>
      simp only [quadraticEval, quadraticJac, Pi.add_apply, ih,
        add_mul, Finset.sum_add_distrib]
      simp only [ite_mul, zero_mul]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring

theorem eval_add (p : Row n) (c h : Fin n → R) :
    eval p (c + h) = eval p c + (∑ j, jac p c j * h j) +
      quadraticEval p.quadratic h := by
  simp only [eval, jac, linearEval_add, quadraticEval_add, add_mul,
    Finset.sum_add_distrib, ← linearEval_eq_sum]
  ring

@[simp] theorem linearEval_cast (ts : List (LinearTerm n)) (x : Fin n → ℚ) :
    linearEval ts (fun i => (x i : ℝ)) = ((linearEval ts x : ℚ) : ℝ) := by
  induction ts with
  | nil => simp [linearEval]
  | cons t ts ih => simp [linearEval, ih]

@[simp] theorem quadraticEval_cast (ts : List (QuadraticTerm n)) (x : Fin n → ℚ) :
    quadraticEval ts (fun i => (x i : ℝ)) = ((quadraticEval ts x : ℚ) : ℝ) := by
  induction ts with
  | nil => simp [quadraticEval]
  | cons t ts ih => simp [quadraticEval, ih]

@[simp] theorem linearJac_cast (ts : List (LinearTerm n)) (j : Fin n) :
    (linearJac ts j : ℝ) = ((linearJac ts j : ℚ) : ℝ) := by
  induction ts with
  | nil => simp [linearJac]
  | cons t ts ih => by_cases h : t.index = j <;> simp [linearJac, h, ih]

@[simp] theorem quadraticJac_cast (ts : List (QuadraticTerm n))
    (x : Fin n → ℚ) (j : Fin n) :
    quadraticJac ts (fun i => (x i : ℝ)) j = ((quadraticJac ts x j : ℚ) : ℝ) := by
  induction ts with
  | nil => simp [quadraticJac]
  | cons t ts ih =>
      by_cases hl : t.left = j <;> by_cases hr : t.right = j <;>
        simp [quadraticJac, hl, hr, ih]

@[simp] theorem eval_cast (p : Row n) (x : Fin n → ℚ) :
    eval p (fun i => (x i : ℝ)) = ((eval p x : ℚ) : ℝ) := by simp [eval]

@[simp] theorem jac_cast (p : Row n) (x : Fin n → ℚ) (j : Fin n) :
    jac p (fun i => (x i : ℝ)) j = ((jac p x j : ℚ) : ℝ) := by simp [jac]

theorem abs_coordinate_le_norm (x : Fin n → ℝ) (i : Fin n) :
    |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i

theorem product_difference_bound {u v x y ρ d : ℝ}
    (hv : |v| ≤ ρ) (hx : |x| ≤ ρ)
    (hu : |u - x| ≤ d) (hy : |v - y| ≤ d)
    (hρ : 0 ≤ ρ) (hd : 0 ≤ d) :
    |u * v - x * y| ≤ 2 * ρ * d := by
  calc
    |u * v - x * y| = |(u - x) * v + x * (v - y)| := by congr 1; ring
    _ ≤ |(u - x) * v| + |x * (v - y)| := abs_add_le _ _
    _ = |u - x| * |v| + |x| * |v - y| := by rw [abs_mul, abs_mul]
    _ ≤ d * ρ + ρ * d := add_le_add
      (mul_le_mul hu hv (abs_nonneg _) hd)
      (mul_le_mul hx hy (abs_nonneg _) hρ)
    _ = 2 * ρ * d := by ring

theorem quadratic_difference_bound (ts : List (QuadraticTerm n))
    (h k : Fin n → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hh : ‖h‖ ≤ ρ) (hk : ‖k‖ ≤ ρ) :
    |quadraticEval ts h - quadraticEval ts k| ≤
      2 * (mass ts : ℝ) * ρ * ‖h - k‖ := by
  induction ts with
  | nil => simp [quadraticEval, mass]
  | cons t ts ih =>
      have hp : |h t.left * h t.right - k t.left * k t.right| ≤
          2 * ρ * ‖h - k‖ := product_difference_bound
        ((abs_coordinate_le_norm h t.right).trans hh)
        ((abs_coordinate_le_norm k t.left).trans hk)
        (by simpa only [Pi.sub_apply] using abs_coordinate_le_norm (h - k) t.left)
        (by simpa only [Pi.sub_apply] using abs_coordinate_le_norm (h - k) t.right)
        hρ (norm_nonneg _)
      have ht : |(t.coefficient : ℝ) * h t.left * h t.right -
          (t.coefficient : ℝ) * k t.left * k t.right| ≤
          |(t.coefficient : ℝ)| * (2 * ρ * ‖h - k‖) := by
        calc
          _ = |(t.coefficient : ℝ)| *
              |h t.left * h t.right - k t.left * k t.right| := by
            rw [← abs_mul]
            congr 1
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hp (abs_nonneg _)
      calc
        _ = |((t.coefficient : ℝ) * h t.left * h t.right -
            (t.coefficient : ℝ) * k t.left * k t.right) +
            (quadraticEval ts h - quadraticEval ts k)| := by
          simp only [quadraticEval]
          congr 1
          ring
        _ ≤ |(t.coefficient : ℝ) * h t.left * h t.right -
            (t.coefficient : ℝ) * k t.left * k t.right| +
            |quadraticEval ts h - quadraticEval ts k| := abs_add_le _ _
        _ ≤ |(t.coefficient : ℝ)| * (2 * ρ * ‖h - k‖) +
            2 * (mass ts : ℝ) * ρ * ‖h - k‖ := add_le_add ht ih
        _ = _ := by simp only [mass, Rat.cast_add, Rat.cast_abs]; ring

theorem system_expansion (p : Fin n → Row n) (c h : Fin n → ℝ) :
    (fun i => eval (p i) (c + h)) =
      (fun i => eval (p i) c) + (fun i j => jac (p i) c j) *ᵥ h +
      (fun i => quadraticEval (p i).quadratic h) := by
  funext i
  exact eval_add (p i) c h

theorem system_remainder_bound (p : Fin n → Row n) (C ρ : ℝ)
    (hC : 0 ≤ C) (hρ : 0 ≤ ρ)
    (hmass : ∀ i, (mass (p i).quadratic : ℝ) ≤ C)
    (h k : Fin n → ℝ) (hh : ‖h‖ ≤ ρ) (hk : ‖k‖ ≤ ρ) :
    ‖(fun i => quadraticEval (p i).quadratic h) -
       (fun i => quadraticEval (p i).quadratic k)‖ ≤
      (2 * C * ρ) * ‖h - k‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (2 * C * ρ) * ‖h - k‖)).mpr
  intro i
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  exact (quadratic_difference_bound (p i).quadratic h k ρ hρ hh hk).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hmass i) (by norm_num : (0 : ℝ) ≤ 2)) hρ)
      (norm_nonneg _))

def linearMass : List (LinearTerm n) → ℚ
  | [] => 0
  | t :: ts => |t.coefficient| + linearMass ts

theorem linearMass_nonneg (ts : List (LinearTerm n)) : 0 ≤ linearMass ts := by
  induction ts with
  | nil => simp [linearMass]
  | cons t ts ih => exact add_nonneg (abs_nonneg _) ih

theorem linear_difference_bound (ts : List (LinearTerm n))
    (h k : Fin n → ℝ) :
    |linearEval ts h - linearEval ts k| ≤ (linearMass ts : ℝ) * ‖h - k‖ := by
  induction ts with
  | nil => simp [linearEval, linearMass]
  | cons t ts ih =>
      have ht : |(t.coefficient : ℝ) * h t.index -
          (t.coefficient : ℝ) * k t.index| ≤
          |(t.coefficient : ℝ)| * ‖h - k‖ := by
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (by simpa only [Pi.sub_apply] using abs_coordinate_le_norm (h - k) t.index)
          (abs_nonneg _)
      calc
        _ = |((t.coefficient : ℝ) * h t.index -
            (t.coefficient : ℝ) * k t.index) +
            (linearEval ts h - linearEval ts k)| := by
          simp only [linearEval]
          congr 1
          ring
        _ ≤ |(t.coefficient : ℝ) * h t.index - (t.coefficient : ℝ) * k t.index| +
            |linearEval ts h - linearEval ts k| := abs_add_le _ _
        _ ≤ |(t.coefficient : ℝ)| * ‖h - k‖ + (linearMass ts : ℝ) * ‖h - k‖ :=
          add_le_add ht ih
        _ = _ := by simp only [linearMass, Rat.cast_add, Rat.cast_abs]; ring

/-- A convenient uniform bound for polynomial coordinate recovery on the
radius-two sup ball. -/
theorem eval_difference_bound (p : Row n) (h k : Fin n → ℝ)
    (hh : ‖h‖ ≤ 2) (hk : ‖k‖ ≤ 2) :
    |eval p h - eval p k| ≤
      ((linearMass p.linear : ℝ) + 4 * (mass p.quadratic : ℝ)) * ‖h - k‖ := by
  have hl := linear_difference_bound p.linear h k
  have hq := quadratic_difference_bound p.quadratic h k 2 (by norm_num) hh hk
  calc
    _ = |(linearEval p.linear h - linearEval p.linear k) +
        (quadraticEval p.quadratic h - quadraticEval p.quadratic k)| := by
      simp only [eval]
      congr 1
      ring
    _ ≤ |linearEval p.linear h - linearEval p.linear k| +
        |quadraticEval p.quadratic h - quadraticEval p.quadratic k| := abs_add_le _ _
    _ ≤ (linearMass p.linear : ℝ) * ‖h - k‖ +
        2 * (mass p.quadratic : ℝ) * 2 * ‖h - k‖ := add_le_add hl hq
    _ = _ := by ring

end DiskCovering.N17.Root.SparseQuadratic
