module

public import DiskCovering.Exact.Root.RationalContractionBounds
public import Mathlib.Tactic

@[expose] public section

namespace DiskCovering.N13.Root

inductive Term (n : ℕ) where
  | constant (a : ℤ)
  | linear (a : ℤ) (i : Fin n)
  | quadratic (a : ℤ) (i j : Fin n)
  deriving DecidableEq

variable {n : ℕ} {R : Type*} [CommRing R]

def Term.eval (t : Term n) (x : Fin n → R) : R :=
  match t with
  | .constant a => a
  | .linear a i => a * x i
  | .quadratic a i j => a * x i * x j

def Term.partial (t : Term n) (x : Fin n → R) (k : Fin n) : R :=
  match t with
  | .constant _ => 0
  | .linear a i => if k = i then a else 0
  | .quadratic a i j =>
    (if k = i then a * x j else 0) + (if k = j then a * x i else 0)

def Term.rem (t : Term n) (h : Fin n → R) : R :=
  match t with
  | .constant _ => 0
  | .linear _ _ => 0
  | .quadratic a i j => a * h i * h j

def Term.weight (t : Term n) : ℚ :=
  match t with
  | .constant _ => 0
  | .linear _ _ => 0
  | .quadratic a _ _ => |(a : ℚ)|

def rowEval (p : List (Term n)) (x : Fin n → R) : R :=
  (p.map (fun t => t.eval x)).sum

def rowPartial (p : List (Term n)) (x : Fin n → R) (j : Fin n) : R :=
  (p.map (fun t => t.partial x j)).sum

def rowRem (p : List (Term n)) (h : Fin n → R) : R :=
  (p.map (fun t => t.rem h)).sum

def rowWeight (p : List (Term n)) : ℚ := (p.map Term.weight).sum

theorem Term.expand (t : Term n) (c h : Fin n → ℝ) :
    t.eval (c+h) = t.eval c + (∑ j, t.partial c j * h j) + t.rem h := by
  cases t with
  | constant a => simp [Term.eval, Term.partial, Term.rem]
  | linear a i =>
    simp [Term.eval, Term.partial, Term.rem, ite_mul, mul_add]
  | quadratic a i j =>
    simp [Term.eval, Term.partial, Term.rem, add_mul, ite_mul, Finset.sum_add_distrib]
    ring

theorem row_expand (p : List (Term n)) (c h : Fin n → ℝ) :
    rowEval p (c+h) = rowEval p c + (∑ j, rowPartial p c j * h j) + rowRem p h := by
  induction p with
  | nil => simp [rowEval, rowPartial, rowRem]
  | cons t p ih =>
    simp only [rowEval, rowPartial, rowRem, List.map_cons, List.sum_cons] at ih ⊢
    rw [t.expand c h, ih]
    simp only [add_mul, Finset.sum_add_distrib]
    ring

theorem row_eval_cast (p : List (Term n)) (c : Fin n → ℚ) :
    rowEval p (fun j => (c j : ℝ)) = ((rowEval p c : ℚ) : ℝ) := by
  induction p with
  | nil => simp [rowEval]
  | cons t p ih =>
    simp only [rowEval, List.map_cons, List.sum_cons, Rat.cast_add] at ih ⊢
    rw [ih]
    cases t <;> simp [Term.eval]

theorem row_partial_cast (p : List (Term n)) (c : Fin n → ℚ) (j : Fin n) :
    rowPartial p (fun k => (c k : ℝ)) j = ((rowPartial p c j : ℚ) : ℝ) := by
  induction p with
  | nil => simp [rowPartial]
  | cons t p ih =>
    simp only [rowPartial, List.map_cons, List.sum_cons, Rat.cast_add] at ih ⊢
    rw [ih]
    cases t with
    | constant a => simp [Term.partial]
    | linear a i => by_cases h : j = i <;> simp [Term.partial, h]
    | quadratic a i k =>
      simp only [Term.partial]
      split_ifs <;> push_cast <;> rfl

private theorem coordinate_abs (x : Fin n → ℝ) (i : Fin n) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i

private theorem product_difference {ρ : ℝ} (h k : Fin n → ℝ)
    (hh : ‖h‖ ≤ ρ) (hk : ‖k‖ ≤ ρ) (i j : Fin n) :
    |h i * h j - k i * k j| ≤ 2 * ρ * ‖h-k‖ := by
  have hd (s : Fin n) : |h s-k s| ≤ ‖h-k‖ := coordinate_abs (h-k) s
  rw [show h i * h j - k i * k j = h i * (h j-k j) + (h i-k i) * k j by ring]
  calc
    _ ≤ |h i * (h j-k j)| + |(h i-k i) * k j| := abs_add_le _ _
    _ ≤ ρ * ‖h-k‖ + ‖h-k‖ * ρ := by
      rw [abs_mul, abs_mul]
      exact add_le_add
        (mul_le_mul ((coordinate_abs h i).trans hh) (hd j) (abs_nonneg _) ((norm_nonneg _).trans hh))
        (mul_le_mul (hd i) ((coordinate_abs k j).trans hk) (abs_nonneg _) (norm_nonneg _))
    _ = _ := by ring

private theorem term_difference (t : Term n) {ρ : ℝ} (h k : Fin n → ℝ)
    (hh : ‖h‖ ≤ ρ) (hk : ‖k‖ ≤ ρ) :
    |t.rem h-t.rem k| ≤ (t.weight : ℝ) * (2 * ρ * ‖h-k‖) := by
  cases t with
  | constant a => simp [Term.rem, Term.weight]
  | linear a i => simp [Term.rem, Term.weight]
  | quadratic a i j =>
    have ha : (((a : ℚ) : ℝ)) = (a : ℝ) := by norm_cast
    simp only [Term.rem, Term.weight, Rat.cast_abs, ha]
    rw [show (a : ℝ)*h i*h j-a*k i*k j = a*(h i*h j-k i*k j) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left (product_difference h k hh hk i j) (abs_nonneg _)

theorem row_difference (p : List (Term n)) {ρ : ℝ} (h k : Fin n → ℝ)
    (hh : ‖h‖ ≤ ρ) (hk : ‖k‖ ≤ ρ) :
    |rowRem p h-rowRem p k| ≤ (rowWeight p : ℝ) * (2*ρ*‖h-k‖) := by
  induction p with
  | nil => simp [rowRem, rowWeight]
  | cons t p ih =>
    change |(t.rem h + rowRem p h)-(t.rem k + rowRem p k)| ≤
      ((t.weight + rowWeight p : ℚ) : ℝ) * (2*ρ*‖h-k‖)
    rw [add_sub_add_comm, Rat.cast_add, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (term_difference t h k hh hk) ih)

end DiskCovering.N13.Root
