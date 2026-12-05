module

public import DiskCovering.N20.Root.QuadraticInput
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Sound sparse quadratic expansion and contraction estimates. -/
namespace DiskCovering.N20.Root.Quadratic

open scoped BigOperators Matrix

theorem sum_add {α : Type*} (f g : α → ℝ) (xs : List α) :
    sum (fun a => f a + g a) xs = sum f xs + sum g xs := by
  induction xs with
  | nil => simp [sum]
  | cons a as ih => simp [sum, ih]; ring

theorem sum_sub {α : Type*} (f g : α → ℝ) (xs : List α) :
    sum (fun a => f a - g a) xs = sum f xs - sum g xs := by
  induction xs with
  | nil => simp [sum]
  | cons a as ih => simp [sum, ih]; ring

theorem sum_mul {α : Type*} (f : α → ℝ) (xs : List α) (b : ℝ) :
    sum (fun a => f a * b) xs = sum f xs * b := by
  induction xs with
  | nil => simp [sum]
  | cons a as ih => simp [sum, ih, add_mul]

theorem sum_finset {α ι : Type*} [Fintype ι] (f : α → ι → ℝ) (xs : List α) :
    sum (fun a => ∑ i, f a i) xs = ∑ i, sum (fun a => f a i) xs := by
  induction xs with
  | nil => simp [sum]
  | cons a as ih => simp [sum, ih, Finset.sum_add_distrib]

theorem sum_congr {α R : Type*} [Zero R] [Add R] (f g : α → R) (xs : List α)
    (h : ∀ a ∈ xs, f a = g a) : sum f xs = sum g xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [sum]
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem abs_sum_le {α : Type*} (f b : α → ℝ) (xs : List α)
    (h : ∀ a ∈ xs, |f a| ≤ b a) : |sum f xs| ≤ sum b xs := by
  induction xs with
  | nil => simp [sum]
  | cons a as ih =>
    exact (abs_add_le _ _).trans
      (add_le_add (h a (by simp)) (ih (fun b hb => h b (by simp [hb]))))

theorem sum_nonneg {α : Type*} (f : α → ℝ) (xs : List α)
    (h : ∀ a ∈ xs, 0 ≤ f a) : 0 ≤ sum f xs := by
  induction xs with
  | nil => simp [sum]
  | cons a as ih =>
    exact add_nonneg (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

variable {n : ℕ}

theorem cast_sum {α : Type*} (f : α → ℚ) (xs : List α) :
    ((sum f xs : ℚ) : ℝ) = sum (fun a => (f a : ℝ)) xs := by
  induction xs with
  | nil => simp [sum]
  | cons a as ih => simp [sum, ih]

theorem Polynomial.eval_cast (p : Polynomial n) (m : Fin n → ℚ) :
    p.eval (fun i => (m i : ℝ)) = (p.evalRat m : ℝ) := by
  simp only [Polynomial.eval, Polynomial.evalRat, Rat.cast_add, cast_sum]
  congr 1
  · congr 1
    apply sum_congr
    intro t ht
    simp [LinearTerm.eval, LinearTerm.evalRat]
  · apply sum_congr
    intro t ht
    simp [QuadraticTerm.eval, QuadraticTerm.evalRat]

theorem Polynomial.partial_cast (p : Polynomial n) (m : Fin n → ℚ) (j : Fin n) :
    p.partial (fun i => (m i : ℝ)) j = (p.partialRat m j : ℝ) := by
  simp only [Polynomial.partial, Polynomial.partialRat, Rat.cast_add, cast_sum]
  congr 1
  · apply sum_congr
    intro t ht
    by_cases h : j = t.index <;> simp [LinearTerm.partial, LinearTerm.partialRat, h]
  · apply sum_congr
    intro t ht
    simp only [QuadraticTerm.partial, QuadraticTerm.partialRat, Rat.cast_add]
    split_ifs <;> simp

theorem LinearTerm.difference (t : LinearTerm n) (x y : Fin n → ℝ) :
    t.eval x - t.eval y = ∑ j, t.partial j * (x j - y j) := by
  simp [LinearTerm.eval, LinearTerm.partial, ite_mul]
  ring

theorem QuadraticTerm.difference (t : QuadraticTerm n) (m x y : Fin n → ℝ) :
    t.eval x - t.eval y =
      (∑ j, t.partial m j * (x j - y j)) + t.remainder m x y := by
  simp [QuadraticTerm.eval, QuadraticTerm.partial, QuadraticTerm.remainder,
    add_mul, ite_mul, Finset.sum_add_distrib]
  ring

theorem Polynomial.difference (p : Polynomial n) (m x y : Fin n → ℝ) :
    p.eval x - p.eval y =
      (∑ j, p.partial m j * (x j - y j)) + p.remainder m x y := by
  have hl : sum (fun t => t.eval x) p.linear - sum (fun t => t.eval y) p.linear =
      ∑ j, sum (fun t => t.partial j) p.linear * (x j - y j) := by
    rw [← sum_sub]
    calc
      sum (fun t => t.eval x - t.eval y) p.linear =
          sum (fun t => ∑ j, t.partial j * (x j - y j)) p.linear :=
        sum_congr _ _ _ (fun t _ => t.difference x y)
      _ = _ := by rw [sum_finset]; simp_rw [sum_mul]
  have hq : sum (fun t => t.eval x) p.quadratic - sum (fun t => t.eval y) p.quadratic =
      (∑ j, sum (fun t => t.partial m j) p.quadratic * (x j - y j)) +
        p.remainder m x y := by
    rw [← sum_sub]
    calc
      sum (fun t => t.eval x - t.eval y) p.quadratic =
          sum (fun t => (∑ j, t.partial m j * (x j - y j)) + t.remainder m x y)
            p.quadratic := sum_congr _ _ _ (fun t _ => t.difference m x y)
      _ = _ := by rw [sum_add, sum_finset]; simp_rw [sum_mul]; rfl
  dsimp [Polynomial.eval, Polynomial.partial]
  simp_rw [add_mul, Finset.sum_add_distrib]
  linarith

theorem coordinate_le_norm (x : Fin n → ℝ) (i : Fin n) : |x i| ≤ ‖x‖ := by
  have h := (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mp (le_refl ‖x‖) i
  simpa only [Real.norm_eq_abs] using h

theorem QuadraticTerm.remainder_le (t : QuadraticTerm n) (m x y : Fin n → ℝ)
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hx : ∀ i, |x i - m i| ≤ ρ) (hy : ∀ i, |y i - m i| ≤ ρ) :
    |t.remainder m x y| ≤ (t.curvature : ℝ) * ρ * ‖x-y‖ := by
  have hdx : |x t.left - y t.left| ≤ ‖x-y‖ := coordinate_le_norm (x-y) t.left
  have hdy : |x t.right - y t.right| ≤ ‖x-y‖ := coordinate_le_norm (x-y) t.right
  have ha : |(x t.left-m t.left)*(x t.right-y t.right)| ≤ ρ*‖x-y‖ := by
    rw [abs_mul]
    exact mul_le_mul (hx t.left) hdy (abs_nonneg _) hρ
  have hb : |(y t.right-m t.right)*(x t.left-y t.left)| ≤ ρ*‖x-y‖ := by
    rw [abs_mul]
    exact mul_le_mul (hy t.right) hdx (abs_nonneg _) hρ
  have hab := (abs_add_le
    ((x t.left-m t.left)*(x t.right-y t.right))
    ((y t.right-m t.right)*(x t.left-y t.left))).trans (add_le_add ha hb)
  have hc := mul_le_mul_of_nonneg_left hab (abs_nonneg (t.coefficient : ℝ))
  calc
    |t.remainder m x y| = |(t.coefficient : ℝ)| *
        |(x t.left-m t.left)*(x t.right-y t.right) +
          (y t.right-m t.right)*(x t.left-y t.left)| := by
      rw [QuadraticTerm.remainder, abs_mul]
    _ ≤ |(t.coefficient : ℝ)| * (ρ * ‖x-y‖ + ρ * ‖x-y‖) := hc
    _ = _ := by
      simp only [QuadraticTerm.curvature, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_abs]
      ring

theorem Polynomial.curvature_nonneg (p : Polynomial n) : 0 ≤ (p.curvature : ℝ) := by
  rw [Polynomial.curvature, cast_sum]
  apply sum_nonneg
  intro t ht
  simp only [QuadraticTerm.curvature, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_abs]
  positivity

theorem Polynomial.remainder_le (p : Polynomial n) (m x y : Fin n → ℝ)
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hx : ∀ i, |x i - m i| ≤ ρ) (hy : ∀ i, |y i - m i| ≤ ρ) :
    |p.remainder m x y| ≤ (p.curvature : ℝ) * ρ * ‖x-y‖ := by
  have h := abs_sum_le (fun t => t.remainder m x y)
    (fun t => (t.curvature : ℝ) * ρ * ‖x-y‖) p.quadratic
    (fun t _ => t.remainder_le m x y ρ hρ hx hy)
  simpa only [Polynomial.remainder, Polynomial.curvature, cast_sum, sum_mul] using h

noncomputable def evaluate (P : Fin n → Polynomial n) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (P i).eval x
noncomputable def jacobian (P : Fin n → Polynomial n) (m : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (P i).partial m j
noncomputable def remainder (P : Fin n → Polynomial n) (m x y : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (P i).remainder m x y

theorem evaluate_difference (P : Fin n → Polynomial n) (m x y : Fin n → ℝ) :
    evaluate P x - evaluate P y = jacobian P m *ᵥ (x-y) + remainder P m x y := by
  funext i
  exact (P i).difference m x y

theorem abs_mulVec_le (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) :
    |(A *ᵥ x) i| ≤ (∑ j, |A i j|) * ‖x‖ := by
  calc
    |(A *ᵥ x) i| ≤ ∑ j, |A i j * x j| := by
      simpa only [Matrix.mulVec, dotProduct] using
        (Finset.abs_sum_le_sum_abs (fun j : Fin n => A i j * x j) Finset.univ)
    _ ≤ ∑ j, |A i j| * ‖x‖ := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (coordinate_le_norm x j) (abs_nonneg _)
    _ = _ := by rw [Finset.sum_mul]

theorem abs_mulVec_remainder_le (P : Fin n → Polynomial n)
    (Y : Matrix (Fin n) (Fin n) ℝ) (m x y : Fin n → ℝ)
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hx : ∀ j, |x j-m j| ≤ ρ) (hy : ∀ j, |y j-m j| ≤ ρ) (i : Fin n) :
    |(Y *ᵥ remainder P m x y) i| ≤
      (∑ j, |Y i j| * ((P j).curvature : ℝ)) * ρ * ‖x-y‖ := by
  calc
    |(Y *ᵥ remainder P m x y) i| ≤
        ∑ j, |Y i j * (P j).remainder m x y| := by
      simpa only [Matrix.mulVec, dotProduct, remainder] using
        (Finset.abs_sum_le_sum_abs
          (fun j : Fin n => Y i j * (P j).remainder m x y) Finset.univ)
    _ ≤ ∑ j, |Y i j| * (((P j).curvature : ℝ) * ρ * ‖x-y‖) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((P j).remainder_le m x y ρ hρ hx hy) (abs_nonneg _)
    _ = _ := by simp_rw [← mul_assoc]; rw [Finset.sum_mul, Finset.sum_mul]

noncomputable def newtonMap (P : Fin n → Polynomial n) (Y : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ := x - Y *ᵥ evaluate P x

theorem newton_difference (P : Fin n → Polynomial n)
    (Y : Matrix (Fin n) (Fin n) ℝ) (m x y : Fin n → ℝ) :
    newtonMap P Y x - newtonMap P Y y =
      (1-Y*jacobian P m) *ᵥ (x-y) - Y *ᵥ remainder P m x y := by
  have h := evaluate_difference P m x y
  calc
    newtonMap P Y x - newtonMap P Y y =
        (x-y) - Y *ᵥ (evaluate P x-evaluate P y) := by
      rw [Matrix.mulVec_sub]
      dsimp [newtonMap]
      abel
    _ = (x-y) - Y *ᵥ (jacobian P m *ᵥ (x-y) + remainder P m x y) := by rw [h]
    _ = _ := by
      rw [Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec]
      abel

theorem newton_coordinate_lipschitz (P : Fin n → Polynomial n)
    (Y : Matrix (Fin n) (Fin n) ℝ) (m x y : Fin n → ℝ)
    (ρ q : ℝ) (hρ : 0 ≤ ρ)
    (hx : ∀ j, |x j-m j| ≤ ρ) (hy : ∀ j, |y j-m j| ≤ ρ)
    (hrow : ∀ i, (∑ j, |(1-Y*jacobian P m) i j|) +
      ρ * (∑ j, |Y i j| * ((P j).curvature : ℝ)) ≤ q) (i : Fin n) :
    |newtonMap P Y x i - newtonMap P Y y i| ≤ q * ‖x-y‖ := by
  have hd := congrFun (newton_difference P Y m x y) i
  have ha := abs_mulVec_le (1-Y*jacobian P m) (x-y) i
  have hb := abs_mulVec_remainder_le P Y m x y ρ hρ hx hy i
  have he := mul_le_mul_of_nonneg_right (hrow i) (norm_nonneg (x-y))
  change |(newtonMap P Y x-newtonMap P Y y) i| ≤ _
  rw [hd]
  have ht : |((1-Y*jacobian P m) *ᵥ (x-y)) i - (Y *ᵥ remainder P m x y) i| ≤
      |((1-Y*jacobian P m) *ᵥ (x-y)) i| + |(Y *ᵥ remainder P m x y) i| := by
    simpa using abs_sub_le (((1-Y*jacobian P m) *ᵥ (x-y)) i) 0
      ((Y *ᵥ remainder P m x y) i)
  exact ht.trans ((add_le_add ha hb).trans (by nlinarith [he]))

end DiskCovering.N20.Root.Quadratic
