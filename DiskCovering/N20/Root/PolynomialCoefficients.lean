module

public import DiskCovering.N20.Root.Quadratic

@[expose] public section

/-! Coefficient comparison for the sparse quadratic input language. The
comparison uses only keys appearing in one of the two rows. -/
namespace DiskCovering.N20.Root.Quadratic

open scoped BigOperators

def Polynomial.add {n : ℕ} (p q : Polynomial n) : Polynomial n :=
  ⟨p.constant + q.constant, p.linear ++ q.linear, p.quadratic ++ q.quadratic⟩

def Polynomial.scale {n : ℕ} (c : ℚ) (p : Polynomial n) : Polynomial n :=
  ⟨c * p.constant, p.linear.map (fun t => { t with coefficient := c * t.coefficient }),
    p.quadratic.map (fun t => { t with coefficient := c * t.coefficient })⟩

theorem sum_append {α : Type*} (f : α → ℝ) (a b : List α) :
    sum f (a ++ b) = sum f a + sum f b := by
  induction a with
  | nil => simp [sum]
  | cons t a ih => simp [sum, ih, add_assoc]

theorem sum_map {α β : Type*} (f : α → β) (g : β → ℝ) (a : List α) :
    sum g (a.map f) = sum (fun x => g (f x)) a := by
  induction a with
  | nil => rfl
  | cons t a ih => simp [sum, ih]

theorem Polynomial.eval_add {n : ℕ} (p q : Polynomial n) (x : Fin n → ℝ) :
    (p.add q).eval x = p.eval x + q.eval x := by
  simp only [Polynomial.add, Polynomial.eval, Rat.cast_add, sum_append]
  ring

theorem Polynomial.eval_scale {n : ℕ} (c : ℚ) (p : Polynomial n) (x : Fin n → ℝ) :
    (p.scale c).eval x = (c : ℝ) * p.eval x := by
  simp only [Polynomial.scale, Polynomial.eval, Rat.cast_mul, sum_map, LinearTerm.eval,
    QuadraticTerm.eval, mul_assoc]
  rw [show sum (fun t : LinearTerm n => (c : ℝ) * ((t.coefficient : ℝ) * x t.index))
      p.linear = (c : ℝ) * sum (fun t => (t.coefficient : ℝ) * x t.index) p.linear by
        simpa only [mul_comm (c : ℝ)] using
          sum_mul (fun t : LinearTerm n => (t.coefficient : ℝ) * x t.index) p.linear (c : ℝ)]
  rw [show sum (fun t : QuadraticTerm n =>
      (c : ℝ) * ((t.coefficient : ℝ) * (x t.left * x t.right))) p.quadratic =
        (c : ℝ) * sum (fun t => (t.coefficient : ℝ) * (x t.left * x t.right)) p.quadratic by
        simpa only [mul_comm (c : ℝ)] using
          sum_mul (fun t : QuadraticTerm n => (t.coefficient : ℝ) * (x t.left * x t.right))
            p.quadratic (c : ℝ)]
  ring

def keyedCoefficient {α κ : Type*} [DecidableEq κ] (key : α → κ) (coeff : α → ℚ)
    (xs : List α) (k : κ) : ℚ :=
  sum (fun x => if key x = k then coeff x else 0) xs

private theorem eval_keyed {α κ : Type*} [DecidableEq κ]
    (key : α → κ) (coeff : α → ℚ) (value : κ → ℝ) (xs : List α) (keys : Finset κ)
    (covered : ∀ x ∈ xs, key x ∈ keys) :
    sum (fun x => (coeff x : ℝ) * value (key x)) xs =
      ∑ k ∈ keys, (keyedCoefficient key coeff xs k : ℝ) * value k := by
  induction xs with
  | nil => simp [sum, keyedCoefficient]
  | cons x xs ih =>
    have hx := covered x List.mem_cons_self
    have hxs := ih (fun y hy => covered y (List.mem_cons_of_mem _ hy))
    simp only [sum, keyedCoefficient, Rat.cast_add, add_mul, Finset.sum_add_distrib]
    rw [show (∑ k ∈ keys, (↑(if key x = k then coeff x else 0) : ℝ) * value k) =
      (coeff x : ℝ) * value (key x) by
      rw [Finset.sum_eq_single_of_mem (key x) hx]
      · simp
      · intro k hk hne
        simp [Ne.symm hne]]
    rw [hxs]
    rfl

def checkTerms {α κ : Type*} [DecidableEq κ] (key : α → κ) (coeff : α → ℚ)
    (xs ys : List α) : Bool :=
  ((xs ++ ys).map key).all (fun k => keyedCoefficient key coeff xs k ==
    keyedCoefficient key coeff ys k)

private theorem checkTerms_sound {α κ : Type*} [DecidableEq κ]
    (key : α → κ) (coeff : α → ℚ) (xs ys : List α) (value : κ → ℝ)
    (h : checkTerms key coeff xs ys = true) :
    sum (fun x => (coeff x : ℝ) * value (key x)) xs =
      sum (fun y => (coeff y : ℝ) * value (key y)) ys := by
  let keys := ((xs ++ ys).map key).toFinset
  have left : ∀ x ∈ xs, key x ∈ keys := fun x hx => List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨x, List.mem_append_left _ hx, rfl⟩)
  have right : ∀ y ∈ ys, key y ∈ keys := fun y hy => List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨y, List.mem_append_right _ hy, rfl⟩)
  rw [eval_keyed key coeff value xs keys left, eval_keyed key coeff value ys keys right]
  apply Finset.sum_congr rfl
  intro k hk
  have equal := List.all_eq_true.mp h k (List.mem_toFinset.mp hk)
  rw [beq_iff_eq.mp equal]

def Polynomial.checkCoefficients {n : ℕ} (p q : Polynomial n) : Bool :=
  (p.constant == q.constant) &&
    checkTerms LinearTerm.index LinearTerm.coefficient p.linear q.linear &&
    checkTerms (fun t => (min t.left t.right, max t.left t.right))
      QuadraticTerm.coefficient p.quadratic q.quadratic

theorem Polynomial.eval_eq_of_checked {n : ℕ} (p q : Polynomial n) (x : Fin n → ℝ)
    (checked : p.checkCoefficients q = true) : p.eval x = q.eval x := by
  simp only [Polynomial.checkCoefficients, Bool.and_eq_true, beq_iff_eq] at checked
  rcases checked with ⟨⟨hc, hl⟩, hq⟩
  have eqQuadratic (t : QuadraticTerm n) :
      t.eval x = (t.coefficient : ℝ) * (x (min t.left t.right) * x (max t.left t.right)) := by
    rcases le_total t.left t.right with h | h
    · simp only [QuadraticTerm.eval, min_eq_left h, max_eq_right h, mul_assoc]
    · simp only [QuadraticTerm.eval, min_eq_right h, max_eq_left h, mul_assoc]
      rw [mul_comm (x t.left)]
  simp only [Polynomial.eval, hc, LinearTerm.eval]
  rw [checkTerms_sound LinearTerm.index LinearTerm.coefficient _ _ x hl]
  simp_rw [eqQuadratic]
  rw [checkTerms_sound (fun t : QuadraticTerm n => (min t.left t.right, max t.left t.right))
    QuadraticTerm.coefficient _ _ (fun k => x k.1 * x k.2) hq]

end DiskCovering.N20.Root.Quadratic
