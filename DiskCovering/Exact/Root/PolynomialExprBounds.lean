module

public import DiskCovering.Exact.Root.PolynomialExpr

@[expose] public section

/-! Algebraic, derivative-free Taylor bounds for rational expressions.
All majorants are rational expressions computed from the original syntax.
No differentiability claim, interval zero test, or external derivative is
used to turn approximate data into a root. -/

namespace DiskCovering.Exact.Root.PolynomialExpr.Expr
open scoped BigOperators

variable {n : ℕ}

def bound : Expr n → ℚ
  | .const q => |q|
  | .var _ => 4
  | .add p q => bound p + bound q
  | .neg p => bound p
  | .mul p q => bound p * bound q

def slope : Expr n → ℚ
  | .const _ => 0
  | .var _ => 1
  | .add p q => slope p + slope q
  | .neg p => slope p
  | .mul p q => bound p * slope q + bound q * slope p

def curve : Expr n → ℚ
  | .const _ => 0
  | .var _ => 0
  | .add p q => curve p + curve q
  | .neg p => curve p
  | .mul p q => bound p * curve q + bound q * curve p + 2 * slope p * slope q

theorem bounds_nonneg (p : Expr n) :
    0 ≤ bound p ∧ 0 ≤ slope p ∧ 0 ≤ curve p := by
  induction p with
  | const q => simp [bound, slope, curve, abs_nonneg]
  | var i => norm_num [bound, slope, curve]
  | add p q hp hq =>
      exact ⟨add_nonneg hp.1 hq.1, add_nonneg hp.2.1 hq.2.1,
        add_nonneg hp.2.2 hq.2.2⟩
  | neg p hp => exact hp
  | mul p q hp hq =>
      dsimp [bound, slope, curve]
      exact ⟨mul_nonneg hp.1 hq.1,
        add_nonneg (mul_nonneg hp.1 hq.2.1) (mul_nonneg hq.1 hp.2.1),
        add_nonneg (add_nonneg (mul_nonneg hp.1 hq.2.2)
          (mul_nonneg hq.1 hp.2.2))
          (mul_nonneg (mul_nonneg (by norm_num) hp.2.1) hq.2.1)⟩

theorem bound_nonneg (p : Expr n) : (0 : ℝ) ≤ (bound p : ℝ) := by
  exact_mod_cast (bounds_nonneg p).1

theorem slope_nonneg (p : Expr n) : (0 : ℝ) ≤ (slope p : ℝ) := by
  exact_mod_cast (bounds_nonneg p).2.1

theorem curve_nonneg (p : Expr n) : (0 : ℝ) ≤ (curve p : ℝ) := by
  exact_mod_cast (bounds_nonneg p).2.2

theorem abs_coordinate_le_norm (x : Fin n → ℝ) (i : Fin n) :
    |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i

theorem eval_bound (p : Expr n) (x : Fin n → ℝ)
    (hx : ∀ i, |x i| ≤ 4) : |eval p x| ≤ (bound p : ℝ) := by
  induction p with
  | const q => simp [eval, bound]
  | var i => simpa [eval, bound] using hx i
  | add p q hp hq =>
      simpa only [eval, bound, Rat.cast_add] using (abs_add_le _ _).trans (add_le_add hp hq)
  | neg p hp => simpa [eval, bound] using hp
  | mul p q hp hq =>
      simpa only [eval, bound, Rat.cast_mul, abs_mul] using
        mul_le_mul hp hq (abs_nonneg _) (bound_nonneg p)

theorem product_difference (u v x y : ℝ) :
    |u * v - x * y| ≤ |u| * |v - y| + |y| * |u - x| := by
  calc
    _ = |u * (v - y) + y * (u - x)| := by congr 1; ring
    _ ≤ |u * (v - y)| + |y * (u - x)| := abs_add_le _ _
    _ = _ := by rw [abs_mul, abs_mul]

theorem eval_lipschitz (p : Expr n) (x y : Fin n → ℝ)
    (hx : ∀ i, |x i| ≤ 4) (hy : ∀ i, |y i| ≤ 4) :
    |eval p x - eval p y| ≤ (slope p : ℝ) * ‖x - y‖ := by
  induction p with
  | const q => simp [eval, slope]
  | var i =>
      simpa [eval, slope, Pi.sub_apply] using abs_coordinate_le_norm (x - y) i
  | add p q hp hq =>
      have he : eval (.add p q) x - eval (.add p q) y =
          (eval p x - eval p y) + (eval q x - eval q y) := by simp [eval]; ring
      rw [he]
      calc
        _ ≤ |eval p x - eval p y| + |eval q x - eval q y| := abs_add_le _ _
        _ ≤ (slope p : ℝ) * ‖x - y‖ + (slope q : ℝ) * ‖x - y‖ := add_le_add hp hq
        _ = _ := by simp only [slope, Rat.cast_add]; ring
  | neg p hp => simpa only [eval, slope, neg_sub_neg, abs_sub_comm] using hp
  | mul p q hp hq =>
      change |eval p x * eval q x - eval p y * eval q y| ≤ _
      calc
        _ ≤ |eval p x| * |eval q x - eval q y| +
            |eval q y| * |eval p x - eval p y| := product_difference _ _ _ _
        _ ≤ (bound p : ℝ) * ((slope q : ℝ) * ‖x - y‖) +
            (bound q : ℝ) * ((slope p : ℝ) * ‖x - y‖) :=
          add_le_add (mul_le_mul (eval_bound p x hx) hq (abs_nonneg _) (bound_nonneg p))
            (mul_le_mul (eval_bound q y hy) hp (abs_nonneg _) (bound_nonneg q))
        _ = _ := by simp only [slope, Rat.cast_add, Rat.cast_mul]; ring

variable {R : Type*} [Field R]

def linear : Expr n → (Fin n → R) → (Fin n → R) → R
  | .const _, _, _ => 0
  | .var i, _, h => h i
  | .add p q, c, h => linear p c h + linear q c h
  | .neg p, c, h => -linear p c h
  | .mul p q, c, h => eval p c * linear q c h + eval q c * linear p c h

theorem linear_eq_sum (p : Expr n) (c h : Fin n → R) :
    linear p c h = ∑ j, eval (partialDerivative j p) c * h j := by
  induction p with
  | const q => simp [linear, partialDerivative, eval]
  | var i =>
      have he : ∀ j, eval (partialDerivative j (.var i)) c * h j =
          if j = i then h i else 0 := by
        intro j
        by_cases hji : j = i
        · subst j
          simp [partialDerivative, eval]
        · simp [partialDerivative, Ne.symm hji, hji, eval]
      simp_rw [he]
      simp [linear]
  | add p q hp hq =>
      simp only [linear, partialDerivative, eval, hp, hq, add_mul, Finset.sum_add_distrib]
  | neg p hp => simp [linear, partialDerivative, eval, hp, Finset.sum_neg_distrib]
  | mul p q hp hq =>
      simp only [linear, partialDerivative, eval, hp, hq, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum]
      rw [add_comm]
      congr 1
      · apply Finset.sum_congr rfl; intro i _; ring
      · apply Finset.sum_congr rfl; intro i _; ring

noncomputable def increment (p : Expr n) (c h : Fin n → ℝ) : ℝ := eval p (c + h) - eval p c
noncomputable def remainder (p : Expr n) (c h : Fin n → ℝ) : ℝ := increment p c h - linear p c h

theorem expansion (p : Expr n) (c h : Fin n → ℝ) :
    eval p (c + h) = eval p c +
      (∑ j, eval (partialDerivative j p) c * h j) + remainder p c h := by
  rw [← linear_eq_sum]
  simp only [remainder, increment]
  ring

theorem shifted_bound (c h : Fin n → ℝ) {ρ : ℝ}
    (hc : ∀ i, |c i| ≤ 3) (hh : ‖h‖ ≤ ρ) (hρ : ρ ≤ 1) :
    ∀ i, |(c + h) i| ≤ 4 := by
  intro i
  have hi := (abs_coordinate_le_norm h i).trans hh
  have ht := abs_add_le (c i) (h i)
  change |c i + h i| ≤ 4
  linarith [hc i]

theorem increment_bound (p : Expr n) (c h : Fin n → ℝ) {ρ : ℝ}
    (hc : ∀ i, |c i| ≤ 3) (hh : ‖h‖ ≤ ρ) (hρ : ρ ≤ 1) :
    |increment p c h| ≤ (slope p : ℝ) * ρ := by
  have hb := eval_lipschitz p (c + h) c (shifted_bound c h hc hh hρ)
    (fun i => (hc i).trans (by norm_num))
  have he : c + h - c = h := by abel
  rw [he] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left hh (slope_nonneg p))

theorem increment_lipschitz (p : Expr n) (c h k : Fin n → ℝ) {ρ : ℝ}
    (hc : ∀ i, |c i| ≤ 3) (hh : ‖h‖ ≤ ρ) (hk : ‖k‖ ≤ ρ) (hρ : ρ ≤ 1) :
    |increment p c h - increment p c k| ≤ (slope p : ℝ) * ‖h - k‖ := by
  have hb := eval_lipschitz p (c + h) (c + k)
    (shifted_bound c h hc hh hρ) (shifted_bound c k hc hk hρ)
  have he : (c + h) - (c + k) = h - k := by abel
  have hs : increment p c h - increment p c k = eval p (c + h) - eval p (c + k) := by
    simp only [increment]; ring
  simpa only [hs, he] using hb

theorem remainder_add (p q : Expr n) (c h : Fin n → ℝ) :
    remainder (.add p q) c h = remainder p c h + remainder q c h := by
  simp only [remainder, increment, eval, linear]; ring

theorem remainder_neg (p : Expr n) (c h : Fin n → ℝ) :
    remainder (.neg p) c h = -remainder p c h := by
  simp only [remainder, increment, eval, linear]; ring

theorem remainder_mul (p q : Expr n) (c h : Fin n → ℝ) :
    remainder (.mul p q) c h = eval p c * remainder q c h +
      eval q c * remainder p c h + increment p c h * increment q c h := by
  simp only [remainder, increment, eval, linear]; ring

/-- The actual Taylor remainder is Lipschitz with constant `curve * ρ`.
The factor `ρ`, rather than a constant bound, makes the isolation test sharp
even though the recursively computed rational majorants are deliberately loose. -/
theorem remainder_lipschitz (p : Expr n) (c h k : Fin n → ℝ) {ρ : ℝ}
    (hc : ∀ i, |c i| ≤ 3) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hh : ‖h‖ ≤ ρ) (hk : ‖k‖ ≤ ρ) :
    |remainder p c h - remainder p c k| ≤ (curve p : ℝ) * ρ * ‖h - k‖ := by
  induction p with
  | const q => simp [remainder, increment, eval, linear, curve]
  | var i => simp [remainder, increment, eval, linear, curve, Pi.add_apply]
  | add p q hp hq =>
      rw [remainder_add, remainder_add]
      have he : (remainder p c h + remainder q c h) -
          (remainder p c k + remainder q c k) =
          (remainder p c h - remainder p c k) +
          (remainder q c h - remainder q c k) := by ring
      rw [he]
      calc
        _ ≤ |remainder p c h - remainder p c k| +
            |remainder q c h - remainder q c k| := abs_add_le _ _
        _ ≤ (curve p : ℝ) * ρ * ‖h - k‖ + (curve q : ℝ) * ρ * ‖h - k‖ :=
          add_le_add hp hq
        _ = _ := by simp only [curve, Rat.cast_add]; ring
  | neg p hp =>
      simpa only [remainder_neg, curve, neg_sub_neg, abs_sub_comm] using hp
  | mul p q hp hq =>
      have hpc := eval_bound p c (fun i => (hc i).trans (by norm_num))
      have hqc := eval_bound q c (fun i => (hc i).trans (by norm_num))
      have hpd := increment_lipschitz p c h k hc hh hk hρ1
      have hqd := increment_lipschitz q c h k hc hh hk hρ1
      have hph := increment_bound p c h hc hh hρ1
      have hqk := increment_bound q c k hc hk hρ1
      have hprod : |increment p c h * increment q c h -
          increment p c k * increment q c k| ≤
          2 * (slope p : ℝ) * (slope q : ℝ) * ρ * ‖h - k‖ := by
        calc
          _ ≤ |increment p c h| * |increment q c h - increment q c k| +
              |increment q c k| * |increment p c h - increment p c k| :=
            product_difference _ _ _ _
          _ ≤ ((slope p : ℝ) * ρ) * ((slope q : ℝ) * ‖h - k‖) +
              ((slope q : ℝ) * ρ) * ((slope p : ℝ) * ‖h - k‖) :=
            add_le_add (mul_le_mul hph hqd (abs_nonneg _)
              (mul_nonneg (slope_nonneg p) hρ0))
              (mul_le_mul hqk hpd (abs_nonneg _)
              (mul_nonneg (slope_nonneg q) hρ0))
          _ = _ := by ring
      rw [remainder_mul, remainder_mul]
      have he :
          (eval p c * remainder q c h + eval q c * remainder p c h +
            increment p c h * increment q c h) -
          (eval p c * remainder q c k + eval q c * remainder p c k +
            increment p c k * increment q c k) =
          (eval p c * (remainder q c h - remainder q c k) +
            eval q c * (remainder p c h - remainder p c k)) +
          (increment p c h * increment q c h - increment p c k * increment q c k) := by ring
      rw [he]
      calc
        _ ≤ (|eval p c| * |remainder q c h - remainder q c k| +
            |eval q c| * |remainder p c h - remainder p c k|) +
            |increment p c h * increment q c h - increment p c k * increment q c k| := by
          calc
            _ ≤ |eval p c * (remainder q c h - remainder q c k) +
                eval q c * (remainder p c h - remainder p c k)| + _ := abs_add_le _ _
            _ ≤ _ := by gcongr; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ (bound p : ℝ) * ((curve q : ℝ) * ρ * ‖h - k‖) +
            (bound q : ℝ) * ((curve p : ℝ) * ρ * ‖h - k‖) +
            2 * (slope p : ℝ) * (slope q : ℝ) * ρ * ‖h - k‖ :=
          add_le_add (add_le_add
            (mul_le_mul hpc hq (abs_nonneg _) (bound_nonneg p))
            (mul_le_mul hqc hp (abs_nonneg _) (bound_nonneg q))) hprod
        _ = _ := by simp only [curve, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]; ring

end DiskCovering.Exact.Root.PolynomialExpr.Expr
