module

public import DiskCovering.Exact.Interval.IntervalHorner
public import DiskCovering.Exact.Root.PolynomialListCertificate
public import Mathlib.Tactic

@[expose] public section

/-! A finite integer certificate for polynomial positivity on a rational
interval.  The polynomial is expressed in the two nonnegative coordinates
`slope*x-left` and `right-slope*x`.  The complete coefficient identity is
checked; positivity is then a theorem for every real point of the interval.

No sign is inferred from samples or from a rounded numerical polynomial. -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DiskCovering.N12.Root.PositivePolynomial

open Exact.Interval.IntervalHorner

def powers (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => Exact.Root.PolynomialListCertificate.mul p (powers p n)

def homogeneous : List ℤ → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | a :: cs, u, v => (a : ℝ)*v^cs.length + u*homogeneous cs u v

def homogeneousCoeffs (u v : List ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: cs => Exact.Root.PolynomialListCertificate.add (Exact.Root.PolynomialListCertificate.scale a (powers v cs.length))
      (Exact.Root.PolynomialListCertificate.mul u (homogeneousCoeffs u v cs))

theorem eval_add (p q : List ℤ) (x : ℝ) :
    eval (Exact.Root.PolynomialListCertificate.add p q) x = eval p x + eval q x := by
  induction p generalizing q with
  | nil => simp [Exact.Root.PolynomialListCertificate.add, eval]
  | cons a p ih =>
      cases q with
      | nil => simp [Exact.Root.PolynomialListCertificate.add, eval]
      | cons b q =>
          simp only [Exact.Root.PolynomialListCertificate.add, eval, Int.cast_add, ih]
          ring

theorem eval_scale (a : ℤ) (p : List ℤ) (x : ℝ) :
    eval (Exact.Root.PolynomialListCertificate.scale a p) x = (a : ℝ)*eval p x := by
  induction p with
  | nil => simp [Exact.Root.PolynomialListCertificate.scale, eval]
  | cons b p ih =>
      simp only [Exact.Root.PolynomialListCertificate.scale, eval, Int.cast_mul, ih]
      ring

theorem eval_mul (p q : List ℤ) (x : ℝ) :
    eval (Exact.Root.PolynomialListCertificate.mul p q) x = eval p x * eval q x := by
  induction p with
  | nil => simp [Exact.Root.PolynomialListCertificate.mul, eval]
  | cons a p ih =>
      simp only [Exact.Root.PolynomialListCertificate.mul, eval_add, eval_scale, eval, Int.cast_zero,
        zero_add, ih]
      ring

theorem eval_powers (p : List ℤ) (n : ℕ) (x : ℝ) :
    eval (powers p n) x = eval p x ^ n := by
  induction n with
  | zero => simp [powers, eval]
  | succ n ih => simp only [powers, eval_mul, ih, pow_succ]; ring

theorem eval_homogeneousCoeffs (u v cs : List ℤ) (x : ℝ) :
    eval (homogeneousCoeffs u v cs) x = homogeneous cs (eval u x) (eval v x) := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
      simp only [homogeneousCoeffs, eval_add, eval_scale, eval_mul,
        eval_powers, ih, homogeneous]

theorem eval_append_zeros (cs : List ℤ) (n : ℕ) (x : ℝ) :
    eval (cs ++ List.replicate n 0) x = eval cs x := by
  induction cs with
  | nil =>
      simp only [List.nil_append, eval]
      induction n with
      | zero => rfl
      | succ n ih =>
          simp only [List.replicate_succ, eval, Int.cast_zero, ih, mul_zero, add_zero]
  | cons a cs ih => simp only [List.cons_append, eval, ih]

theorem coeffEq_eval {p q : List ℤ} (h : Exact.Root.PolynomialListCertificate.coeffEq p q = true) (x : ℝ) :
    eval p x = eval q x := by
  have he : p ++ List.replicate q.length 0 = q ++ List.replicate p.length 0 :=
    Bool.of_decide_true h
  have hv := congrArg (fun cs => eval cs x) he
  simpa only [eval_append_zeros] using hv

theorem homogeneous_nonneg {cs : List ℤ}
    (hc : ∀ a ∈ cs, 0 ≤ a) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ homogeneous cs u v := by
  induction cs with
  | nil => simp [homogeneous]
  | cons a cs ih =>
      have ha : (0 : ℝ) ≤ a := by exact_mod_cast hc a (by simp)
      have ht := ih (fun b hb => hc b (by simp [hb]))
      exact add_nonneg (mul_nonneg ha (pow_nonneg hv _)) (mul_nonneg hu ht)

theorem homogeneous_pos {cs : List ℤ} (hne : cs ≠ [])
    (hc : ∀ a ∈ cs, 0 < a) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u + v) :
    0 < homogeneous cs u v := by
  induction cs with
  | nil => exact (hne rfl).elim
  | cons a cs ih =>
      have ha : (0 : ℝ) < a := by exact_mod_cast hc a (by simp)
      have hcs : ∀ b ∈ cs, 0 < b := fun b hb => hc b (by simp [hb])
      have htail : 0 ≤ homogeneous cs u v :=
        homogeneous_nonneg (fun b hb => (hcs b hb).le) hu hv
      by_cases hvp : 0 < v
      · exact add_pos_of_pos_of_nonneg (mul_pos ha (pow_pos hvp _))
          (mul_nonneg hu htail)
      · have hvz : v = 0 := le_antisymm (le_of_not_gt hvp) hv
        have hup : 0 < u := by linarith
        cases cs with
        | nil => simpa [homogeneous] using ha
        | cons b cs =>
            have ht : 0 < homogeneous (b :: cs) u v :=
              ih (by simp) hcs
            exact add_pos_of_nonneg_of_pos
              (mul_nonneg ha.le (pow_nonneg hv _)) (mul_pos hup ht)

structure Certificate where
  slope : ℤ
  left : ℤ
  right : ℤ
  multiplier : ℤ
  coefficients : List ℤ
  deriving Repr, DecidableEq

def check (target : List ℤ) (c : Certificate) : Bool :=
  decide (0 < c.slope ∧ c.left < c.right ∧ 0 < c.multiplier ∧
      c.coefficients ≠ [] ∧ ∀ a ∈ c.coefficients, 0 < a) &&
  Exact.Root.PolynomialListCertificate.coeffEq
    (homogeneousCoeffs [-c.left, c.slope] [c.right, -c.slope] c.coefficients)
    (Exact.Root.PolynomialListCertificate.scale c.multiplier target)

theorem check_sound (target : List ℤ) (c : Certificate)
    (h : check target c = true) {x : ℝ}
    (hx : (c.left : ℝ) ≤ (c.slope : ℝ)*x ∧
      (c.slope : ℝ)*x ≤ (c.right : ℝ)) : 0 < eval target x := by
  have hc : (0 < c.slope ∧ c.left < c.right ∧ 0 < c.multiplier ∧
      c.coefficients ≠ [] ∧ ∀ a ∈ c.coefficients, 0 < a) ∧
      Exact.Root.PolynomialListCertificate.coeffEq
        (homogeneousCoeffs [-c.left, c.slope] [c.right, -c.slope] c.coefficients)
        (Exact.Root.PolynomialListCertificate.scale c.multiplier target) = true := by
    simpa only [check, Bool.and_eq_true, decide_eq_true_eq] using h
  have hwidth : (c.left : ℝ) < c.right := by exact_mod_cast hc.1.2.1
  have hmul : (0 : ℝ) < c.multiplier := by exact_mod_cast hc.1.2.2.1
  have hp := homogeneous_pos hc.1.2.2.2.1 hc.1.2.2.2.2
    (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
    (by linarith : 0 < ((c.slope : ℝ)*x-c.left) + (c.right-(c.slope : ℝ)*x))
  have he := coeffEq_eval hc.2 x
  rw [eval_homogeneousCoeffs, eval_scale] at he
  have hu : eval [-c.left, c.slope] x = (c.slope : ℝ)*x-c.left := by
    simp only [eval, Int.cast_neg, mul_zero, add_zero]
    ring
  have hv : eval [c.right, -c.slope] x = (c.right : ℝ)-(c.slope : ℝ)*x := by
    simp only [eval, Int.cast_neg, mul_zero, add_zero]
    ring
  rw [hu, hv] at he
  rw [he] at hp
  exact (mul_pos_iff_of_pos_left hmul).mp hp

end DiskCovering.N12.Root.PositivePolynomial
