module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace DiskCovering.Exact.Interval.IntervalHorner

/-- Integer coefficients in ascending order. -/
def eval : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: cs, x => (a : ℝ) + x * eval cs x

def weighted : List ℤ → ℕ → List ℤ
  | [], _ => []
  | a :: cs, k => (k : ℤ) * a :: weighted cs (k + 1)

def derivativeCoeffs : List ℤ → List ℤ
  | [] => []
  | _ :: cs => weighted cs 1

theorem weighted_succ (cs : List ℤ) (k : ℕ) (x : ℝ) :
    eval (weighted cs (k + 1)) x = eval (weighted cs k) x + eval cs x := by
  induction cs generalizing k with
  | nil => simp [weighted, eval]
  | cons a cs ih =>
    simp only [weighted, eval]
    rw [ih (k + 1)]
    push_cast
    ring

theorem derivative_cons_eval (cs : List ℤ) (x : ℝ) :
    eval (weighted cs 1) x = eval cs x + x * eval (derivativeCoeffs cs) x := by
  cases cs with
  | nil => simp [weighted, eval, derivativeCoeffs]
  | cons a cs =>
    simp only [weighted, eval, derivativeCoeffs]
    rw [weighted_succ cs 1 x]
    push_cast
    ring

theorem continuous_eval (cs : List ℤ) : Continuous (eval cs) := by
  induction cs with
  | nil => exact continuous_const
  | cons a cs ih => exact continuous_const.add (continuous_id.mul ih)

theorem hasDerivAt_eval (cs : List ℤ) (x : ℝ) :
    HasDerivAt (eval cs) (eval (derivativeCoeffs cs) x) x := by
  induction cs with
  | nil => simpa [eval, derivativeCoeffs] using hasDerivAt_const x (0 : ℝ)
  | cons a cs ih =>
    have h := (hasDerivAt_const x (a : ℝ)).add ((hasDerivAt_id x).mul ih)
    simp only [zero_add, one_mul, id_eq] at h
    rw [← derivative_cons_eval cs x] at h
    exact h

structure Bounds where
  lower : ℤ
  upper : ℤ
  deriving DecidableEq, Repr

/-- Four-corner inequalities check an outward-rounded fixed-denominator step. -/
def Step (D L U a : ℤ) (b t : Bounds) : Prop :=
  b.lower ≤ b.upper ∧
  (b.lower - a * D) * D ≤ L * t.lower ∧
  (b.lower - a * D) * D ≤ L * t.upper ∧
  (b.lower - a * D) * D ≤ U * t.lower ∧
  (b.lower - a * D) * D ≤ U * t.upper ∧
  L * t.lower ≤ (b.upper - a * D) * D ∧
  L * t.upper ≤ (b.upper - a * D) * D ∧
  U * t.lower ≤ (b.upper - a * D) * D ∧
  U * t.upper ≤ (b.upper - a * D) * D

instance (D L U a : ℤ) (b t : Bounds) : Decidable (Step D L U a b t) := by
  unfold Step
  infer_instance

def check (D L U : ℤ) : List ℤ → Bounds → List Bounds → Bool
  | [], b, [] => decide (b.lower = 0 ∧ b.upper = 0)
  | a :: cs, b, t :: rest => decide (Step D L U a b t) && check D L U cs t rest
  | _, _, _ => false

theorem rectangle_lower {a b c d x y k : ℝ}
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (h : k ≤ a*c ∧ k ≤ a*d ∧ k ≤ b*c ∧ k ≤ b*d) : k ≤ x*y := by
  by_cases hx0 : 0 ≤ x
  · have hcy := mul_le_mul_of_nonneg_left hy.1 hx0
    by_cases hc0 : 0 ≤ c
    · exact h.1.trans ((mul_le_mul_of_nonneg_right hx.1 hc0).trans hcy)
    · exact h.2.2.1.trans ((mul_le_mul_of_nonpos_right hx.2 (le_of_not_ge hc0)).trans hcy)
  · have hdy := mul_le_mul_of_nonpos_left hy.2 (le_of_not_ge hx0)
    by_cases hd0 : 0 ≤ d
    · exact h.2.1.trans ((mul_le_mul_of_nonneg_right hx.1 hd0).trans hdy)
    · exact h.2.2.2.trans ((mul_le_mul_of_nonpos_right hx.2 (le_of_not_ge hd0)).trans hdy)

theorem rectangle_upper {a b c d x y k : ℝ}
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (h : a*c ≤ k ∧ a*d ≤ k ∧ b*c ≤ k ∧ b*d ≤ k) : x*y ≤ k := by
  by_cases hx0 : 0 ≤ x
  · have hyd := mul_le_mul_of_nonneg_left hy.2 hx0
    by_cases hd0 : 0 ≤ d
    · exact hyd.trans ((mul_le_mul_of_nonneg_right hx.2 hd0).trans h.2.2.2)
    · exact hyd.trans ((mul_le_mul_of_nonpos_right hx.1 (le_of_not_ge hd0)).trans h.2.1)
  · have hyc := mul_le_mul_of_nonpos_left hy.1 (le_of_not_ge hx0)
    by_cases hc0 : 0 ≤ c
    · exact hyc.trans ((mul_le_mul_of_nonneg_right hx.2 hc0).trans h.2.2.1)
    · exact hyc.trans ((mul_le_mul_of_nonpos_right hx.1 (le_of_not_ge hc0)).trans h.1)

theorem step_sound {D L U a : ℤ} {b t : Bounds} {x y : ℝ}
    (hD : 0 < D) (h : Step D L U a b t)
    (hx : (L : ℝ) ≤ (D : ℝ)*x ∧ (D : ℝ)*x ≤ (U : ℝ))
    (hy : (t.lower : ℝ) ≤ (D : ℝ)*y ∧ (D : ℝ)*y ≤ (t.upper : ℝ)) :
    (b.lower : ℝ) ≤ (D : ℝ)*((a : ℝ)+x*y) ∧
      (D : ℝ)*((a : ℝ)+x*y) ≤ (b.upper : ℝ) := by
  obtain ⟨_, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hlo : ((b.lower : ℝ) - (a : ℝ)*D)*D ≤ ((D : ℝ)*x)*((D : ℝ)*y) :=
    rectangle_lower hx hy ⟨by exact_mod_cast h1, by exact_mod_cast h2,
      by exact_mod_cast h3, by exact_mod_cast h4⟩
  have hhi : ((D : ℝ)*x)*((D : ℝ)*y) ≤ ((b.upper : ℝ) - (a : ℝ)*D)*D :=
    rectangle_upper hx hy ⟨by exact_mod_cast h5, by exact_mod_cast h6,
      by exact_mod_cast h7, by exact_mod_cast h8⟩
  constructor
  · apply (mul_le_mul_iff_right₀ hD').mp
    nlinarith only [hlo]
  · apply (mul_le_mul_iff_right₀ hD').mp
    nlinarith only [hhi]

/-- Every emitted integer step is checked in the kernel; no arithmetic oracle. -/
theorem check_sound {D L U : ℤ} (hD : 0 < D)
    (cs : List ℤ) (b : Bounds) (rest : List Bounds)
    (h : check D L U cs b rest = true) {x : ℝ}
    (hx : (L : ℝ) ≤ (D : ℝ)*x ∧ (D : ℝ)*x ≤ (U : ℝ)) :
    (b.lower : ℝ) ≤ (D : ℝ)*eval cs x ∧ (D : ℝ)*eval cs x ≤ (b.upper : ℝ) := by
  induction cs generalizing b rest with
  | nil =>
    cases rest with
    | nil =>
      have hb : b.lower = 0 ∧ b.upper = 0 := by simpa [check] using h
      simp [eval, hb.1, hb.2]
    | cons t rest => simp [check] at h
  | cons a cs ih =>
    cases rest with
    | nil => simp [check] at h
    | cons t rest =>
      have hc : Step D L U a b t ∧ check D L U cs t rest = true := by
        simpa only [check, Bool.and_eq_true, decide_eq_true_eq] using h
      exact step_sound hD hc.1 hx (ih t rest hc.2)

end DiskCovering.Exact.Interval.IntervalHorner
