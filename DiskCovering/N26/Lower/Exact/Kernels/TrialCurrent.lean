module

public import Mathlib.Tactic

@[expose] public section

namespace DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent

open scoped BigOperators

/-- A rational geometric constraint after clearing its common denominator. -/
structure Row (d : ℕ) where
  terms : List (Fin d × ℤ)
  bound : ℤ
  deriving DecidableEq

def Row.coeff {d : ℕ} (row : Row d) (i : Fin d) : ℤ :=
  (row.terms.map (fun t => if t.1 = i then t.2 else 0)).sum

noncomputable def Row.value {d : ℕ} (row : Row d) (x : Fin d → ℝ) : ℝ :=
  ∑ i, (row.coeff i : ℝ) * x i

variable {d m : ℕ}

abbrev Current (m : ℕ) := List (Fin m × ℕ)

def bound (rows : Fin m → Row d) : Current m → ℤ
  | [] => 0
  | (j,p) :: tail => p * (rows j).bound + bound rows tail

def residual (rows : Fin m → Row d) : Current m → Fin d → ℤ
  | [], _ => 0
  | (j,p) :: tail, i => p * (rows j).coeff i + residual rows tail i

/-- Radius-two Cartesian coordinate bounds and radius-one phase bounds enter
    as the corresponding component of the explicit integer vector s. -/
def check (rows : Fin m → Row d) (s : Fin d → ℕ) (w : Current m) : Bool :=
  decide (bound rows w + ∑ i, (s i : ℤ) * |residual rows w i| < 0)

private theorem weighted_upper (rows : Fin m → Row d) (x : Fin d → ℝ)
    (valid : ∀ j, (rows j).value x ≤ ((rows j).bound : ℝ)) (w : Current m) :
    (∑ i, (residual rows w i : ℝ) * x i) ≤ (bound rows w : ℝ) := by
  induction w with
  | nil => simp [residual, bound]
  | cons head tail ih =>
    obtain ⟨j,p⟩ := head
    have step := mul_le_mul_of_nonneg_left (valid j) (Nat.cast_nonneg p : (0 : ℝ) ≤ p)
    simp only [residual, bound, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    exact add_le_add (by simpa [Row.value] using step) ih

/-- A negative priced sum after paying every uncancelled coordinate excludes
    every point of the stated box satisfying the original rows. -/
theorem sound (rows : Fin m → Row d) (s : Fin d → ℕ) (w : Current m)
    (accepted : check rows s w = true) (x : Fin d → ℝ)
    (box : ∀ i, |x i| ≤ (s i : ℝ))
    (valid : ∀ j, (rows j).value x ≤ ((rows j).bound : ℝ)) : False := by
  have hv := weighted_upper rows x valid w
  have hn : bound rows w + ∑ i, (s i : ℤ) * |residual rows w i| < 0 :=
    of_decide_eq_true accepted
  have hn' : (bound rows w : ℝ) +
      ∑ i, (s i : ℝ) * |(residual rows w i : ℝ)| < 0 := by exact_mod_cast hn
  have each (i : Fin d) : -((s i : ℝ) * |(residual rows w i : ℝ)|) ≤
      (residual rows w i : ℝ) * x i := by
    have hh := mul_le_mul_of_nonneg_left (box i) (abs_nonneg (residual rows w i : ℝ))
    rw [mul_comm (s i : ℝ)]
    have e := neg_abs_le ((residual rows w i : ℝ) * x i)
    rw [abs_mul] at e
    linarith
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  rw [Finset.sum_neg_distrib] at hh
  linarith

end DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent
