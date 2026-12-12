module

public import DiskCovering.Energy.Analytic.ConcaveSupportCertificate
public import DiskCovering.Exact.Interval.IntervalArithmetic

@[expose] public section

/-!
# From exact local enclosures to a global scalar support line

The certificate contains only rational numbers.  Its soundness theorem uses
the actual function value and actual derivative at the reference point.
Both derivative endpoints and both arc-error endpoints enter the bound.
-/

namespace DiskCovering.Energy.SupportCapacity.TangentSupport

open Exact.Interval

structure Certificate where
  reference : ℚ
  price : ℚ
  valueHi : ℚ
  derivative : Bounds
  arcHi : ℚ
  intercept : ℚ

def correction (c : Certificate) : ℚ := max 0
  (mulBounds (addBounds c.derivative (pointBounds c.price))
    ⟨-c.reference, c.arcHi - c.reference⟩).hi

def check (c : Certificate) : Bool := decide
  (0 ≤ c.reference ∧ c.reference ≤ c.arcHi ∧
    c.valueHi + c.price * c.reference + correction c ≤ c.intercept)

/-- The same checker applies on the convex marked sublevel domain. -/
theorem check_sound_on (c : Certificate) (hc : check c = true)
    {f : ℝ → ℝ} {S : Set ℝ} {d : ℝ}
    (hconc : ConcaveOn ℝ S f)
    (href : (c.reference : ℝ) ∈ S)
    (hrange : ∀ a ∈ S, 0 ≤ a ∧ a ≤ (c.arcHi : ℝ))
    (hvalue : f (c.reference : ℝ) ≤ (c.valueHi : ℝ))
    (hderivative : Contains c.derivative d)
    (hd : HasDerivAt f d (c.reference : ℝ))
    (a : ℝ) (ha : a ∈ S) :
    f a + (c.price : ℝ) * a ≤ (c.intercept : ℝ) := by
  have hchecked : 0 ≤ c.reference ∧ c.reference ≤ c.arcHi ∧
      c.valueHi + c.price * c.reference + correction c ≤ c.intercept :=
    of_decide_eq_true hc
  have hbudget : (c.valueHi : ℝ) + (c.price : ℝ) * (c.reference : ℝ) +
      (correction c : ℝ) ≤ (c.intercept : ℝ) := by exact_mod_cast hchecked.2.2
  have harange := hrange a ha
  have herror : Contains ⟨-c.reference, c.arcHi - c.reference⟩
      (a - (c.reference : ℝ)) := by
    constructor
    · simpa using sub_le_sub_right harange.1 (c.reference : ℝ)
    · simpa using sub_le_sub_right harange.2 (c.reference : ℝ)
  have hprice : Contains (addBounds c.derivative (pointBounds c.price))
      (d + (c.price : ℝ)) := addBounds_contains hderivative (pointBounds_contains _)
  have hproduct := (mulBounds_contains hprice herror).2
  have hcorrection :
      ((mulBounds (addBounds c.derivative (pointBounds c.price))
        ⟨-c.reference, c.arcHi - c.reference⟩).hi : ℝ) ≤ (correction c : ℝ) := by
    exact_mod_cast (le_max_right (0 : ℚ)
      (mulBounds (addBounds c.derivative (pointBounds c.price))
        ⟨-c.reference, c.arcHi - c.reference⟩).hi)
  have ht := Analytic.ConcaveSupportCertificate.le_tangent hconc href ha hd
  linarith

end DiskCovering.Energy.SupportCapacity.TangentSupport
