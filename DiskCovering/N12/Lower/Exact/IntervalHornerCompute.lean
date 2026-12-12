module

public import DiskCovering.Exact.Interval.IntervalHorner

@[expose] public section

/-! Compute fixed-denominator Horner traces, then check every step using the
existing interval checker. The generator is untrusted; soundness uses only the
checker theorem, so rounding or a malformed trace cannot prove a false bound. -/
namespace DiskCovering.N12.Lower.Exact.IntervalHorner
open DiskCovering.Exact.Interval.IntervalHorner (Bounds check check_sound eval)

def roundedStep (D L U a : ℤ) (b : Bounds) : Bounds :=
  let p := L * b.lower
  let q := L * b.upper
  let r := U * b.lower
  let s := U * b.upper
  let lo := min (min p q) (min r s)
  let hi := max (max p q) (max r s)
  ⟨lo / D + a * D, -((-hi) / D) + a * D⟩

def computedTrace (D L U : ℤ) (cs : List ℤ) : Bounds × List Bounds :=
  cs.reverse.foldl (fun (b, rows) a => (roundedStep D L U a b, b :: rows))
    (⟨0, 0⟩, [])

def computedCheck (D L U : ℤ) (cs : List ℤ) : Bool :=
  let trace := computedTrace D L U cs
  check D L U cs trace.1 trace.2

theorem computedCheck_sound {D L U : ℤ} (hD : 0 < D) (cs : List ℤ)
    (h : computedCheck D L U cs = true) {x : ℝ}
    (hx : (L : ℝ) ≤ (D : ℝ)*x ∧ (D : ℝ)*x ≤ (U : ℝ)) :
    ((computedTrace D L U cs).1.lower : ℝ) ≤ (D : ℝ)*eval cs x ∧
      (D : ℝ)*eval cs x ≤ ((computedTrace D L U cs).1.upper : ℝ) := by
  exact check_sound hD cs _ _ h hx

end DiskCovering.N12.Lower.Exact.IntervalHorner
