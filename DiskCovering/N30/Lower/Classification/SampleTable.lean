module

public import DiskCovering.Exact.Certificate.FastFin
public import Mathlib.Tactic
meta import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ShellSamples

def halfTan : Fin 15 → ℚ := ![0,21/100,45/100,73/100,111/100,173/100,308/100,951/100,
  -951/100,-308/100,-173/100,-111/100,-73/100,-45/100,-21/100]

def sampleQ (i : Fin 15) : ℚ × ℚ :=
  let t := halfTan i
  ((1-t^2)/(1+t^2),2*t/(1+t^2))

def far (i j : Fin 15) : Bool := decide ((31/50:ℚ) <
  ((sampleQ i).1-(sampleQ j).1)^2+((sampleQ i).2-(sampleQ j).2)^2)

/-- Each rational sample lies on the unit circle before coercion to the reals. -/
theorem unit_q : ∀ i : Fin 15, (sampleQ i).1^2+(sampleQ i).2^2=1 := by
  native_decide

theorem separated : ∀ i j k : Fin 15, i≠j → i≠k → j≠k →
    far i j = true ∨ far i k = true ∨ far j k = true := by native_decide

end DiskCovering.N30.Lower.Classification.ShellSamples
