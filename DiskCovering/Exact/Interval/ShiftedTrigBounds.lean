module

public import DiskCovering.Exact.Interval.RationalTrigBounds
public import Mathlib.Tactic

@[expose] public section

/-! Rational turn bounds with an explicitly checked whole-turn shift.
Five small shifts cover every phase used by the candidate and residual
certificates. The semantic theorem itself is for every rational input. -/
namespace DiskCovering.Exact.Interval.ShiftedTrig

def shift (k : Fin 5) : ℚ := (k.val : ℚ)-2

private theorem whole_turn (k : Fin 5) :
    Real.sin (2*Real.pi*(shift k : ℝ))=0 ∧
      Real.cos (2*Real.pi*(shift k : ℝ))=1 := by
  have hs4 : Real.sin (4*Real.pi)=0 := by
    rw [show 4*Real.pi=2*Real.pi+2*Real.pi by ring,Real.sin_add]
    simp
  have hc4 : Real.cos (4*Real.pi)=1 := by
    rw [show 4*Real.pi=2*Real.pi+2*Real.pi by ring,Real.cos_add]
    simp
  fin_cases k <;> norm_num [shift,hs4,hc4,Real.sin_neg,Real.cos_neg,
    show (2:ℝ)*Real.pi*(-2)=-(4*Real.pi) by ring,
    show (2:ℝ)*Real.pi*(-1)=-(2*Real.pi) by ring,
    show (2:ℝ)*Real.pi*2=4*Real.pi by ring]

theorem sin_shift (u : ℚ) (k : Fin 5) :
    Real.sin (2*Real.pi*(u : ℝ)) =
      Real.sin (2*Real.pi*((u-shift k : ℚ) : ℝ)) := by
  have hid : 2*Real.pi*(u : ℝ) =
      2*Real.pi*((u-shift k : ℚ) : ℝ)+2*Real.pi*(shift k : ℝ) := by
    push_cast
    ring
  rw [hid,Real.sin_add,(whole_turn k).1,(whole_turn k).2]
  ring

theorem cos_shift (u : ℚ) (k : Fin 5) :
    Real.cos (2*Real.pi*(u : ℝ)) =
      Real.cos (2*Real.pi*((u-shift k : ℚ) : ℝ)) := by
  have hid : 2*Real.pi*(u : ℝ) =
      2*Real.pi*((u-shift k : ℚ) : ℝ)+2*Real.pi*(shift k : ℝ) := by
    push_cast
    ring
  rw [hid,Real.cos_add,(whole_turn k).1,(whole_turn k).2]
  ring

def checkSinTurn (u : ℚ) (k : Fin 5) (lo hi : ℚ) : Bool :=
  DiskCovering.Exact.Interval.RationalTrig.checkSinTurn (u-shift k) lo hi

def checkCosTurn (u : ℚ) (k : Fin 5) (lo hi : ℚ) : Bool :=
  DiskCovering.Exact.Interval.RationalTrig.checkCosTurn (u-shift k) lo hi

theorem sin_sound (u : ℚ) (k : Fin 5) (lo hi : ℚ)
    (h : checkSinTurn u k lo hi=true) :
    (lo : ℝ) ≤ Real.sin (2*Real.pi*(u : ℝ)) ∧
      Real.sin (2*Real.pi*(u : ℝ)) ≤ (hi : ℝ) := by
  rw [sin_shift u k]
  exact DiskCovering.Exact.Interval.RationalTrig.sinTurnBounds_sound (u-shift k) lo hi h

theorem cos_sound (u : ℚ) (k : Fin 5) (lo hi : ℚ)
    (h : checkCosTurn u k lo hi=true) :
    (lo : ℝ) ≤ Real.cos (2*Real.pi*(u : ℝ)) ∧
      Real.cos (2*Real.pi*(u : ℝ)) ≤ (hi : ℝ) := by
  rw [cos_shift u k]
  exact DiskCovering.Exact.Interval.RationalTrig.cosTurnBounds_sound (u-shift k) lo hi h

end DiskCovering.Exact.Interval.ShiftedTrig
