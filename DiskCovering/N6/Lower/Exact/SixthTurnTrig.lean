module

public import DiskCovering.Exact.Interval.IntervalArithmetic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Exact sine and cosine enclosures for all integer multiples of pi/3.
Only sqrt(3) needs an interval check; the six values and integer periodicity
are identities. The integer reduction works for negative frequencies too. -/

namespace DiskCovering.N6.Lower.Exact.SixthTurnTrig

open DiskCovering.Exact.Interval

def sqrt3Box : Bounds :=
  ⟨173205080756887729352744634150587236 / 10^35,
   173205080756887729352744634150587237 / 10^35⟩

theorem sqrt3_check : CheckSqrt (pointBounds 3) sqrt3Box := by
  decide +kernel

theorem sqrt3_contains : Contains sqrt3Box (Real.sqrt 3) :=
  DiskCovering.Exact.Interval.sqrt sqrt3_check (pointBounds_contains 3)

def residue (n : ℤ) : Fin 6 := ⟨(n % 6).toNat, by omega⟩

def cosValue : Fin 6 → ℚ := ![1,1/2,-1/2,-1,-1/2,1/2]

noncomputable def sinValue : Fin 6 → ℝ :=
  ![0,Real.sqrt 3/2,Real.sqrt 3/2,0,-(Real.sqrt 3/2),-(Real.sqrt 3/2)]

def halfSqrt3Box : Bounds := scaleBounds sqrt3Box (1/2)

def sinBase : Fin 6 → Bounds := ![
  pointBounds 0,halfSqrt3Box,halfSqrt3Box,pointBounds 0,
  negBounds halfSqrt3Box,negBounds halfSqrt3Box]

def cosBox (n : ℤ) : Bounds := pointBounds (cosValue (residue n))
def sinBox (n : ℤ) : Bounds := sinBase (residue n)

private theorem angle_mod_six (n : ℤ) :
    (n : ℝ)*Real.pi/3 = ((n % 6 : ℤ) : ℝ)*Real.pi/3 +
      ((n / 6 : ℤ) : ℝ)*(2*Real.pi) := by
  have hn : n = n % 6 + 6*(n/6) := by omega
  have hr : (n : ℝ) = ((n % 6 : ℤ) : ℝ)+6*((n/6 : ℤ) : ℝ) := by
    exact_mod_cast hn
  rw [hr]
  ring

theorem cos_mod_six (n : ℤ) :
    Real.cos ((n : ℝ)*Real.pi/3) = Real.cos (((n % 6 : ℤ) : ℝ)*Real.pi/3) := by
  rw [angle_mod_six, Real.cos_add_int_mul_two_pi]

theorem sin_mod_six (n : ℤ) :
    Real.sin ((n : ℝ)*Real.pi/3) = Real.sin (((n % 6 : ℤ) : ℝ)*Real.pi/3) := by
  rw [angle_mod_six, Real.sin_add_int_mul_two_pi]

theorem cos_sixth (k : Fin 6) :
    Real.cos ((k.val : ℝ)*Real.pi/3) = (cosValue k : ℝ) := by
  have h2 : (2 : ℝ)*Real.pi/3 = Real.pi-Real.pi/3 := by ring
  have h3 : (3 : ℝ)*Real.pi/3 = Real.pi := by ring
  have h4 : (4 : ℝ)*Real.pi/3 = Real.pi/3+Real.pi := by ring
  have h5 : (5 : ℝ)*Real.pi/3 = 2*Real.pi-Real.pi/3 := by ring
  fin_cases k <;>
    norm_num [cosValue,h2,h3,h4,h5,Real.cos_pi_sub,Real.cos_add_pi,
      Real.cos_two_pi_sub,Real.cos_pi_div_three]

theorem sin_sixth (k : Fin 6) :
    Real.sin ((k.val : ℝ)*Real.pi/3) = sinValue k := by
  have h2 : (2 : ℝ)*Real.pi/3 = Real.pi-Real.pi/3 := by ring
  have h3 : (3 : ℝ)*Real.pi/3 = Real.pi := by ring
  have h4 : (4 : ℝ)*Real.pi/3 = Real.pi/3+Real.pi := by ring
  have h5 : (5 : ℝ)*Real.pi/3 = 2*Real.pi-Real.pi/3 := by ring
  fin_cases k <;>
    norm_num [sinValue,h2,h3,h4,h5,Real.sin_pi_sub,Real.sin_add_pi,
      Real.sin_two_pi_sub,Real.sin_pi_div_three]

theorem residue_cast (n : ℤ) :
    ((residue n).val : ℝ) = ((n % 6 : ℤ) : ℝ) := by
  have hi : ((residue n).val : ℤ) = n % 6 := by
    dsimp [residue]
    omega
  exact_mod_cast hi

theorem halfSqrt3_contains : Contains halfSqrt3Box (Real.sqrt 3/2) := by
  convert scaleBounds_contains sqrt3_contains (1/2) using 1 <;>
    norm_num [halfSqrt3Box]; ring

theorem sinBase_contains (k : Fin 6) : Contains (sinBase k) (sinValue k) := by
  have hp := halfSqrt3_contains
  have hn := negBounds_contains hp
  have hz := pointBounds_contains 0
  fin_cases k
  · simpa [sinBase,sinValue] using hz
  · simpa [sinBase,sinValue] using hp
  · simpa [sinBase,sinValue] using hp
  · simpa [sinBase,sinValue] using hz
  · simpa [sinBase,sinValue] using hn
  · simpa [sinBase,sinValue] using hn

theorem cos_contains (n : ℤ) : Contains (cosBox n) (Real.cos ((n : ℝ)*Real.pi/3)) := by
  rw [cos_mod_six, ← residue_cast, cos_sixth]
  exact pointBounds_contains _

theorem sin_contains (n : ℤ) : Contains (sinBox n) (Real.sin ((n : ℝ)*Real.pi/3)) := by
  rw [sin_mod_six, ← residue_cast, sin_sixth]
  exact sinBase_contains _

end DiskCovering.N6.Lower.Exact.SixthTurnTrig
