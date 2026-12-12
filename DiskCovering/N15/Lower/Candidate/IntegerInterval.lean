module

public import DiskCovering.Exact.Interval.IntervalHorner
public import Mathlib.Tactic

@[expose] public section

namespace DiskCovering.N15.Lower.Candidate

open scoped BigOperators

/-- Integer intervals. The scale belongs to the interpreted expression,
not to the data type; no rounding is performed by these operations. -/
structure IntInterval where
  lo : Int
  hi : Int
  deriving Repr, DecidableEq

def IntInterval.Contains (a : IntInterval) (x : ℝ) : Prop :=
  (a.lo : ℝ) ≤ x ∧ x ≤ (a.hi : ℝ)

def IntInterval.point (x : Int) : IntInterval := ⟨x,x⟩
def IntInterval.add (a b : IntInterval) : IntInterval := ⟨a.lo+b.lo,a.hi+b.hi⟩
def IntInterval.neg (a : IntInterval) : IntInterval := ⟨-a.hi,-a.lo⟩
def IntInterval.sub (a b : IntInterval) : IntInterval := a.add b.neg
def IntInterval.mul (a b : IntInterval) : IntInterval :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩
def IntInterval.scale (a : IntInterval) (k : Int) : IntInterval := a.mul (.point k)
def IntInterval.absUpper (a : IntInterval) : Int := max |a.lo| |a.hi|

def IntInterval.sum {n : Nat} (a : Fin n → IntInterval) : IntInterval :=
  ⟨∑ i,(a i).lo,∑ i,(a i).hi⟩

theorem IntInterval.point_sound (k : Int) : (IntInterval.point k).Contains (k : ℝ) :=
  ⟨le_rfl,le_rfl⟩

theorem IntInterval.add_sound {a b : IntInterval} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) : (a.add b).Contains (x+y) := by
  constructor
  · simpa only [add,Int.cast_add] using add_le_add hx.1 hy.1
  · simpa only [add,Int.cast_add] using add_le_add hx.2 hy.2

theorem IntInterval.neg_sound {a : IntInterval} {x : ℝ}
    (hx : a.Contains x) : a.neg.Contains (-x) := by
  constructor
  · simpa only [neg,Int.cast_neg] using neg_le_neg hx.2
  · simpa only [neg,Int.cast_neg] using neg_le_neg hx.1

theorem IntInterval.sub_sound {a b : IntInterval} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) : (a.sub b).Contains (x-y) := by
  simpa only [sub,sub_eq_add_neg] using IntInterval.add_sound hx (IntInterval.neg_sound hy)

theorem IntInterval.mul_sound {a b : IntInterval} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) : (a.mul b).Contains (x*y) := by
  have hlo1 : (a.mul b).lo ≤ a.lo*b.lo :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hlo2 : (a.mul b).lo ≤ a.lo*b.hi :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hlo3 : (a.mul b).lo ≤ a.hi*b.lo :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hlo4 : (a.mul b).lo ≤ a.hi*b.hi :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hhi1 : a.lo*b.lo ≤ (a.mul b).hi :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hhi2 : a.lo*b.hi ≤ (a.mul b).hi :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hhi3 : a.hi*b.lo ≤ (a.mul b).hi :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hhi4 : a.hi*b.hi ≤ (a.mul b).hi :=
    (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨Exact.Interval.IntervalHorner.rectangle_lower hx hy
      ⟨by exact_mod_cast hlo1,by exact_mod_cast hlo2,
       by exact_mod_cast hlo3,by exact_mod_cast hlo4⟩,
    Exact.Interval.IntervalHorner.rectangle_upper hx hy
      ⟨by exact_mod_cast hhi1,by exact_mod_cast hhi2,
       by exact_mod_cast hhi3,by exact_mod_cast hhi4⟩⟩

theorem IntInterval.scale_sound {a : IntInterval} {x : ℝ}
    (hx : a.Contains x) (k : Int) : (a.scale k).Contains (x*(k : ℝ)) :=
  IntInterval.mul_sound hx (point_sound k)

theorem IntInterval.sum_sound {n : Nat} {a : Fin n → IntInterval} {x : Fin n → ℝ}
    (hx : ∀ i,(a i).Contains (x i)) : (IntInterval.sum a).Contains (∑ i,x i) := by
  constructor
  · simpa only [sum,Int.cast_sum] using Finset.sum_le_sum (fun i _ => (hx i).1)
  · simpa only [sum,Int.cast_sum] using Finset.sum_le_sum (fun i _ => (hx i).2)

theorem IntInterval.absUpper_nonneg (a : IntInterval) : 0 ≤ a.absUpper :=
  (abs_nonneg _).trans (le_max_left _ _)

theorem IntInterval.absUpper_sound {a : IntInterval} {x : ℝ}
    (hx : a.Contains x) : |x| ≤ (a.absUpper : ℝ) := by
  have hlo : -a.absUpper ≤ a.lo :=
    (neg_le_neg (le_max_left _ _)).trans (neg_abs_le _)
  have hhi : a.hi ≤ a.absUpper := (le_abs_self _).trans (le_max_right _ _)
  rw [abs_le]
  constructor
  · have h : -(a.absUpper : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast hlo
    exact h.trans hx.1
  · have h : (a.hi : ℝ) ≤ (a.absUpper : ℝ) := by exact_mod_cast hhi
    exact hx.2.trans h

end DiskCovering.N15.Lower.Candidate
