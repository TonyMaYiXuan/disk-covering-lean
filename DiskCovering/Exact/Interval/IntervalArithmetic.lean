module

public import DiskCovering.Exact.Interval.Interval

@[expose] public section

/-!
Small deterministic endpoint constructors on the EXISTING Interval.Bounds.
All semantic results reuse the existing Contains, CheckAdd, CheckMul and
their soundness theorems. This is not another interval representation.

No floor, ceil, midpoint approximation or floating computation appears.
-/

namespace DiskCovering.Exact.Interval

def pointBounds (q : ℚ) : Bounds := ⟨q,q⟩

def addBounds (a b : Bounds) : Bounds := ⟨a.lo+b.lo,a.hi+b.hi⟩

def negBounds (a : Bounds) : Bounds := ⟨-a.hi,-a.lo⟩

def subBounds (a b : Bounds) : Bounds := addBounds a (negBounds b)

def mulBounds (a b : Bounds) : Bounds :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩

def scaleBounds (a : Bounds) (q : ℚ) : Bounds := mulBounds a (pointBounds q)

/-- This constructor is consumed only with a nonnegative lower endpoint. -/
def nonnegativePowBounds (a : Bounds) (n : ℕ) : Bounds := ⟨a.lo^n,a.hi^n⟩

def absUpper (a : Bounds) : ℚ := max |a.lo| |a.hi|

theorem addBounds_check (a b : Bounds) : CheckAdd a b (addBounds a b) :=
  ⟨le_rfl,le_rfl⟩

theorem negBounds_check (a : Bounds) : CheckNeg a (negBounds a) :=
  ⟨le_rfl,le_rfl⟩

theorem mulBounds_check (a b : Bounds) : CheckMul a b (mulBounds a b) := by
  unfold CheckMul mulBounds
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem pointBounds_contains (q : ℚ) : Contains (pointBounds q) (q : ℝ) := constant q

theorem addBounds_contains {a b : Bounds} {x y : ℝ}
    (hx : Contains a x) (hy : Contains b y) : Contains (addBounds a b) (x+y) :=
  add (addBounds_check a b) hx hy

theorem negBounds_contains {a : Bounds} {x : ℝ}
    (hx : Contains a x) : Contains (negBounds a) (-x) :=
  neg (negBounds_check a) hx

theorem subBounds_contains {a b : Bounds} {x y : ℝ}
    (hx : Contains a x) (hy : Contains b y) : Contains (subBounds a b) (x-y) := by
  simpa only [sub_eq_add_neg, subBounds] using
    addBounds_contains hx (negBounds_contains hy)

theorem mulBounds_contains {a b : Bounds} {x y : ℝ}
    (hx : Contains a x) (hy : Contains b y) : Contains (mulBounds a b) (x*y) :=
  mul (mulBounds_check a b) hx hy

theorem scaleBounds_contains {a : Bounds} {x : ℝ}
    (hx : Contains a x) (q : ℚ) : Contains (scaleBounds a q) (x*(q : ℝ)) :=
  mulBounds_contains hx (pointBounds_contains q)

theorem nonnegativePowBounds_contains {a : Bounds} {x : ℝ}
    (ha : 0 ≤ a.lo) (hx : Contains a x) (n : ℕ) :
    Contains (nonnegativePowBounds a n) (x^n) := by
  have haR : (0 : ℝ) ≤ a.lo := by exact_mod_cast ha
  have hxR : 0 ≤ x := haR.trans hx.1
  constructor
  · change ((a.lo^n : ℚ) : ℝ) ≤ x^n
    rw [Rat.cast_pow]
    exact pow_le_pow_left₀ haR hx.1 n
  · change x^n ≤ ((a.hi^n : ℚ) : ℝ)
    rw [Rat.cast_pow]
    exact pow_le_pow_left₀ hxR hx.2 n

theorem absUpper_nonneg (a : Bounds) : 0 ≤ absUpper a :=
  (abs_nonneg _).trans (le_max_left _ _)

theorem absUpper_sound {a : Bounds} {x : ℝ} (hx : Contains a x) :
    |x| ≤ (absUpper a : ℝ) := by
  have hlo : -absUpper a ≤ a.lo :=
    (neg_le_neg (le_max_left _ _)).trans (neg_abs_le _)
  have hhi : a.hi ≤ absUpper a :=
    (le_abs_self _).trans (le_max_right _ _)
  exact abs_le hx (by exact_mod_cast hlo) (by exact_mod_cast hhi)


end DiskCovering.Exact.Interval
