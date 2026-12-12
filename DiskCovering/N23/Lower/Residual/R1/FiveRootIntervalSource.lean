module

public import DiskCovering.Exact.Interval.Interval
public import DiskCovering.Exact.Interval.RationalTrigBounds
public import DiskCovering.N23.Lower.Residual.R1.FiveRootPeakSource

@[expose] public section

/-! Small exact expression certificates for the fixed five-root peak
intervals. Rational arithmetic is recomputed, while square-root bounds
and inverse-trigonometric upper angles are proposed and checked. No
transcendental value is a trusted table entry. -/

namespace DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

open DiskCovering.Exact.Interval

inductive Expression where
  | rat : ℚ → Expression
  | variable : Expression
  | pi : Expression
  | add : Expression → Expression → Expression
  | neg : Expression → Expression
  | mul : Expression → Expression → Expression
  | div : Expression → Expression → Expression
  | sq : Expression → Expression
  | sqrt : Expression → Expression
  | asin : Expression → Expression
  | acos : Expression → Expression
  deriving DecidableEq, Repr

inductive Certificate where
  | rat : ℚ → Certificate
  | variable : Certificate
  | pi : Certificate
  | add : Certificate → Certificate → Certificate
  | neg : Certificate → Certificate
  | mul : Certificate → Certificate → Certificate
  | div : Certificate → Certificate → Certificate
  | sq : Certificate → Certificate
  | sqrt : Bounds → Certificate → Certificate
  | asin : ℚ → Certificate → Certificate
  | acos : ℚ → Certificate → Certificate
  deriving DecidableEq, Repr

def piBounds : Bounds :=
  ⟨314159265358979323846 / 10^20,314159265358979323847 / 10^20⟩

def addBounds (a b : Bounds) : Bounds := ⟨a.lo+b.lo,a.hi+b.hi⟩
def negBounds (a : Bounds) : Bounds := ⟨-a.hi,-a.lo⟩
def mulBounds (a b : Bounds) : Bounds :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩
def invBounds (a : Bounds) : Bounds := ⟨a.hi⁻¹,a.lo⁻¹⟩

def expression : Certificate → Expression
  | .rat q => .rat q
  | .variable => .variable
  | .pi => .pi
  | .add a b => .add (expression a) (expression b)
  | .neg a => .neg (expression a)
  | .mul a b => .mul (expression a) (expression b)
  | .div a b => .div (expression a) (expression b)
  | .sq a => .sq (expression a)
  | .sqrt _ a => .sqrt (expression a)
  | .asin _ a => .asin (expression a)
  | .acos _ a => .acos (expression a)

def range (input : Bounds) : Certificate → Bounds
  | .rat q => ⟨q,q⟩
  | .variable => input
  | .pi => piBounds
  | .add a b => addBounds (range input a) (range input b)
  | .neg a => negBounds (range input a)
  | .mul a b => mulBounds (range input a) (range input b)
  | .div a b => mulBounds (range input a) (invBounds (range input b))
  | .sq a => mulBounds (range input a) (range input a)
  | .sqrt result _ => result
  | .asin angle _ => ⟨0,angle⟩
  | .acos angle _ => ⟨0,angle⟩

def asinCheck (upper angle : ℚ) : Bool :=
  decide (0 ≤ angle ∧ angle ≤ 3/2) &&
    DiskCovering.Exact.Interval.RationalTrig.checkSinRadian angle upper 1

def acosCheck (lower angle : ℚ) : Bool :=
  if 1 ≤ lower then decide (0 ≤ angle)
  else decide (0 ≤ angle ∧ angle ≤ piBounds.lo) &&
    DiskCovering.Exact.Interval.RationalTrig.checkCosRadian angle (-1) lower

def check (input : Bounds) : Certificate → Bool
  | .rat _ => true
  | .variable => true
  | .pi => true
  | .add a b => check input a && check input b
  | .neg a => check input a
  | .mul a b => check input a && check input b
  | .div a b => (check input a && check input b) &&
      decide (0 < (range input b).lo ∨ (range input b).hi < 0)
  | .sq a => check input a
  | .sqrt result a => check input a && decide (CheckSqrt (range input a) result)
  | .asin angle a => (check input a && decide (0 ≤ (range input a).lo)) &&
      asinCheck (range input a).hi angle
  | .acos angle a => check input a && acosCheck (range input a).lo angle

def checkExpression (input : Bounds) (expected : Expression) (c : Certificate) : Bool :=
  check input c && decide (expression c = expected)

def checkList (expected : Expression) (upper : ℚ) :
    List Bounds → List Certificate → Bool
  | [], [] => true
  | input::inputs, c::cs =>
      (checkExpression input expected c && decide ((range input c).hi ≤ upper)) &&
        checkList expected upper inputs cs
  | _, _ => false

def rootInputs (lo hi : ℚ) (segments : List DiskCovering.N23.Lower.Exact.PositiveBasisRootCover.Segment) : List Bounds :=
  ⟨lo,lo⟩::⟨hi,hi⟩::
    ((segments.filter (fun s => s.retain)).map (fun s => ⟨s.lo,s.hi⟩))

def nearExpression (s : ℚ) : Expression :=
  let d := Expression.rat DiskCovering.N23.Lower.Residual.R1.FiveRootPeakSource.comparisonScale
  let t := Expression.variable
  let u := Expression.div (.add t (.rat (-s))) (.rat 2)
  let m := Expression.add (.rat s) u
  let h := Expression.sqrt (.add (.rat 1) (.neg (.sq u)))
  let alpha := Expression.acos
    (.div (.add (.add (.sq d) (.sq t)) (.rat (-1)))
      (.mul (.mul (.rat 2) d) t))
  .div (.add (.mul (.rat (2*DiskCovering.N23.Lower.Residual.R1.FiveRootPeakSource.price)) alpha)
    (.asin (.div (.add (.rat 1) h) m))) (.mul (.rat 2) .pi)

def farExpression (s : ℚ) : Expression :=
  let d := Expression.rat DiskCovering.N23.Lower.Residual.R1.FiveRootPeakSource.comparisonScale
  let t := Expression.variable
  let l := Expression.add t (.rat (-1))
  let alpha := Expression.acos
    (.div (.add (.add (.sq d) (.sq t)) (.rat (-1)))
      (.mul (.mul (.rat 2) d) t))
  let phi := Expression.acos
    (.div (.add (.sq l) (.rat (s^2-9)))
      (.mul (.rat (2*s)) l))
  .div (.add (.add (.mul (.rat (4*DiskCovering.N23.Lower.Residual.R1.FiveRootPeakSource.price)) alpha) phi)
    (.asin (.div (.rat 1) l))) (.mul (.rat 2) .pi)

end DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource
