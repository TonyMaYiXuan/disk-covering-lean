module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityTangentCertificate

@[expose] public section

/-! Finite point data for the supplied fan-footprint tangents. No real
analysis, classical choice, or matrix data is imported by this checker. -/
namespace DiskCovering.N23.Lower.Geometry.FanTangent

open Exact.Interval Energy.SupportCapacity.TangentCertificate

structure Certificate where
  anchor : ℚ
  weight : ℚ
  price : ℚ
  value : ℚ
  bound : ℚ
  sinAnchor : Bounds
  cosValue : Bounds
  radical : Bounds
  deriving DecidableEq, Repr

def sineSquare (d : Certificate) : Bounds := nonnegativePowBounds d.sinAnchor 2
def radicalArgument (d : Certificate) : Bounds :=
  subBounds (scaleBounds (sineSquare d) 49) (pointBounds 1)
def denominator (d : Certificate) : Bounds := mulBounds d.sinAnchor d.radical
def derivative (d : Certificate) : Bounds :=
  mulBounds (subBounds (pointBounds 1) (scaleBounds (sineSquare d) 7))
    (positiveInvBounds (denominator d))
def cosineArgument (d : Certificate) : Bounds :=
  scaleBounds (mulBounds
    (addBounds (pointBounds 1) (scaleBounds (sineSquare d) 7))
    (positiveInvBounds d.sinAnchor)) (1/8)
def error (d : Certificate) : Bounds :=
  mulBounds (addBounds (scaleBounds (derivative d) d.weight) (pointBounds d.price))
    ⟨-d.anchor,1/2-d.anchor⟩

def Facts (d : Certificate) : Prop :=
  0 < d.anchor ∧ d.anchor < 1/2 ∧ 0 ≤ d.weight ∧
  0 ≤ d.value ∧ d.value ≤ 1 ∧ 1/5 ≤ d.sinAnchor.lo ∧
  CheckSqrt (radicalArgument d) d.radical ∧ 0 < (denominator d).lo ∧
  d.cosValue.hi ≤ (cosineArgument d).lo ∧
  d.weight*d.value+d.price*d.anchor+(error d).hi ≤ d.bound

instance (d : Certificate) : Decidable (Facts d) := by
  unfold Facts
  infer_instance

def check (d : Certificate) : Bool :=
  (decide (Facts d) && checkSinPi d.anchor d.sinAnchor) && checkCosPi d.value d.cosValue

theorem facts {d : Certificate} (h : check d = true) : Facts d := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.1

end DiskCovering.N23.Lower.Geometry.FanTangent
