module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityTangentCertificate

@[expose] public section

/-! Rational enclosures at the supplied normal tangent. The second
angle is rounded downward once and its sub-threshold property is checked
exactly. There is no root search or fitted mathematical premise. -/
namespace DiskCovering.N23.Lower.Geometry.NormalAnchor

open Exact.Interval Energy.SupportCapacity.TangentCertificate

structure Certificate where
  q : ℚ
  y : ℚ
  betaUpper : ℚ
  gammaUpper : ℚ
  sinQ : Bounds
  cosQ : Bounds
  sinY : Bounds
  cosY : Bounds
  sinThreshold : Bounds
  deriving DecidableEq, Repr

def cotQ (d : Certificate) : Bounds := mulBounds d.cosQ (positiveInvBounds d.sinQ)
def cotY (d : Certificate) : Bounds := mulBounds d.cosY (positiveInvBounds d.sinY)
def denominator (d : Certificate) : Bounds :=
  scaleBounds (addBounds (scaleBounds (cotQ d) d.q) (scaleBounds (cotY d) d.y)) 6
def beta (d : Certificate) : Bounds := mulBounds (cotQ d) (positiveInvBounds (denominator d))
def gamma (d : Certificate) : Bounds := mulBounds (cotY d) (positiveInvBounds (denominator d))
def product (d : Certificate) : Bounds := scaleBounds (mulBounds d.sinQ d.sinY) 2

def Facts (d : Certificate) : Prop :=
  0 < d.q ∧ d.q < 1/2 ∧ 0 < d.y ∧ d.y < 1/2 ∧
  0 < d.sinQ.lo ∧ 0 < d.sinY.lo ∧ 0 < (denominator d).lo ∧
  (product d).hi ≤ d.sinThreshold.lo ∧
  (beta d).hi ≤ d.betaUpper ∧ (gamma d).hi ≤ d.gammaUpper

instance (d : Certificate) : Decidable (Facts d) := by
  unfold Facts
  infer_instance

def check (d : Certificate) : Bool :=
  ((((decide (Facts d) && checkSinPi d.q d.sinQ) && checkCosPi d.q d.cosQ) &&
    checkSinPi d.y d.sinY) && checkCosPi d.y d.cosY) && checkSinPi (1/3) d.sinThreshold

theorem facts {d : Certificate} (h : check d = true) : Facts d := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.1.1.1.1

end DiskCovering.N23.Lower.Geometry.NormalAnchor
