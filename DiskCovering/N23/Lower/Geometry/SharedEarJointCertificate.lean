module

public import DiskCovering.N23.Root.Constants
public import DiskCovering.Energy.SupportCapacity.SupportCapacityTangentCertificate

@[expose] public section

/-! Rational fixed-anchor certificates for the two-arc shared-ear
term. The input tangent records certify their original physical radial
values. The new gates certify the common square root and both partial
derivatives, including their separate slope-error rectangles. -/

namespace DiskCovering.N23.Lower.Geometry.SharedEarJointCertificate
open Root (gapCap upperRadiusQ)

open Energy.SupportCapacity Exact.Interval

structure Certificate where
  left : Energy.SupportCapacity.TangentCertificate.Certificate
  right : Energy.SupportCapacity.TangentCertificate.Certificate
  shift : ℚ
  priceLeft : ℚ
  priceRight : ℚ
  value : ℚ
  intercept : ℚ
  root : Bounds
  sinValue : Bounds
  deriving DecidableEq,Repr

def mean (d : Certificate) : Bounds :=
  subBounds (scaleBounds (addBounds (Energy.SupportCapacity.TangentCertificate.radial upperRadiusQ d.left)
    (Energy.SupportCapacity.TangentCertificate.radial upperRadiusQ d.right)) (1/2)) (pointBounds d.shift)

def radicand (d : Certificate) : Bounds :=
  subBounds (nonnegativePowBounds (mean d) 2) (pointBounds (9/4))

def denominator (d : Certificate) (side : Energy.SupportCapacity.TangentCertificate.Certificate) : Bounds :=
  mulBounds (mulBounds side.root (mean d)) d.root

def negativeSlope (d : Certificate) (side : Energy.SupportCapacity.TangentCertificate.Certificate) : Bounds :=
  mulBounds (scaleBounds (mulBounds side.sinAnchor
    (Energy.SupportCapacity.TangentCertificate.radial upperRadiusQ side)) (3/4))
      (positiveInvBounds (denominator d side))

def slopeError (d : Certificate) (side : Energy.SupportCapacity.TangentCertificate.Certificate) (price : ℚ) : Bounds :=
  mulBounds (subBounds (pointBounds price) (negativeSlope d side))
    ⟨-side.anchor,gapCap-side.anchor⟩

def Facts (d : Certificate) : Prop :=
  d.shift ≤ 3/2 ∧ 0 < d.left.anchor ∧ 0 < d.right.anchor ∧
  0 ≤ d.value ∧ d.value ≤ 1/2 ∧ 3/2 < (mean d).lo ∧
  CheckSqrt (radicand d) d.root ∧
  0 < (denominator d d.left).lo ∧ 0 < (denominator d d.right).lo ∧
  (3/2)/(mean d).lo ≤ d.sinValue.lo ∧
  d.value+d.priceLeft*d.left.anchor+d.priceRight*d.right.anchor+
    (slopeError d d.left d.priceLeft).hi+
    (slopeError d d.right d.priceRight).hi ≤ d.intercept

instance (d : Certificate) : Decidable (Facts d) := by
  unfold Facts
  infer_instance

def check (d : Certificate) : Bool :=
  Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap d.left &&
  Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap d.right &&
  Energy.SupportCapacity.TangentCertificate.checkSinPi d.value d.sinValue && decide (Facts d)

theorem check_parts {d : Certificate} (h : check d=true) :
    Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap d.left=true ∧
    Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap d.right=true ∧
    Energy.SupportCapacity.TangentCertificate.checkSinPi d.value d.sinValue=true ∧ Facts d := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,of_decide_eq_true h.2⟩

end DiskCovering.N23.Lower.Geometry.SharedEarJointCertificate
