module

public import DiskCovering.N23.Root.Constants
public import DiskCovering.Energy.SupportCapacity.SupportCapacityTangentCertificate

@[expose] public section

/-! One fixed-parameter profile: asin(3/(T+1/2))/pi. Its exact
point and derivative gates reuse the supplied physical radial anchor. -/

namespace DiskCovering.N23.Lower.Geometry.SharedEarFarCertificate
open Root (gapCap upperRadiusQ)

open Energy.SupportCapacity Exact.Interval

structure Certificate where
  base : Energy.SupportCapacity.TangentCertificate.Certificate
  value : ℚ
  price : ℚ
  intercept : ℚ
  root : Bounds
  sinValue : Bounds
  deriving DecidableEq,Repr

def shifted (d : Certificate) : Bounds :=
  addBounds (Energy.SupportCapacity.TangentCertificate.radial upperRadiusQ d.base) (pointBounds (1/2))

def radicand (d : Certificate) : Bounds :=
  subBounds (nonnegativePowBounds (shifted d) 2) (pointBounds 9)

def denominator (d : Certificate) : Bounds := mulBounds (mulBounds d.base.root (shifted d)) d.root

def negativeSlope (d : Certificate) : Bounds :=
  mulBounds (scaleBounds (mulBounds d.base.sinAnchor
    (Energy.SupportCapacity.TangentCertificate.radial upperRadiusQ d.base)) 3) (positiveInvBounds (denominator d))

def slopeError (d : Certificate) : Bounds :=
  mulBounds (subBounds (pointBounds d.price) (negativeSlope d))
    ⟨-d.base.anchor,gapCap-d.base.anchor⟩

def Facts (d : Certificate) : Prop :=
  0 ≤ d.value ∧ d.value ≤ 1/2 ∧ 3 < (shifted d).lo ∧
  CheckSqrt (radicand d) d.root ∧ 0 < (denominator d).lo ∧
  3/(shifted d).lo ≤ d.sinValue.lo ∧
  d.value+d.price*d.base.anchor+(slopeError d).hi ≤ d.intercept

instance (d : Certificate) : Decidable (Facts d) := by
  unfold Facts
  infer_instance

def check (d : Certificate) : Bool :=
  Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap d.base &&
    Energy.SupportCapacity.TangentCertificate.checkSinPi d.value d.sinValue && decide (Facts d)

theorem check_parts {d : Certificate} (h : check d=true) :
    Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap d.base=true ∧
    Energy.SupportCapacity.TangentCertificate.checkSinPi d.value d.sinValue=true ∧ Facts d := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1,h.1.2,of_decide_eq_true h.2⟩

end DiskCovering.N23.Lower.Geometry.SharedEarFarCertificate
