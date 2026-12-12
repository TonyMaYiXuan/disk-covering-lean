module

public import DiskCovering.N23.Root.Constants
public import DiskCovering.Energy.SupportCapacity.SupportCapacityThirdTangent

@[expose] public section

/-! A rational point certificate for any fixed shadow span in [1,2].
The old ordinary-shadow point supplies only the physical anchor and its
radial intervals. The variable span has its own value and slope gates. -/
namespace DiskCovering.N23.Lower.Geometry.VariableShadowCertificate
open Root (gapCap upperRadiusQ)

open Energy.SupportCapacity Exact.Interval Energy.SupportCapacity.TangentCertificate

structure Certificate where
  base : Energy.SupportCapacity.TangentCertificate.Certificate
  span : ℚ
  value : ℚ
  price : ℚ
  intercept : ℚ
  sinValue : Bounds
  profileRoot : Bounds
  deriving DecidableEq, Repr

def shifted (d : Certificate) : Bounds := Energy.SupportCapacity.TangentCertificate.shifted upperRadiusQ d.base
def radicand (d : Certificate) : Bounds :=
  subBounds (nonnegativePowBounds (shifted d) 2) (pointBounds (d.span^2))
def denominator (d : Certificate) : Bounds := mulBounds (mulBounds d.base.root (shifted d)) d.profileRoot
def negativeSlope (d : Certificate) : Bounds :=
  mulBounds (mulBounds (scaleBounds d.base.sinAnchor d.span)
    (Energy.SupportCapacity.TangentCertificate.radial upperRadiusQ d.base)) (positiveInvBounds (denominator d))
def slopeError (d : Certificate) : Bounds :=
  mulBounds (subBounds (pointBounds d.price) (negativeSlope d))
    ⟨-d.base.anchor,gapCap-d.base.anchor⟩

def Facts (d : Certificate) : Prop :=
  d.base.kind = .F ∧ 1 ≤ d.span ∧ d.span ≤ 2 ∧
    0 ≤ d.value ∧ d.value ≤ 1/2 ∧ d.span < (shifted d).lo ∧
    CheckSqrt (radicand d) d.profileRoot ∧ 0 < (denominator d).lo ∧
    d.span/(shifted d).lo ≤ d.sinValue.lo ∧
    d.value+d.price*d.base.anchor+(slopeError d).hi ≤ d.intercept

instance (d : Certificate) : Decidable (Facts d) := by unfold Facts; infer_instance

def check (d : Certificate) : Bool :=
  Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap d.base &&
    (decide (Facts d) && checkSinPi d.value d.sinValue)

theorem facts {d : Certificate} (h : check d = true) : Facts d :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1

theorem base_checked {d : Certificate} (h : check d = true) :
    Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap d.base = true :=
  (Bool.and_eq_true_iff.mp h).1

end DiskCovering.N23.Lower.Geometry.VariableShadowCertificate
