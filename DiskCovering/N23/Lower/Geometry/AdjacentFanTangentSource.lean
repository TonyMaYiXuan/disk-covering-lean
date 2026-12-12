module

public import DiskCovering.N23.Root.Constants
public import DiskCovering.Energy.SupportCapacity.SupportCapacityTangentCertificate
public import DiskCovering.Exact.Interval.ScalarTrigInterval

@[expose] public section

/-! Finite point checks for γ Ω(a) − λ (T(a) − 1). The radius
enclosures are inherited verbatim from one ordinary shadow point. -/
namespace DiskCovering.N23.Lower.Geometry.AdjacentFanTangent
open Root (gapCap upperRadiusQ)
open Energy.SupportCapacity Exact.Interval

structure Certificate where
  base : Energy.SupportCapacity.TangentCertificate.Certificate
  weight : ℚ
  radialWeight : ℚ
  value : ℚ
  cosValue : Bounds
  root : Bounds
  price : ℚ
  intercept : ℚ
  deriving DecidableEq, Repr

def radial (d : Certificate) : Bounds := Energy.SupportCapacity.TangentCertificate.radial upperRadiusQ d.base
def argument (d : Certificate) : Bounds := scaleBounds (subBounds (radial d) (pointBounds 1)) (1/8)
def radicand (d : Certificate) : Bounds :=
  subBounds (pointBounds 1) (nonnegativePowBounds (argument d) 2)
def radialFactor (d : Certificate) : Bounds :=
  mulBounds (mulBounds d.base.sinAnchor (radial d)) (positiveInvBounds d.base.root)
def negativeSlope (d : Certificate) : Bounds :=
  mulBounds (radialFactor d)
    (addBounds (scaleBounds (positiveInvBounds d.root) (d.weight/8))
      (scaleBounds Exact.Interval.ScalarTrigInterval.piBounds d.radialWeight))
def error (d : Certificate) : Bounds :=
  mulBounds (subBounds (pointBounds d.price) (negativeSlope d))
    ⟨-d.base.anchor,gapCap-d.base.anchor⟩

def Facts (d : Certificate) : Prop :=
  0≤d.weight ∧ 0≤d.radialWeight ∧ 0≤d.value ∧ d.value≤1 ∧
  0≤(argument d).lo ∧ d.cosValue.hi≤(argument d).lo ∧
  CheckSqrt (radicand d) d.root ∧ 0<d.root.lo ∧ 0<d.base.root.lo ∧
  d.weight*d.value-d.radialWeight*((radial d).lo-1)+d.price*d.base.anchor+(error d).hi≤d.intercept

instance (d : Certificate) : Decidable (Facts d) := by unfold Facts;infer_instance

def check (d : Certificate) : Bool :=
  Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap d.base &&
    Energy.SupportCapacity.TangentCertificate.checkCosPi d.value d.cosValue && decide (Facts d)

theorem check_facts {d : Certificate} (h : check d=true) : Facts d := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true h.2

theorem base_checked {d : Certificate} (h : check d=true) :
    Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap d.base=true := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1

end DiskCovering.N23.Lower.Geometry.AdjacentFanTangent
