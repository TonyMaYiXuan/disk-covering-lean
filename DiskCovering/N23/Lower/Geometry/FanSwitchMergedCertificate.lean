module

public import DiskCovering.N23.Lower.Geometry.FanSwitchPriceCertificate
public import DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate

@[expose] public section

/-! Six fixed group-pair gates for the two fans flanking one zero fan.
The geometric-mean lower radius and the complete merged-owner tangent
remain separate checked quantities in each record. -/
namespace DiskCovering.N23.Lower.Geometry.FanSwitchMergedCertificate
open Root (gapCap)

open Energy.SupportCapacity Exact.Interval Energy.SupportCapacity.TangentCertificate
open DiskCovering.N23.Lower.Geometry.FanSwitchPriceCertificate

def viewMax : ℚ := 117/500

structure Certificate where
  point : DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate.Certificate
  ratio : ℚ
  theta : ℚ
  price : ℚ
  cost : ℚ
  product : ℚ
  weight : ℚ
  limit : ℚ
  root : Bounds
  sine : Bounds
  viewSine : Bounds
  deriving DecidableEq, Repr

def Facts (d : Certificate) (normal : ℚ) : Prop :=
  0 ≤ d.product ∧ 0 < d.ratio ∧ d.ratio ≤ d.root.lo ∧
    0 < d.theta ∧ d.theta ≤ 1 ∧
    d.theta*d.point.eta*d.ratio+1-d.theta = eta*d.ratio ∧
    d.theta*d.price = d.weight-DiskCovering.N23.Lower.Geometry.FanSwitchPriceCertificate.price ∧
    ((d.root.lo ≤ 2 ∧ d.sine.hi ≤ d.root.lo*d.viewSine.lo/2) ∨ 2 ≤ d.root.lo) ∧
    2/3 ≤ d.viewSine.lo ∧ CheckSqrt (pointBounds d.product) d.root ∧
    d.point.bound+d.price*d.point.anchor+
      (mulBounds (subBounds (pointBounds d.price)
        (DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceCertificate.negativeSlope d.point))
        ⟨-d.point.anchor,gapCap-d.point.anchor⟩).hi ≤ d.cost ∧
    2*eta+DiskCovering.N23.Lower.Geometry.FanSwitchPriceCertificate.price*(3*gapCap-1)+4*normal+d.limit+d.theta*d.cost < 1

instance (d : Certificate) (normal : ℚ) : Decidable (Facts d normal) := by
  unfold Facts
  infer_instance

def check (d : Certificate) (normal : ℚ) : Bool :=
  DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate.check d.point &&
    (decide (Facts d normal) &&
      (checkSinPi (d.ratio*viewMax/2) d.sine && checkSinPi viewMax d.viewSine))

end DiskCovering.N23.Lower.Geometry.FanSwitchMergedCertificate
