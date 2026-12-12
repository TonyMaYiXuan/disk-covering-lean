module

public import DiskCovering.N23.Lower.Geometry.FanBandCertificate

@[expose] public section

/-! The exact scalar gates for the prescribed fan-switch price rows.
The radius gates, original E point checks and rational final budgets are
independent of the later physical wheel and its original-owner resource. -/
namespace DiskCovering.N23.Lower.Geometry.FanSwitchPriceCertificate
open Root (gapCap)

open Energy.SupportCapacity

def eta : ℚ := 183/1000
def price : ℚ := 123/100
def pointValue (c : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate) : ℚ :=
  c.value-c.eta*c.phase+(DiskCovering.N23.Lower.Geometry.EarPriceCertificate.phaseError c).hi

structure NonAdjacent where
  radius : DiskCovering.N23.Lower.Geometry.FanBandCertificate.Certificate
  normal : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate
  theta : ℚ
  deriving DecidableEq, Repr

def NonAdjacent.Facts (d : NonAdjacent) (n h : ℚ) : Prop :=
  d.normal.kind = .E ∧ 0 < d.theta ∧ d.theta ≤ 1 ∧
    d.theta*d.normal.eta*d.radius.ratio+1-d.theta = eta*d.radius.ratio ∧
    d.normal.anchor = (d.radius.span-d.radius.inside)/2 ∧
    0 ≤ (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope d.normal).lo ∧
    d.theta*(DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope d.normal).hi ≤ price ∧
    2*eta+price*(5*gapCap-1)+4*n+h+2*d.theta*pointValue d.normal+price*d.radius.span < 1

instance (n h : ℚ) (d : NonAdjacent) : Decidable (d.Facts n h) := by
  unfold NonAdjacent.Facts
  infer_instance

def NonAdjacent.check (d : NonAdjacent) (n h : ℚ) : Bool :=
  DiskCovering.N23.Lower.Geometry.FanBandCertificate.check d.radius &&
    (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.normal && decide (d.Facts n h))

structure Flanking where
  radius : DiskCovering.N23.Lower.Geometry.FanBandCertificate.Certificate
  normal : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate
  theta : ℚ
  weight : ℚ
  limit : ℚ
  deriving DecidableEq, Repr

def Flanking.Facts (d : Flanking) : Prop :=
  d.normal.kind = .E ∧ 0 < d.theta ∧ d.theta ≤ 1 ∧
    d.theta*d.normal.eta*d.radius.ratio+1-d.theta = eta*d.radius.ratio ∧
    0 ≤ d.weight ∧ d.weight ≤ price ∧ d.theta*d.normal.price = d.weight ∧
    d.theta*d.normal.intercept+(price-d.weight)*d.radius.span+d.weight*d.radius.inside < d.limit

instance (d : Flanking) : Decidable d.Facts := by unfold Flanking.Facts; infer_instance

def Flanking.check (d : Flanking) : Bool :=
  DiskCovering.N23.Lower.Geometry.FanBandCertificate.check d.radius &&
    (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.normal && decide d.Facts)

end DiskCovering.N23.Lower.Geometry.FanSwitchPriceCertificate
