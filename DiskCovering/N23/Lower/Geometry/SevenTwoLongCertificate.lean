module

public import DiskCovering.N23.Lower.Geometry.FanBandCertificate
public import DiskCovering.N23.Lower.Geometry.PortSecantCertificate

@[expose] public section

/-! The twelve fixed radial-band rows for the seven-root two-fan proof.
N, M and T count two, one and zero normal endpoints respectively. The
last row of each kind uses global span/lens bounds and covers radius five,
which contains every original center in the unit disk. -/
namespace DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate

open Energy.SupportCapacity Exact.Interval Energy.SupportCapacity.TangentCertificate

inductive Kind | N | M | T
  deriving DecidableEq, Repr

def Kind.normalCount : Kind → ℕ | .N => 2 | .M => 1 | .T => 0
def eta : ℚ := 9/50
def outerPrice : ℚ := 9/5
def arcPrice : ℚ := 19/100

structure Certificate where
  kind : Kind
  radius : DiskCovering.N23.Lower.Geometry.FanBandCertificate.Certificate
  normal : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate
  theta : ℚ
  localPrice : ℚ
  angle : ℚ
  angleSine : Bounds
  port : DiskCovering.N23.Lower.Geometry.PortSecantCertificate.Certificate
  radialPort : Bool
  bound : ℚ
  deriving DecidableEq

def PortShape (d : Certificate) : Prop :=
  if d.kind = .N then True else
    d.port.eta = eta ∧ d.port.price = arcPrice+d.localPrice ∧
      if d.radialPort then
        if d.kind = .M then
          d.port.coefficient = 0 ∧ d.port.narrow = 2 ∧ d.port.constant = 0 ∧ d.port.sineTerm = d.angle/4
        else
          d.port.coefficient = 1 ∧ d.port.narrow = 0 ∧ d.port.constant = d.angle/4 ∧ d.port.sineTerm = 0
      else
        d.port.coefficient = 1 ∧ d.port.narrow = 1 ∧ d.port.constant = 0 ∧ d.port.sineTerm = 0

instance (d : Certificate) : Decidable (PortShape d) := by unfold PortShape; infer_instance

def Facts (d : Certificate) : Prop :=
  0 ≤ d.localPrice ∧ d.localPrice ≤ outerPrice ∧ 0 < d.theta ∧ d.theta ≤ 1 ∧
    0 ≤ d.angle ∧ d.angle ≤ 1/2 ∧
    (d.angle = 1/2 ∨ 1/d.radius.lower < d.angleSine.lo) ∧
    (if d.kind = .T then True else
      d.normal.kind = .E ∧
      d.theta*d.normal.eta*d.radius.ratio+1-d.theta = eta*d.radius.ratio ∧
      d.theta*d.normal.price = arcPrice+d.localPrice) ∧
    PortShape d ∧
    (outerPrice-d.localPrice)*d.radius.span+d.localPrice*d.radius.inside+
      (d.kind.normalCount : ℚ)*d.theta*d.normal.intercept+
        ((2-d.kind.normalCount : ℕ) : ℚ)*d.port.bound ≤ d.bound

instance (d : Certificate) : Decidable (Facts d) := by unfold Facts; infer_instance

def check (d : Certificate) : Bool :=
  DiskCovering.N23.Lower.Geometry.FanBandCertificate.check d.radius &&
    (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.normal &&
      (DiskCovering.N23.Lower.Geometry.PortSecantCertificate.check d.port &&
        (checkSinPi d.angle d.angleSine && decide (Facts d))))

theorem checked_of_components {d : Certificate}
    (hr : DiskCovering.N23.Lower.Geometry.FanBandCertificate.check d.radius = true)
    (hn : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.normal = true)
    (hp : DiskCovering.N23.Lower.Geometry.PortSecantCertificate.check d.port = true)
    (ha : checkSinPi d.angle d.angleSine = true) (hf : Facts d) : check d = true := by
  simp only [check,hr,hn,hp,ha,Bool.true_and,decide_eq_true_eq]
  exact hf

theorem components {d : Certificate} (h : check d = true) :
    DiskCovering.N23.Lower.Geometry.FanBandCertificate.check d.radius = true ∧ DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.normal = true ∧
      DiskCovering.N23.Lower.Geometry.PortSecantCertificate.check d.port = true ∧ checkSinPi d.angle d.angleSine = true ∧ Facts d := by
  rcases Bool.and_eq_true_iff.mp h with ⟨hr,h⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨hn,h⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨hp,h⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨ha,hf⟩
  exact ⟨hr,hn,hp,ha,of_decide_eq_true hf⟩

end DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate
