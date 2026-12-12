module

public import DiskCovering.N23.Root.Constants
public import DiskCovering.Energy.SupportCapacity.SupportCapacityTangentCertificate

@[expose] public section

/-! One fixed phase tangent and fixed radial threshold gates. All
acceptance arithmetic uses rational sine, cosine and square roots. -/
namespace DiskCovering.N23.Lower.Geometry.TallFanPhaseCertificate
open Energy.SupportCapacity Exact.Interval

structure Certificate where
  phase : ℚ
  value : ℚ
  eta : ℚ
  intercept : ℚ
  sinPhase : Bounds
  cosPhase : Bounds
  sinValue : Bounds
  root : Bounds
  deriving DecidableEq, Repr

def radicand (d : Certificate) : Bounds :=
  subBounds (pointBounds ((53/50 : ℚ)^2)) (nonnegativePowBounds d.sinPhase 2)
def derivative (d : Certificate) : Bounds :=
  scaleBounds (mulBounds d.cosPhase (positiveInvBounds d.root)) (1/2)
def error (d : Certificate) : Bounds :=
  mulBounds (subBounds (derivative d) (pointBounds d.eta)) ⟨-d.phase,1/2-d.phase⟩
def Facts (d : Certificate) : Prop :=
  0≤d.phase ∧ d.phase≤1/2 ∧ 0≤d.value ∧ d.value≤1/2 ∧
  0≤d.sinPhase.lo ∧ CheckSqrt (radicand d) d.root ∧ 0<d.root.lo ∧
  d.sinPhase.hi≤(53/50 : ℚ)*d.sinValue.lo ∧
  d.value/2-d.eta*d.phase+(error d).hi≤d.intercept

instance (d : Certificate) : Decidable (Facts d) := by unfold Facts;infer_instance

def check (d : Certificate) : Bool :=
  decide (Facts d) && Energy.SupportCapacity.TangentCertificate.checkSinPi d.phase d.sinPhase &&
    Energy.SupportCapacity.TangentCertificate.checkCosPi d.phase d.cosPhase &&
    Energy.SupportCapacity.TangentCertificate.checkSinPi d.value d.sinValue

theorem check_facts {d : Certificate} (h : check d=true) : Facts d := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.1.1

end DiskCovering.N23.Lower.Geometry.TallFanPhaseCertificate
