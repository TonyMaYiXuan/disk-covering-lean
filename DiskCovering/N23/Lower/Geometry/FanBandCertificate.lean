module

public import DiskCovering.N23.Lower.Geometry.EarPriceCertificate

@[expose] public section

/-! Exact endpoint gates for a prescribed fan-radius band. The optional
internal lens gate is bypassed only when two individual original arc caps
already imply its stated internal span. No points or bands are searched. -/
namespace DiskCovering.N23.Lower.Geometry.FanBandCertificate
open Root (gapCap upperRadiusQ)

open Energy.SupportCapacity Exact.Interval Energy.SupportCapacity.TangentCertificate

structure Certificate where
  lower : ℚ
  upper : ℚ
  ratio : ℚ
  span : ℚ
  inside : ℚ
  ratioSin : Bounds
  spanSin : Bounds
  spanCos : Bounds
  internalPoint : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate
  internalSin : Bounds
  lensRoot : Bounds
  deriving DecidableEq, Repr

def sqrtThreeLower : ℚ := 1732050807568877/1000000000000000

def productBounds (d : Certificate) : Bounds :=
  mulBounds (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.radial d.internalPoint) d.internalSin

def lensRadicand (d : Certificate) : Bounds :=
  subBounds (pointBounds 1) (nonnegativePowBounds (productBounds d) 2)

def Facts (d : Certificate) : Prop :=
  1 ≤ d.lower ∧ d.lower ≤ d.upper ∧ 0 < d.ratio ∧ d.ratio ≤ d.lower ∧
    0 ≤ d.span ∧ d.span ≤ 1/2 ∧
    ((d.lower ≤ 2 ∧ d.ratioSin.hi ≤ sqrtThreeLower*d.lower/4) ∨ 2 ≤ d.lower) ∧
    (((upperRadiusQ*d.upper)^2 ≤ 1-9*upperRadiusQ^2 ∧
      2*(upperRadiusQ*d.upper)*d.spanCos.hi < 1+(upperRadiusQ*d.upper)^2-9*upperRadiusQ^2) ∨
      3*upperRadiusQ < d.spanSin.lo)

instance (d : Certificate) : Decidable (Facts d) := by unfold Facts; infer_instance

def InternalFacts (d : Certificate) : Prop :=
  d.internalPoint.anchor = d.inside/2 ∧ gapCap ≤ d.inside ∧
    0 ≤ (productBounds d).lo ∧ CheckSqrt (lensRadicand d) d.lensRoot ∧
    d.upper < 1/upperRadiusQ-1-2*d.lensRoot.hi

instance (d : Certificate) : Decidable (InternalFacts d) := by
  unfold InternalFacts
  infer_instance

def internalCheck (d : Certificate) : Bool :=
  decide (2*gapCap ≤ d.inside) ||
    (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.internalPoint &&
      (decide (InternalFacts d) && checkSinPi (d.inside-gapCap) d.internalSin))

def check (d : Certificate) : Bool :=
  decide (Facts d) && (checkSinPi (d.ratio/6) d.ratioSin &&
    (checkSinPi d.span d.spanSin && (checkCosPi d.span d.spanCos && internalCheck d)))

theorem facts {d : Certificate} (h : check d = true) : Facts d := by
  rw [check,Bool.and_eq_true_iff] at h
  exact of_decide_eq_true h.1

end DiskCovering.N23.Lower.Geometry.FanBandCertificate
