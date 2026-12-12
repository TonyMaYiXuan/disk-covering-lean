module

public import DiskCovering.N23.Lower.Geometry.OneCapPriceCertificate
public import DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceCertificate
public import DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

@[expose] public section

/-! Rational affine-line arithmetic for the fixed capped-star scalar
comparisons. Every summand names an existing exact point certificate;
the whole line is added before its residual slope is paid. -/

namespace DiskCovering.N23.Lower.Residual.R1.CappedScalarSource
open Root (gapCap upperRadiusQ)

open DiskCovering.Exact.Interval Energy.SupportCapacity Energy.SupportCapacity.TangentCertificate

def phaseExpression (η k : ℚ) : DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource.Expression :=
  let x := DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource.Expression.div (.rat η) (.mul .pi (.rat k))
  .add (.mul (.div (.rat η) .pi) (.asin x))
    (.neg (.mul (.rat k) (.add (.rat 1) (.neg (.sqrt (.add (.rat 1) (.neg (.sq x))))))))

inductive Atom where
  | basic : Energy.SupportCapacity.TangentCertificate.Certificate → Atom
  | normal : Geometry.EarPriceCertificate.Certificate → Atom
  | repeated : Geometry.RepeatedNormalPriceCertificate.Certificate → Atom
  | oneEnd : Geometry.OneCapPriceCertificate.CapPoint → Atom
  | phase : ℚ → ℚ → DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource.Certificate → Atom
  | constant : ℚ → Atom
  | linear : Atom
  deriving DecidableEq, Repr

structure Term where
  weight : ℚ
  atom : Atom
  deriving DecidableEq, Repr

structure Line where
  intercept : Bounds
  slope : Bounds
  deriving DecidableEq, Repr

def atomAnchor : Atom → ℚ
  | .basic d => d.anchor
  | .normal d => d.anchor
  | .repeated d => d.anchor
  | .oneEnd d => d.normal.anchor
  | .phase _ _ _ => 0
  | .constant _ => 0
  | .linear => 0

def atomUpper : Atom → ℚ
  | .basic d => d.value
  | .normal d => d.value-d.eta*d.phase+(Geometry.EarPriceCertificate.phaseError d).hi
  | .repeated d => d.bound
  | .oneEnd d => d.normal.anchor/2+d.beta
  | .phase _ _ c => (DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource.range ⟨0,0⟩ c).hi
  | .constant q => q
  | .linear => 0

def atomSlope : Atom → Bounds
  | .basic d => scaleBounds (negativeSlope upperRadiusQ d) (-1)
  | .normal d => scaleBounds (Geometry.EarPriceCertificate.negativeSlope d) (-1)
  | .repeated d => scaleBounds (Geometry.RepeatedNormalPriceCertificate.negativeSlope d) (-1)
  | .oneEnd d => subBounds (pointBounds (1/2)) (Geometry.OneCapPriceCertificate.capNegative d)
  | .phase _ _ _ => pointBounds 0
  | .constant _ => pointBounds 0
  | .linear => pointBounds 1

def atomLine (a : Atom) : Line :=
  ⟨subBounds (pointBounds (atomUpper a)) (scaleBounds (atomSlope a) (atomAnchor a)),
    atomSlope a⟩

def termLine (d : Term) : Line :=
  ⟨scaleBounds (atomLine d.atom).intercept d.weight,
    scaleBounds (atomLine d.atom).slope d.weight⟩

def sumLines : List Term → Line
  | [] => ⟨pointBounds 0,pointBounds 0⟩
  | d::ds =>
    ⟨addBounds (termLine d).intercept (sumLines ds).intercept,
      addBounds (termLine d).slope (sumLines ds).slope⟩

def atomCheck : Atom → Bool
  | .basic d => check upperRadiusQ gapCap d &&
      decide (d.kind=.F ∨ d.kind=.C ∨ d.kind=.G ∨ d.kind=.D)
  | .normal d => Geometry.EarPriceCertificate.check d && decide (d.kind=.E)
  | .repeated d => Geometry.RepeatedNormalPriceCertificate.check d
  | .oneEnd d => Geometry.OneCapPriceCertificate.capCheck d
  | .phase η k c => DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource.checkExpression ⟨0,0⟩ (phaseExpression η k) c
  | .constant _ => true
  | .linear => true

def termCheck (d : Term) : Bool := decide (0 ≤ d.weight) && atomCheck d.atom

def upperOn (ds : List Term) (lo hi : ℚ) : ℚ :=
  (sumLines ds).intercept.hi+(mulBounds (sumLines ds).slope ⟨lo,hi⟩).hi

def upper (ds : List Term) : ℚ := upperOn ds 0 gapCap

def checkOn (ds : List Term) (lo hi bound : ℚ) : Bool :=
  ds.all termCheck && decide (upperOn ds lo hi ≤ bound)

def check (ds : List Term) (bound : ℚ) : Bool :=
  checkOn ds 0 gapCap bound

end DiskCovering.N23.Lower.Residual.R1.CappedScalarSource
