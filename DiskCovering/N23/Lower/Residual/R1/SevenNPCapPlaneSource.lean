module

public import DiskCovering.N23.Lower.Residual.R1.CappedScalarSource
public import DiskCovering.N23.Lower.Geometry.VariableShadowCertificate
public import DiskCovering.N23.Lower.Geometry.SharedEarJointCertificate

@[expose] public section

/-! Four original two-arc support planes. Ordinary one-variable lines
and the genuine common-owner joint tangent are added before either
residual slope is paid on its full original physical interval. -/
namespace DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneSource
open Root (gapCap)

open DiskCovering.Exact.Interval Energy.SupportCapacity DiskCovering.N23.Lower.Residual.R1.CappedScalarSource

structure Certificate where
  left : List Term
  right : List Term
  «variable» : Geometry.VariableShadowCertificate.Certificate
  joint : Geometry.SharedEarJointCertificate.Certificate
  close : Bool
  bound : ℚ
  deriving DecidableEq, Repr

def variableWeight (d : Certificate) : ℚ := if d.close then 1/2 else 0
def variableSlope (d : Certificate) : Bounds :=
  scaleBounds (Geometry.VariableShadowCertificate.negativeSlope d.variable) (-1)
def jointLeft (d : Certificate) : Bounds :=
  scaleBounds (Geometry.SharedEarJointCertificate.negativeSlope d.joint d.joint.left) (-1)
def jointRight (d : Certificate) : Bounds :=
  scaleBounds (Geometry.SharedEarJointCertificate.negativeSlope d.joint d.joint.right) (-1)
def variableIntercept (d : Certificate) : Bounds :=
  subBounds (pointBounds d.variable.value) (scaleBounds (variableSlope d) d.variable.base.anchor)
def jointIntercept (d : Certificate) : Bounds :=
  subBounds (subBounds (pointBounds d.joint.value)
    (scaleBounds (jointLeft d) d.joint.left.anchor)) (scaleBounds (jointRight d) d.joint.right.anchor)
def intercept (d : Certificate) : Bounds :=
  addBounds (addBounds (sumLines d.left).intercept (sumLines d.right).intercept)
    (addBounds (scaleBounds (variableIntercept d) (variableWeight d))
      (scaleBounds (jointIntercept d) (1/2)))
def slopeLeft (d : Certificate) : Bounds :=
  addBounds (sumLines d.left).slope (addBounds
    (scaleBounds (variableSlope d) (variableWeight d)) (scaleBounds (jointLeft d) (1/2)))
def slopeRight (d : Certificate) : Bounds :=
  addBounds (sumLines d.right).slope (scaleBounds (jointRight d) (1/2))
def upper (d : Certificate) : ℚ :=
  (intercept d).hi+(mulBounds (slopeLeft d) ⟨0,gapCap⟩).hi+
    (mulBounds (slopeRight d) ⟨0,gapCap⟩).hi

def check (d : Certificate) : Bool :=
  d.left.all termCheck && (d.right.all termCheck &&
    (Geometry.VariableShadowCertificate.check d.variable &&
      (Geometry.SharedEarJointCertificate.check d.joint && decide (upper d≤d.bound))))

theorem parts {d : Certificate} (h : check d=true) :
    d.left.all termCheck=true ∧ d.right.all termCheck=true ∧
      Geometry.VariableShadowCertificate.check d.variable=true ∧
      Geometry.SharedEarJointCertificate.check d.joint=true ∧ upper d≤d.bound := by
  rcases Bool.and_eq_true_iff.mp h with ⟨hl,h⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨hr,h⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨hv,h⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨hj,hg⟩
  exact ⟨hl,hr,hv,hj,of_decide_eq_true hg⟩

end DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneSource
