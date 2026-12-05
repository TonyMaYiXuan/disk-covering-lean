module

public import DiskCovering.N22.Lower.Compact.Residual.RectangleData
meta import DiskCovering.Basic
meta import DiskCovering.Energy.Analytic.ConcaveSupportCertificate
meta import DiskCovering.Energy.SupportCapacity.SupportCapacity
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityAlgebra
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityConcavityTwoSevenths
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityMarkedTwoSevenths
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityPointCertificate
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityProfile
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityRadial
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityRadialTwoSevenths
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityTangent
meta import DiskCovering.Geometry.Wheel.DirectArcArea
meta import DiskCovering.Geometry.Wheel.WheelArcCalculus
meta import DiskCovering.Geometry.Wheel.WheelAreaCalculus
meta import DiskCovering.Geometry.Wheel.WheelPriceSupport
meta import DiskCovering.Geometry.Wheel.WheelScalarAlgebra
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.Exact.Interval.Interval
meta import DiskCovering.Exact.Interval.IntervalArithmetic
meta import DiskCovering.Exact.Interval.IntervalHorner
meta import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.Exact.Interval.ScalarTrigInterval
meta import DiskCovering.Geometry.Basic.GeneralPosition
meta import DiskCovering.Geometry.Basic.Irredundant
meta import DiskCovering.Geometry.Basic.Planar
meta import DiskCovering.Geometry.Basic.Plane
meta import DiskCovering.Geometry.Basic.VectorAngle
meta import DiskCovering.Geometry.CentralPatch.DiskRayCone
meta import DiskCovering.Geometry.CentralPatch.MarkedLensAngle
meta import DiskCovering.Geometry.CentralPatch.MarkedLensCone
meta import DiskCovering.Geometry.CentralPatch.MarkedLensTransport
meta import DiskCovering.Geometry.Circle.CircularCap
meta import DiskCovering.Geometry.Circle.ClippedChord
meta import DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps
meta import DiskCovering.Geometry.FiniteComplex.FiniteSectorPacking
meta import DiskCovering.Geometry.Rod.AngularSegment
meta import DiskCovering.Geometry.UnitDiskVoronoi.Boundary
meta import DiskCovering.Geometry.UnitDiskVoronoi.Circle
meta import DiskCovering.Geometry.UnitDiskVoronoi.Voronoi
meta import DiskCovering.Geometry.Wheel.PolarChordDistance
meta import DiskCovering.Geometry.Wheel.RelativeBoundaryAngle
meta import DiskCovering.Geometry.Wheel.WheelTriangleGeometry
meta import DiskCovering.N22.Lower.Compact.Data.Block000
meta import DiskCovering.N22.Lower.Compact.Data.Block001
meta import DiskCovering.N22.Lower.Compact.Residual.RectangleData
meta import DiskCovering.N22.Lower.Compact.Residual.RectangleGate
meta import DiskCovering.N22.Lower.Compact.Residual.RectanglePrimitives
meta import DiskCovering.N22.Lower.Compact.Tables
meta import DiskCovering.N22.Lower.Residual.BallEndpoint
meta import DiskCovering.N22.Lower.Residual.RadialFootprint
meta import DiskCovering.N22.Lower.Residual.ScalarBudget
meta import DiskCovering.N22.Lower.Residual.ScalarPointCertificate

@[expose] public section

namespace DiskCovering.N22.Residual.RadialGates.D4TwoGM

open RectangleGate RectangleData

def certificate : Certificate arcCount smallCount where
  kind := .markedMixed
  paired := false
  price := (7/4)
  radialPrice := (1/6)
  mixing := (1/5)
  intercept := (15477991/50000000)
  arcCut := arcCut
  radial := radial
  aux := aux
  dCut := smallCut
  resourceCap := smallResourceCap
  cell := smallCell false
  tail := smallTail false

def actualCheck : Bool := shapeCheck && check certificate

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem actual_checked : actualCheck = true := by native_decide

theorem bound {a d : ℝ} (ha : a ∈ MarkedCalculus.physical U)
    (hd : (RadialFootprint.radialFloor : ℝ) ≤ d) (g : Geometry .markedMixed a d) :
    g.value (1/5)+((7/4) : ℝ)*a+
      ((1/4) : ℝ)*
        resource false d ≤ ((15477991/50000000) : ℝ) := by
  have hc : check certificate = true := (Bool.and_eq_true_iff.mp actual_checked).2
  have h := check_sound certificate hc ha hd g
  norm_num [certificate,factor] at h ⊢
  exact h

end DiskCovering.N22.Residual.RadialGates.D4TwoGM
