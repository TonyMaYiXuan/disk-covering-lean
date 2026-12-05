module

public import DiskCovering.N20.Root.RadiusBounds
public import DiskCovering.Geometry.Basic.Rotation

meta import DiskCovering.Basic
meta import DiskCovering.Exact.Matrix.HarmonicResponse
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FiniteRangeCheck
meta import DiskCovering.Exact.Matrix.SparseAccum
meta import DiskCovering.Exact.Root.BoxContraction
meta import DiskCovering.Exact.Root.RootIsolation
meta import DiskCovering.Geometry.Basic.Plane
meta import DiskCovering.Geometry.Basic.Rotation
meta import DiskCovering.N20.Root.Certificate
meta import DiskCovering.N20.Root.Checker
meta import DiskCovering.N20.Root.CheckerCore
meta import DiskCovering.N20.Root.Data
meta import DiskCovering.N20.Root.DataSample
meta import DiskCovering.N20.Root.Input
meta import DiskCovering.N20.Root.IntegerArithmetic
meta import DiskCovering.N20.Root.IntegerBlockAssembly
meta import DiskCovering.N20.Root.IntegerBlockRuntime
meta import DiskCovering.N20.Root.IntegerBlockSample
meta import DiskCovering.N20.Root.IntegerBoth
meta import DiskCovering.N20.Root.IntegerBounds
meta import DiskCovering.N20.Root.IntegerCertificate
meta import DiskCovering.N20.Root.IntegerCertificate.Block000
meta import DiskCovering.N20.Root.IntegerCertificate.Block001
meta import DiskCovering.N20.Root.IntegerCertificate.Block002
meta import DiskCovering.N20.Root.IntegerCertificate.Block003
meta import DiskCovering.N20.Root.IntegerCertificate.Block004
meta import DiskCovering.N20.Root.IntegerCertificate.Block005
meta import DiskCovering.N20.Root.IntegerCertificate.Block006
meta import DiskCovering.N20.Root.IntegerCertificate.Block007
meta import DiskCovering.N20.Root.IntegerCheckerBridge
meta import DiskCovering.N20.Root.IntegerCurvature
meta import DiskCovering.N20.Root.IntegerFoldRows
meta import DiskCovering.N20.Root.IntegerLogicalRows
meta import DiskCovering.N20.Root.IntegerRowValues
meta import DiskCovering.N20.Root.IntegerRuntime
meta import DiskCovering.N20.Root.IntegerSampleThree
meta import DiskCovering.N20.Root.IntegerScaling
meta import DiskCovering.N20.Root.IntegerSparse
meta import DiskCovering.N20.Root.IntegralCoefficients
meta import DiskCovering.N20.Root.Inverse.Block000
meta import DiskCovering.N20.Root.Inverse.Block001
meta import DiskCovering.N20.Root.Inverse.Block002
meta import DiskCovering.N20.Root.Inverse.Block003
meta import DiskCovering.N20.Root.Isolated
meta import DiskCovering.N20.Root.PolynomialCoefficients
meta import DiskCovering.N20.Root.PolynomialData
meta import DiskCovering.N20.Root.PolynomialEquations
meta import DiskCovering.N20.Root.PolynomialEvaluation
meta import DiskCovering.N20.Root.PolynomialModel
meta import DiskCovering.N20.Root.Quadratic
meta import DiskCovering.N20.Root.QuadraticInput
meta import DiskCovering.N20.Root.RadiusBounds
meta import DiskCovering.N20.Root.System

@[expose] public section

/-! The public 20-disc configuration and its exact source-frame link.

`configuration/critical/definition.json` specifies `align_center`, centre 8,
sign -1.  The rotation below normalizes that very labelled direction from the
same 198-variable root.  Source certificates continue to use q₀=(1,0).
-/

namespace DiskCovering.N20

noncomputable def sourceCenters : Fin 20 → Point := Root.sourceCenters
noncomputable def sourceAnchors (i : Fin 13) : Point :=
  Root.nodePos Root.actualRoot ⟨i.val, by omega⟩

noncomputable def frameDirection : Point := vsmul (-1) (sourceCenters 8)

private theorem frame_coordinate_check :
    Root.Data.midpoint 40 + Root.Data.tinyRadius < -(4/5 : ℚ) := by native_decide

theorem frameDirection_pos : 0 < sqNorm frameDirection := by
  have hx := (Root.actualRoot_bounds 40).2
  have hu : (Root.Data.midpoint 40 : ℝ) + (Root.Data.tinyRadius : ℝ) < -(4/5 : ℝ) := by
    have h := Rat.cast_lt (K := ℝ).mpr frame_coordinate_check
    push_cast at h
    exact h
  have hneg : Root.actualRoot 40 < -(4/5 : ℝ) := hx.trans_lt hu
  change 0 < ((-1 : ℝ) * Root.actualRoot 40)^2 + ((-1 : ℝ) * Root.actualRoot 41)^2
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (by linarith)) (sq_nonneg _)

noncomputable def sourceToFormal : Rotation := Rotation.align frameDirection frameDirection_pos
noncomputable def centers : Fin 20 → Point := fun i => sourceToFormal.apply (sourceCenters i)
noncomputable def anchors (i : Fin 13) : Point := sourceToFormal.apply (sourceAnchors i)

theorem formal_direction_axis :
    sourceToFormal.apply frameDirection = (Real.sqrt (sqNorm frameDirection), 0) :=
  Rotation.align_axis frameDirection frameDirection_pos

theorem centers_source_link (i : Fin 20) :
    sourceToFormal.inverse.apply (centers i) = sourceCenters i :=
  sourceToFormal.inverse_apply _

theorem anchors_source_link (i : Fin 13) :
    sourceToFormal.inverse.apply (anchors i) = sourceAnchors i :=
  sourceToFormal.inverse_apply _

theorem formal_distance (i : Fin 13) (j : Fin 20) :
    sqDist (anchors i) (centers j) = sqDist (sourceAnchors i) (sourceCenters j) :=
  sourceToFormal.sqDist_apply _ _

theorem formal_cover_iff_source : covers 20 centers radius ↔ covers 20 sourceCenters radius :=
  sourceToFormal.covers_apply sourceCenters radius

theorem radius_pos : 0 < radius := Root.radius_pos
theorem radius_nonneg : 0 ≤ radius := Root.radius_nonneg
theorem radius_sq : radius^2 = Root.radiusSq Root.actualRoot := Root.radius_sq
theorem radius_lt_searchBound : radius < (27084817843999 / 10^14 : ℝ) :=
  Root.radius_lt_searchBound

end DiskCovering.N20
