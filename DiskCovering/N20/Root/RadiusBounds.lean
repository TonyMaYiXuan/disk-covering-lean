module

public import DiskCovering.N20.Root.Isolated
import DiskCovering.N20.Root.DataSample
import DiskCovering.N20.Root.IntegerBlockSample
import DiskCovering.N20.Root.IntegerSampleThree

meta import DiskCovering.Basic
meta import DiskCovering.Exact.Matrix.HarmonicResponse
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FiniteRangeCheck
meta import DiskCovering.Exact.Matrix.SparseAccum
meta import DiskCovering.Exact.Root.BoxContraction
meta import DiskCovering.Exact.Root.RootIsolation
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
meta import DiskCovering.N20.Root.System

@[expose] public section

namespace DiskCovering.N20.Root

open scoped BigOperators

/-- All geometric rows below use the point selected by the dual-box isolation theorem. -/
noncomputable abbrev actualRoot : Vector := exactRoot.val

theorem actualRoot_equations : equations actualRoot = 0 := exactRoot_spec

theorem actualRoot_mem : actualRoot ∈ Actual.tinyBox := exactRoot_mem_tinyBox

theorem actualRoot_mem_large : actualRoot ∈ Actual.largeBox := exactRoot.property

theorem actualRoot_unique60 (y : Vector) (hy : y ∈ Actual.largeBox) (hz : equations y = 0) :
    y = actualRoot := congrArg Subtype.val (eq_exactRoot ⟨y, hy⟩ hz)

theorem actualRoot_bounds (i : Index) :
    (Data.midpoint i : ℝ) - (Data.tinyRadius : ℝ) ≤ actualRoot i ∧
      actualRoot i ≤ (Data.midpoint i : ℝ) + (Data.tinyRadius : ℝ) := by
  have h := abs_le.mp (actualRoot_mem i)
  change -(Data.tinyRadius : ℝ) ≤ actualRoot i - (Data.midpoint i : ℝ) ∧
    actualRoot i - (Data.midpoint i : ℝ) ≤ (Data.tinyRadius : ℝ) at h
  constructor <;> linarith

def radiusLowerQ : ℚ :=
  270848178439977365194023876258935835871327123777682566733460 / 10^60
def radiusUpperQ : ℚ :=
  270848178439977365194023876258935835871327123777682566733461 / 10^60

theorem scalar_checks :
    0 < Data.midpoint 102 - Data.tinyRadius ∧
    radiusLowerQ^2 < Data.midpoint 102 - Data.tinyRadius ∧
    Data.midpoint 102 + Data.tinyRadius < radiusUpperQ^2 ∧
    radiusUpperQ < (27084817843999 / 10^14 : ℚ) ∧
    (∀ e : Rod, 0 < Data.midpoint (weightIndex e) - Data.tinyRadius) ∧
    (∀ a : Anchor, -(9/1000 : ℚ) < Data.midpoint (anchorWeightIndex a) - Data.tinyRadius ∧
      Data.midpoint (anchorWeightIndex a) + Data.tinyRadius < 0) := by
  native_decide

theorem actual_radiusSq_pos : 0 < radiusSq actualRoot := by
  have hl : (0 : ℝ) < (Data.midpoint 102 : ℝ) - (Data.tinyRadius : ℝ) := by
    exact_mod_cast scalar_checks.1
  exact hl.trans_le (actualRoot_bounds 102).1

noncomputable def sourceCenters (i : Fin 20) : Point := nodePos actualRoot (centerVertex i)

theorem radius_pos : 0 < radius := Real.sqrt_pos.2 actual_radiusSq_pos
theorem radius_nonneg : 0 ≤ radius := radius_pos.le
theorem radius_sq : radius^2 = radiusSq actualRoot := Real.sq_sqrt actual_radiusSq_pos.le

theorem radius_lower : (radiusLowerQ : ℝ) < radius := by
  have hl : (radiusLowerQ : ℝ)^2 <
      (Data.midpoint 102 : ℝ) - (Data.tinyRadius : ℝ) := by
    exact_mod_cast scalar_checks.2.1
  have ht := (actualRoot_bounds 102).1
  have hs : radius^2 = actualRoot 102 := radius_sq
  have hn : (0 : ℝ) < radiusLowerQ := by norm_num [radiusLowerQ]
  exact (sq_lt_sq₀ hn.le radius_nonneg).1 (by rw [hs]; exact hl.trans_le ht)

theorem radius_upper : radius < (radiusUpperQ : ℝ) := by
  have hu : (Data.midpoint 102 : ℝ) + (Data.tinyRadius : ℝ) < (radiusUpperQ : ℝ)^2 := by
    exact_mod_cast scalar_checks.2.2.1
  have ht := (actualRoot_bounds 102).2
  have hs : radius^2 = actualRoot 102 := radius_sq
  have hn : (0 : ℝ) < radiusUpperQ := by norm_num [radiusUpperQ]
  exact (sq_lt_sq₀ radius_nonneg hn.le).1 (by rw [hs]; exact ht.trans_lt hu)

theorem radius_lt_searchBound : radius < (27084817843999 / 10^14 : ℝ) :=
  radius_upper.trans (by norm_num [radiusUpperQ])

theorem actual_weights_pos (e : Rod) : 0 < weight actualRoot e := by
  have hl : (0 : ℝ) < (Data.midpoint (weightIndex e) : ℝ) - (Data.tinyRadius : ℝ) := by
    exact_mod_cast scalar_checks.2.2.2.2.1 e
  exact hl.trans_le (actualRoot_bounds (weightIndex e)).1

theorem actual_multipliers_bounds (a : Anchor) :
    -(9/1000 : ℝ) < anchorWeight actualRoot a ∧ anchorWeight actualRoot a < 0 := by
  have hl : -(9/1000 : ℝ) <
      (Data.midpoint (anchorWeightIndex a) : ℝ) - (Data.tinyRadius : ℝ) := by
    have h := Rat.cast_lt (K := ℝ).mpr (scalar_checks.2.2.2.2.2 a).1
    push_cast at h
    exact h
  have hu : (Data.midpoint (anchorWeightIndex a) : ℝ) + (Data.tinyRadius : ℝ) < 0 := by
    exact_mod_cast (scalar_checks.2.2.2.2.2 a).2
  exact ⟨hl.trans_le (actualRoot_bounds (anchorWeightIndex a)).1,
    (actualRoot_bounds (anchorWeightIndex a)).2.trans_lt hu⟩

theorem actual_contact (e : Rod) :
    sqDist (nodePos actualRoot (edges e).1) (nodePos actualRoot (edges e).2) = radius^2 := by
  rw [radius_sq]
  exact contact_of_root actualRoot_equations e

theorem actual_unit (a : Anchor) : sqDist (nodePos actualRoot (anchor a)) (0,0) = 1 :=
  unit_of_root actualRoot_equations a

theorem actual_stationarity (j : Coord) : stationarity actualRoot j = 0 :=
  stationarity_of_root actualRoot_equations j

theorem actual_normalization : ∑ e, weight actualRoot e = 1 :=
  normalization_of_root actualRoot_equations

end DiskCovering.N20.Root


namespace DiskCovering.N20

/-- Positive square root of the designated equilibrium coordinate. -/
noncomputable def radius : ℝ := Root.radius

theorem radius_bounds :
    0.27084817843997736519 ≤ radius ∧
    radius ≤ 0.27084817843997736520 := by
  constructor
  · apply le_trans _ Root.radius_lower.le
    norm_num [Root.radiusLowerQ]
  · apply le_trans Root.radius_upper.le
    norm_num [Root.radiusUpperQ]

end DiskCovering.N20
