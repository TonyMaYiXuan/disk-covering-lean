module

public import DiskCovering.N21.Lower.Classification.SixDisk.Geometry.ArcBounds
meta import DiskCovering.N21.Lower.Classification.SixDisk.Geometry.ArcBounds
public import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.Exact.Interval.RationalTrigBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

namespace DiskCovering.N21.Lower.Classification.SixDisk.Geometry.ArcCoordinates
open DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryRegularity
noncomputable section

theorem actual_arc_le_asin {centers : Fin 6 → Point}
    (h : NormalizedCover centers threshold) (C : BoundaryCycle centers)
    (i : Fin C.count) : C.halfArc i ≤ Real.arcsin threshold := by
  have hspan := actual_boundary_cycle_arc_lt_four_twentyfirsts h C i
  have hnonneg := C.arc_span_pos i
  have hsine := boundary_arc_sine_le h.covering (C.owner i)
    (sub_nonneg.mp hnonneg.le) (by linarith :
      C.turns i.succ - C.turns i.castSucc ≤ 1/2)
    (C.arc_endpoints i).1 (C.arc_endpoints i).2
  have hsine' : Real.sin (C.halfArc i) ≤ threshold := by
    simpa [DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.halfArc] using hsine
  have hhalf : C.halfArc i ≤ Real.pi/2 := by
    have hprod := mul_lt_mul_of_pos_left hspan Real.pi_pos
    dsimp [DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.halfArc]
    nlinarith [Real.pi_pos, hprod]
  have hm := Real.arcsin_le_arcsin hsine'
  rw [Real.arcsin_sin (by linarith [C.halfArc_pos i, Real.pi_pos]) hhalf] at hm
  exact hm

private theorem sine_check :
    Exact.Interval.RationalTrig.checkSinRadian (59/100) (5563/10000) (5564/10000) = true := by
  native_decide

/-- A rational angle cap, valid throughout the entire six-cover threshold range. -/
theorem two_arcsin_threshold_lt_cap :
    2 * Real.arcsin threshold < (59/50 : ℝ) := by
  have hs := (Exact.Interval.RationalTrig.sinRadianBounds_sound (59/100)
    (5563/10000) (5564/10000) sine_check).1
  norm_num at hs
  have harg : (59/100 : ℝ) ∈ Set.Ioc (-(Real.pi/2)) (Real.pi/2) := by
    constructor <;> linarith [Real.pi_gt_three]
  have ha : Real.arcsin threshold < (59/100 : ℝ) :=
    (Real.arcsin_lt_iff_lt_sin' harg).mpr (by norm_num [threshold]; linarith)
  linarith

end
end DiskCovering.N21.Lower.Classification.SixDisk.Geometry.ArcCoordinates
