module

public import DiskCovering.N20.Lower.Classification.RepeatGap
public import DiskCovering.N20.Lower.Classification.ActualEntrance

meta import DiskCovering.Basic
meta import DiskCovering.Geometry.Wheel.DirectArcArea
meta import DiskCovering.Geometry.Wheel.TwoDiskArcCalculus
meta import DiskCovering.Geometry.Wheel.TwoDiskViewCalculus
meta import DiskCovering.Geometry.Wheel.WheelAnchor
meta import DiskCovering.Geometry.Wheel.WheelArcCalculus
meta import DiskCovering.Geometry.Wheel.WheelAreaCalculus
meta import DiskCovering.Geometry.Wheel.WheelPriceSupport
meta import DiskCovering.Geometry.Wheel.WheelScalarAlgebra
meta import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.Geometry.Basic.CoverStability
meta import DiskCovering.Geometry.Basic.GeneralPosition
meta import DiskCovering.Geometry.Basic.Irredundant
meta import DiskCovering.Geometry.Basic.Normalization
meta import DiskCovering.Geometry.Basic.Planar
meta import DiskCovering.Geometry.Basic.Plane
meta import DiskCovering.Geometry.Basic.PreparedCover
meta import DiskCovering.Geometry.Basic.Projection
meta import DiskCovering.Geometry.Basic.Rotation
meta import DiskCovering.Geometry.Basic.VectorAngle
meta import DiskCovering.Geometry.CentralPatch.StarBoundaryCover
meta import DiskCovering.Geometry.Circle.CircleArcConvexity
meta import DiskCovering.Geometry.Circle.CircleCenterBranch
meta import DiskCovering.Geometry.Circle.CircleSampleCount
meta import DiskCovering.Geometry.Circle.CircleTriangleSine
meta import DiskCovering.Geometry.Circle.CircularCap
meta import DiskCovering.Geometry.Circle.ClippedChord
meta import DiskCovering.Geometry.Circle.ThreeNeighborDisks
meta import DiskCovering.Geometry.FiniteComplex.FiniteConvexEuler
meta import DiskCovering.Geometry.FiniteComplex.FiniteConvexValuation
meta import DiskCovering.Geometry.FiniteComplex.FiniteIntervalPacking
meta import DiskCovering.Geometry.Radial.BoundaryArcCapacity
meta import DiskCovering.Geometry.Radial.BoundaryDirectionCap
meta import DiskCovering.Geometry.Radial.RadialArcCapacity
meta import DiskCovering.Geometry.Radial.RadialBoundaryArc
meta import DiskCovering.Geometry.Radial.RadialBoundaryCycle
meta import DiskCovering.Geometry.Radial.RadialBoundaryPartition
meta import DiskCovering.Geometry.Radial.RadialBoundaryRegularity
meta import DiskCovering.Geometry.Radial.RadialBoundaryVertices
meta import DiskCovering.Geometry.Radial.RadialCapCore
meta import DiskCovering.Geometry.Radial.RadialCycleNeighbors
meta import DiskCovering.Geometry.Radial.RadialFaceExtension
meta import DiskCovering.Geometry.Radial.RadialNormalization
meta import DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
meta import DiskCovering.Geometry.UnitDiskVoronoi.Boundary
meta import DiskCovering.Geometry.UnitDiskVoronoi.Cells
meta import DiskCovering.Geometry.UnitDiskVoronoi.Circle
meta import DiskCovering.Geometry.UnitDiskVoronoi.Edges
meta import DiskCovering.Geometry.UnitDiskVoronoi.Euler
meta import DiskCovering.Geometry.UnitDiskVoronoi.Faces
meta import DiskCovering.Geometry.UnitDiskVoronoi.Graph
meta import DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
meta import DiskCovering.Geometry.UnitDiskVoronoi.OwnerIntervals
meta import DiskCovering.Geometry.UnitDiskVoronoi.Voronoi
meta import DiskCovering.Geometry.Wheel.PolarChordDistance
meta import DiskCovering.Geometry.Wheel.RelativeBoundaryAngle
meta import DiskCovering.Geometry.Wheel.TouchingTwoDiskArc
meta import DiskCovering.Geometry.Wheel.TwoDiskFiveCycle
meta import DiskCovering.Geometry.Wheel.UnitArcView
meta import DiskCovering.Geometry.Wheel.WheelTriangleGeometry
meta import DiskCovering.N20.Lower.Classification.ActualEntrance
meta import DiskCovering.N20.Lower.Classification.CentralSix
meta import DiskCovering.N20.Lower.Classification.RepeatGap

@[expose] public section

/-!
The actual eighteen F-capacity checkpoints and the G(0) bound.  Each strict
inequality is accepted by a pure rational Taylor check and proved to bound
the real inverse-trigonometric capacity on its correct radial branch.
Concavity and the geometric direction-cover inequality are separate inputs
to the later responsibility ledger.
-/

namespace DiskCovering.N20.Classification.CapacityPoints

open RationalTrig

noncomputable def F (U a : ℝ) : ℝ :=
  Real.arcsin (1/(RepeatGap.radialT U a-1))/Real.pi

noncomputable def G (U a : ℝ) : ℝ :=
  Real.arcsin (2/RepeatGap.radialT U a)/Real.pi

structure PointCertificate where
  argument : ℚ
  radial : ℚ
  upper : ℚ

def checkPoint (U : ℚ) (c : PointCertificate) : Bool :=
  decide (0 < U ∧ U < 1/3 ∧ 0 ≤ c.argument ∧ c.argument < 1/2 ∧
    (sinTurnBounds (c.argument/2)).2 < U ∧ 0 < c.upper ∧ c.upper < 1/2 ∧
    if c.argument = 0 then
      U/(1-2*U) < (sinTurnBounds (c.upper/2)).1
    else
      1-U < c.radial ∧ c.radial^2 < 1-U^2 ∧
      (cosTurnBounds (c.argument/2)).2 < (c.radial^2+1-U^2)/(2*c.radial) ∧
      U/(c.radial-U) < (sinTurnBounds (c.upper/2)).1)

def checkZeroG (U bound : ℚ) : Bool :=
  decide (0 < U ∧ U < 1/3 ∧ 0 < bound ∧ bound < 1/2 ∧
    2*U/(1-U) < (sinTurnBounds (bound/2)).1)

theorem sin_pi_enclosed (a : ℚ) (ha0 : 0 ≤ a) (ha1 : a ≤ 2) :
    ((sinTurnBounds (a/2)).1 : ℝ) ≤ Real.sin (Real.pi*(a : ℝ)) ∧
      Real.sin (Real.pi*(a : ℝ)) ≤ ((sinTurnBounds (a/2)).2 : ℝ) := by
  have h := sinTurn_enclosed (a/2) ⟨by linarith,by linarith⟩
  have he : 2*Real.pi*((a/2 : ℚ) : ℝ) = Real.pi*(a : ℝ) := by push_cast; ring
  rwa [he] at h

theorem cos_pi_enclosed (a : ℚ) (ha0 : 0 ≤ a) (ha1 : a ≤ 2) :
    ((cosTurnBounds (a/2)).1 : ℝ) ≤ Real.cos (Real.pi*(a : ℝ)) ∧
      Real.cos (Real.pi*(a : ℝ)) ≤ ((cosTurnBounds (a/2)).2 : ℝ) := by
  have h := cosTurn_enclosed (a/2) ⟨by linarith,by linarith⟩
  have he : 2*Real.pi*((a/2 : ℚ) : ℝ) = Real.pi*(a : ℝ) := by push_cast; ring
  rwa [he] at h

theorem physical_of_sin_lt {U a : ℝ} (_hU0 : 0 < U) (_hU1 : U ≤ 1)
    (ha0 : 0 ≤ a) (ha1 : a < 1/2) (hs : Real.sin (Real.pi*a) < U) :
    a ≤ Real.arcsin U/Real.pi := by
  have haPi0 : -(Real.pi/2) ≤ Real.pi*a := by nlinarith [Real.pi_pos]
  have haPi1 : Real.pi*a ≤ Real.pi/2 := by nlinarith [Real.pi_pos]
  have h := Real.arcsin_le_arcsin hs.le
  rw [Real.arcsin_sin haPi0 haPi1] at h
  apply (le_div_iff₀ Real.pi_pos).2
  simpa only [mul_comm] using h

/-- The cosine gate selects the inner root, with a strict rational radial
lower witness.  The outer quadratic root cannot satisfy these inequalities. -/
theorem radial_lower {U a v : ℝ} (hU0 : 0 < U) (hU : U < 1/3)
    (ha0 : 0 ≤ a) (ha1 : a < 1/2)
    (hs : Real.sin (Real.pi*a) < U)
    (hv0 : 1-U < v) (hv2 : v^2 < 1-U^2)
    (hc : Real.cos (Real.pi*a) < (v^2+1-U^2)/(2*v)) :
    v < U*RepeatGap.radialT U a := by
  have hv : 0 < v := by linarith
  have hsin0 : 0 ≤ Real.sin (Real.pi*a) :=
    Real.sin_nonneg_of_nonneg_of_le_pi
      (by positivity) (by nlinarith [Real.pi_pos])
  have hcos0 : 0 ≤ Real.cos (Real.pi*a) :=
    Real.cos_nonneg_of_mem_Icc
      ⟨by nlinarith [Real.pi_pos],by nlinarith [Real.pi_pos]⟩
  have hrad : 0 ≤ U^2-Real.sin (Real.pi*a)^2 := by nlinarith
  let q := Real.sqrt (U^2-Real.sin (Real.pi*a)^2)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q^2 = U^2-Real.sin (Real.pi*a)^2 := Real.sq_sqrt hrad
  have hcircle := Real.sin_sq_add_cos_sq (Real.pi*a)
  have hvcos : v < Real.cos (Real.pi*a) := by nlinarith
  have hscaled := (lt_div_iff₀ (show 0 < 2*v by positivity)).mp hc
  have hgap2 : q^2 < (Real.cos (Real.pi*a)-v)^2 := by nlinarith
  have hqgap : q < Real.cos (Real.pi*a)-v := by
    apply (sq_lt_sq₀ hq0 (sub_pos.mpr hvcos).le).mp
    exact hgap2
  have he : U*RepeatGap.radialT U a = Real.cos (Real.pi*a)-q := by
    dsimp [RepeatGap.radialT,q]
    field_simp [hU0.ne']
  rw [he]
  linarith

theorem F_lt_of_sin {U a bound : ℝ}
    (hU0 : 0 < U) (hU : U < 1/3)
    (ha0 : 0 ≤ a) (ha : a ≤ Real.arcsin U/Real.pi)
    (hb0 : 0 < bound) (hb1 : bound < 1/2)
    (hbound : 1/(RepeatGap.radialT U a-1) < Real.sin (Real.pi*bound)) :
    F U a < bound := by
  have hT := RepeatGap.radialT_gt_two hU0 hU ha0 ha
  have hd : 0 < RepeatGap.radialT U a-1 := by linarith
  have harg0 : 0 ≤ 1/(RepeatGap.radialT U a-1) := by positivity
  have harg1 : 1/(RepeatGap.radialT U a-1) ≤ 1 := by
    apply (div_le_iff₀ hd).2
    linarith
  have htheta : Real.pi*bound ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
    constructor <;> nlinarith [Real.pi_pos]
  have h := (Real.arcsin_lt_iff_lt_sin ⟨by linarith,harg1⟩ htheta).2 hbound
  exact (div_lt_iff₀ Real.pi_pos).2 (by simpa only [mul_comm] using h)

theorem radialT_zero (U : ℝ) (hU : 0 < U) :
    RepeatGap.radialT U 0 = (1-U)/U := by
  simp [RepeatGap.radialT, Real.sqrt_sq_eq_abs, abs_of_pos hU]

theorem point_sound {U : ℚ} {c : PointCertificate}
    (hc : checkPoint U c = true) :
    0 ≤ (c.argument : ℝ) ∧ (c.argument : ℝ) ≤ Real.arcsin (U : ℝ)/Real.pi ∧
      F U c.argument < (c.upper : ℝ) := by
  unfold checkPoint at hc
  obtain ⟨hU0,hU,ha0,ha1,hs,hb0,hb1,hbranch⟩ := of_decide_eq_true hc
  have hU0R : (0 : ℝ) < U := by exact_mod_cast hU0
  have hUR : (U : ℝ) < 1/3 := by
    have hcast := Rat.cast_lt (K := ℝ).mpr hU
    norm_num at hcast ⊢
    exact hcast
  have ha0R : (0 : ℝ) ≤ c.argument := by exact_mod_cast ha0
  have ha1R : (c.argument : ℝ) < 1/2 := by
    have hcast := Rat.cast_lt (K := ℝ).mpr ha1
    norm_num at hcast ⊢
    exact hcast
  have hb0R : (0 : ℝ) < c.upper := by exact_mod_cast hb0
  have hb1R : (c.upper : ℝ) < 1/2 := by
    have hcast := Rat.cast_lt (K := ℝ).mpr hb1
    norm_num at hcast ⊢
    exact hcast
  have hsR : Real.sin (Real.pi*(c.argument : ℝ)) < (U : ℝ) := by
    have htop : ((sinTurnBounds (c.argument/2)).2 : ℝ) < U := by exact_mod_cast hs
    exact (sin_pi_enclosed c.argument ha0 (by linarith)).2.trans_lt htop
  have hphysical := physical_of_sin_lt hU0R (by linarith : (U : ℝ) ≤ 1)
    ha0R ha1R hsR
  refine ⟨ha0R,hphysical,F_lt_of_sin hU0R hUR ha0R hphysical hb0R hb1R ?_⟩
  have hsinBound := (sin_pi_enclosed c.upper hb0.le (by linarith)).1
  by_cases ha : c.argument = 0
  · rw [ite_eq_left ha] at hbranch
    have hlow : (U : ℝ)/(1-2*(U : ℝ)) <
        ((sinTurnBounds (c.upper/2)).1 : ℝ) := by exact_mod_cast hbranch
    have hUone : (1 : ℝ)-2*(U : ℝ) ≠ 0 := by linarith
    have he : 1/(RepeatGap.radialT (U : ℝ) (c.argument : ℝ)-1) =
        (U : ℝ)/(1-2*(U : ℝ)) := by
      rw [ha, Rat.cast_zero, radialT_zero _ hU0R]
      field_simp [hU0R.ne',hUone]
      ring
    rw [he]
    exact hlow.trans_le hsinBound
  · rw [ite_eq_right ha] at hbranch
    obtain ⟨hv0,hv2,hcos,hquot⟩ := hbranch
    have hv0R : 1-(U : ℝ) < (c.radial : ℝ) := by exact_mod_cast hv0
    have hv2R : (c.radial : ℝ)^2 < 1-(U : ℝ)^2 := by exact_mod_cast hv2
    have hcosR : Real.cos (Real.pi*(c.argument : ℝ)) <
        ((c.radial : ℝ)^2+1-(U : ℝ)^2)/(2*(c.radial : ℝ)) := by
      have htop : ((cosTurnBounds (c.argument/2)).2 : ℝ) <
          ((c.radial : ℝ)^2+1-(U : ℝ)^2)/(2*(c.radial : ℝ)) := by
        exact_mod_cast hcos
      exact (cos_pi_enclosed c.argument ha0 (by linarith)).2.trans_lt htop
    have hrad := radial_lower hU0R hUR ha0R ha1R hsR hv0R hv2R hcosR
    have hden : 0 < (c.radial : ℝ)-(U : ℝ) := by linarith
    have hT := RepeatGap.radialT_gt_two hU0R hUR ha0R hphysical
    have hdenT : 0 < RepeatGap.radialT (U : ℝ) (c.argument : ℝ)-1 := by linarith
    have hquotR : (U : ℝ)/((c.radial : ℝ)-(U : ℝ)) <
        ((sinTurnBounds (c.upper/2)).1 : ℝ) := by exact_mod_cast hquot
    have hsmall : 1/(RepeatGap.radialT (U : ℝ) (c.argument : ℝ)-1) <
        (U : ℝ)/((c.radial : ℝ)-(U : ℝ)) := by
      apply (div_lt_div_iff₀ hdenT hden).2
      nlinarith only [hrad]
    exact hsmall.trans (hquotR.trans_le hsinBound)

theorem zeroG_sound {U bound : ℚ} (hc : checkZeroG U bound = true) :
    G U 0 < (bound : ℝ) := by
  unfold checkZeroG at hc
  obtain ⟨hU0,hU,hb0,hb1,hbound⟩ := of_decide_eq_true hc
  have hU0R : (0 : ℝ) < U := by exact_mod_cast hU0
  have hUR : (U : ℝ) < 1/3 := by
    have hcast := Rat.cast_lt (K := ℝ).mpr hU
    norm_num at hcast ⊢
    exact hcast
  have hb0R : (0 : ℝ) < bound := by exact_mod_cast hb0
  have hb1R : (bound : ℝ) < 1/2 := by
    have hcast := Rat.cast_lt (K := ℝ).mpr hb1
    norm_num at hcast ⊢
    exact hcast
  have hden : 0 < 1-(U : ℝ) := by linarith
  have harg : 2*(U : ℝ)/(1-(U : ℝ)) ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor
    · have hp : 0 ≤ 2*(U : ℝ)/(1-(U : ℝ)) := by positivity
      linarith
    · apply (div_le_iff₀ hden).2
      linarith
  have hlow : 2*(U : ℝ)/(1-(U : ℝ)) <
      ((sinTurnBounds (bound/2)).1 : ℝ) := by exact_mod_cast hbound
  have hs := hlow.trans_le (sin_pi_enclosed bound hb0.le (by linarith)).1
  have ht : Real.pi*(bound : ℝ) ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
    constructor <;> nlinarith [Real.pi_pos]
  have ha := (Real.arcsin_lt_iff_lt_sin harg ht).2 hs
  have he : 2/RepeatGap.radialT (U : ℝ) 0 = 2*(U : ℝ)/(1-(U : ℝ)) := by
    rw [radialT_zero _ hU0R]
    field_simp [hU0R.ne',hden.ne']
  unfold G
  rw [he]
  exact (div_lt_iff₀ Real.pi_pos).2 (by simpa only [mul_comm] using ha)

-- These are the complete eighteen capacity-input certificate rows.
def actual : List PointCertificate := [
  ⟨0,0,10063/50000⟩,
  ⟨396527/40000000,730462767121/1000000000000,50149/250000⟩,
  ⟨396527/30000000,14629799331/20000000000,100039/500000⟩,
  ⟨126957/5000000,737959026593/1000000000000,39377/200000⟩,
  ⟨126957/4000000,743141648433/1000000000000,97203/500000⟩,
  ⟨42319/1000000,188745546837/250000000000,188989/1000000⟩,
  ⟨2142613/50000000,377849120419/500000000000,188671/1000000⟩,
  ⟨376957/7500000,191757693291/250000000000,919/5000⟩,
  ⟨2142613/40000000,773020445581/1000000000000,181333/1000000⟩,
  ⟨376957/6250000,787464434623/1000000000000,35133/200000⟩,
  ⟨1296233/20000000,199786568761/250000000000,171349/1000000⟩,
  ⟨2380871/35000000,50549369999/62500000000,10497/62500⟩,
  ⟨2142613/30000000,820485350567/1000000000000,164019/1000000⟩,
  ⟨376957/5000000,167359143061/200000000000,2482/15625⟩,
  ⟨3888699/50000000,424243367821/500000000000,155347/1000000⟩,
  ⟨2380871/30000000,85739412527/100000000000,76393/500000⟩,
  ⟨1126957/14000000,54029604343/62500000000,150813/1000000⟩,
  ⟨1626957/20000000,108784642189/125000000000,29847/200000⟩
]

def gZeroUpper : ℚ := 1666/6250

def check : Bool := actual.all (checkPoint radiusUpperQ) &&
  checkZeroG radiusUpperQ gZeroUpper

theorem actual_check : check = true := by native_decide

theorem actual_sound (c : PointCertificate) (hc : c ∈ actual) :
    0 ≤ (c.argument : ℝ) ∧ (c.argument : ℝ) ≤ Real.arcsin radiusUpper/Real.pi ∧
      F radiusUpper c.argument < (c.upper : ℝ) :=
  point_sound (List.all_eq_true.mp (Bool.and_eq_true_iff.mp actual_check).1 c hc)

theorem actual_zeroG : G radiusUpper 0 < (gZeroUpper : ℝ) :=
  zeroG_sound (Bool.and_eq_true_iff.mp actual_check).2

end DiskCovering.N20.Classification.CapacityPoints
