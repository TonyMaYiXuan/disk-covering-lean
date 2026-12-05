module

public import DiskCovering.N20.Lower.Classification.NormalForms.RootedLineData
public import DiskCovering.N20.Lower.Classification.CapacityGeometry
public import DiskCovering.Geometry.Radial.RadialBoundaryRegularity

meta import DiskCovering.Basic
meta import DiskCovering.Energy.Graph.Force
meta import DiskCovering.Geometry.Wheel.DirectArcArea
meta import DiskCovering.Geometry.Wheel.TwoDiskArcCalculus
meta import DiskCovering.Geometry.Wheel.TwoDiskViewCalculus
meta import DiskCovering.Geometry.Wheel.WheelAnchor
meta import DiskCovering.Geometry.Wheel.WheelArcCalculus
meta import DiskCovering.Geometry.Wheel.WheelAreaCalculus
meta import DiskCovering.Geometry.Wheel.WheelPriceSupport
meta import DiskCovering.Geometry.Wheel.WheelScalarAlgebra
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.Exact.Certificate.FiniteTable
meta import DiskCovering.Exact.Interval.Interval
meta import DiskCovering.Exact.Interval.IntervalArithmetic
meta import DiskCovering.Exact.Interval.IntervalHorner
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
meta import DiskCovering.Geometry.Basic.TriangleCoverage
meta import DiskCovering.Geometry.Basic.VectorAngle
meta import DiskCovering.Geometry.CentralPatch.StarBoundaryCover
meta import DiskCovering.Geometry.Circle.CircleArcConvexity
meta import DiskCovering.Geometry.Circle.CircleCenterBranch
meta import DiskCovering.Geometry.Circle.CircleIntersection
meta import DiskCovering.Geometry.Circle.CircleSampleCount
meta import DiskCovering.Geometry.Circle.CircleTriangleSine
meta import DiskCovering.Geometry.Circle.CircularCap
meta import DiskCovering.Geometry.Circle.ClippedChord
meta import DiskCovering.Geometry.Circle.ThreeNeighborDisks
meta import DiskCovering.Geometry.FiniteComplex.FiniteConvexEuler
meta import DiskCovering.Geometry.FiniteComplex.FiniteConvexValuation
meta import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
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
meta import DiskCovering.Geometry.Radial.RadialProjectionNonexpansive
meta import DiskCovering.Geometry.Rod.Triangulation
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
meta import DiskCovering.N20.Lower.Classification.CapacityGeometry
meta import DiskCovering.N20.Lower.Classification.CapacityPoints
meta import DiskCovering.N20.Lower.Classification.CentralSix
meta import DiskCovering.N20.Lower.Classification.LiteralTransport
meta import DiskCovering.N20.Lower.Classification.NormalForms.OriginLens
meta import DiskCovering.N20.Lower.Classification.NormalForms.RootedLineData
meta import DiskCovering.N20.Lower.Classification.NormalForms.RootedLines
meta import DiskCovering.N20.Lower.Classification.RepeatGap
meta import DiskCovering.N20.Lower.Classification.SupportLines
meta import DiskCovering.N20.Lower.Classification.SupportedCycle.AngularStep
meta import DiskCovering.N20.Lower.Forest.ArcCaps
meta import DiskCovering.N20.Lower.Forest.Domain
meta import DiskCovering.N20.Lower.Forest.ForceBuilder
meta import DiskCovering.N20.Lower.Forest.ForceCertificate
meta import DiskCovering.N20.Lower.Forest.ForceSoundness
meta import DiskCovering.N20.Lower.Forest.Network
meta import DiskCovering.N20.Lower.Forest.RawData
meta import DiskCovering.N20.Lower.Forest.RawTreeAdapter
meta import DiskCovering.N20.Lower.Forest.Transport
meta import DiskCovering.N20.Lower.Forest.Tree
meta import DiskCovering.N20.Lower.Forest.WeightedForce

@[expose] public section

/-! Common-origin geometry for the annulus filter.  A RootArc names one
actual outer center and one actual face witness.  The root center is a
parameter shared by the entire family; it is never chosen separately for
different neighbors or for different supporting lines. -/

namespace DiskCovering.N20.Classification.NormalForms.RootedGeometry

open UnitDiskVoronoi RelativeBoundaryAngle PolarChordDistance VectorAngle
open RootedLines CapacityGeometry

noncomputable def arcCap : ℝ := (OriginLens.AO : ℝ)/OriginLens.D
noncomputable def coneCap : ℝ := (OriginLens.CO : ℝ)/OriginLens.D

def constantsCheck : Bool := decide (
  (RationalTrig.cosTurnBounds ((OriginLens.AO : ℚ)/(2*OriginLens.D))).2 <
    alphaArg radiusUpperQ (3*radiusUpperQ) ∧
  (RationalTrig.cosTurnBounds ((OriginLens.CO : ℚ)/(2*OriginLens.D))).2 <
    (1-8*radiusUpperQ^2)/(2*radiusUpperQ))

theorem constants_checked : constantsCheck = true := by native_decide

noncomputable section

private theorem distance_swap (p q : Point) : sqDist p q = sqDist q p := by
  unfold sqDist
  ring

theorem cap_constants : 0 < arcCap ∧ arcCap < 1/4 ∧
    0 < coneCap ∧ coneCap < 1/4 := by
  norm_num [arcCap,coneCap,OriginLens.AO,OriginLens.CO,OriginLens.D]

theorem alpha_top : alpha (3*U) ≤ Real.pi*arcCap := by
  have hc := constants_checked
  unfold constantsCheck at hc
  have h := (of_decide_eq_true hc).1
  have hc := (RationalTrig.cosTurn_enclosed
    ((OriginLens.AO : ℚ)/(2*OriginLens.D)) (by norm_num [OriginLens.AO,OriginLens.D])).2
  have he : 2*Real.pi*(((OriginLens.AO : ℚ)/(2*OriginLens.D) : ℚ) : ℝ) =
      Real.pi*arcCap := by norm_num [arcCap,OriginLens.D]; ring
  rw [he] at hc
  have hR : ((RationalTrig.cosTurnBounds
      ((OriginLens.AO : ℚ)/(2*OriginLens.D))).2 : ℝ) < alphaArg U (3*U) := by
    have hcast := Rat.cast_lt (K := ℝ).mpr h
    push_cast [alphaArg] at hcast
    exact hcast
  have hh := Real.arccos_le_arccos (hc.trans hR.le)
  rw [Real.arccos_cos (mul_nonneg Real.pi_pos.le cap_constants.1.le)
    (by nlinarith [Real.pi_pos,cap_constants.2.1])] at hh
  exact hh

theorem cone_top : Real.arccos ((1-8*U^2)/(2*U)) ≤ Real.pi*coneCap := by
  have hc := constants_checked
  unfold constantsCheck at hc
  have h := (of_decide_eq_true hc).2
  have hc := (RationalTrig.cosTurn_enclosed
    ((OriginLens.CO : ℚ)/(2*OriginLens.D)) (by norm_num [OriginLens.CO,OriginLens.D])).2
  have he : 2*Real.pi*(((OriginLens.CO : ℚ)/(2*OriginLens.D) : ℚ) : ℝ) =
      Real.pi*coneCap := by norm_num [coneCap,OriginLens.D]; ring
  rw [he] at hc
  have hR : ((RationalTrig.cosTurnBounds
      ((OriginLens.CO : ℚ)/(2*OriginLens.D))).2 : ℝ) < (1-8*U^2)/(2*U) := by
    have hcast := Rat.cast_lt (K := ℝ).mpr h
    push_cast at hcast
    exact hcast
  have hh := Real.arccos_le_arccos (hc.trans hR.le)
  rw [Real.arccos_cos (mul_nonneg Real.pi_pos.le cap_constants.2.2.1.le)
    (by nlinarith [Real.pi_pos,cap_constants.2.2.2])] at hh
  exact hh

private theorem cos_abs' (x : ℝ) : Real.cos |x| = Real.cos x := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg (lt_of_not_ge hx),Real.cos_neg]

theorem angle_of_polar {p q : Point} {a b : ℝ}
    (hp : p = polarPoint (length p) a) (hq : q = polarPoint (length q) b)
    (hp0 : 0 < length p) (hq0 : 0 < length q)
    (hangle : b-a ∈ Set.Icc (-Real.pi) Real.pi) :
    angle p q = |b-a| := by
  have hd : dot p q = length p*length q*Real.cos (b-a) := by
    calc
      _ = dot (polarPoint (length p) a) (polarPoint (length q) b) :=
        congrArg₂ dot hp hq
      _ = _ := dot_polarPoint _ _ _ _
  unfold angle
  rw [hd]
  have he : length p*length q*Real.cos (b-a)/(length p*length q) = Real.cos (b-a) := by
    field_simp [hp0.ne',hq0.ne']
  rw [he,← cos_abs']
  exact Real.arccos_cos (abs_nonneg _) (abs_le.mpr hangle)

/-- A center at distance at most R, whose radius-S disk contains a unit
point, obeys one radial visibility bound.  The product identity retains
the same physical center while replacing its radius by R. -/
theorem visibility_angle {p q : Point} {R S : ℝ}
    (hR : 0 < R) (_hS : 0 ≤ S) (hsmall : R^2+S^2 ≤ 1)
    (hp0 : 0 < length p) (hp : length p ≤ R) (hq : sqNorm q = 1)
    (hd : sqDist p q ≤ S^2) :
    angle q p ≤ Real.arccos ((1+R^2-S^2)/(2*R)) := by
  have hqL : length q = 1 := by unfold length; rw [hq]; norm_num
  have hid : sqDist p q = (length p)^2+1-2*length p*Real.cos (angle q p) := by
    rw [sqDist_eq,← length_sq p,hq,dot_comm p q,gram q p,hqL]
    ring
  have hprod : 0 ≤ (R-length p)*(1-S^2-R*length p) := by
    apply mul_nonneg (sub_nonneg.mpr hp)
    have hm := mul_le_mul_of_nonneg_left hp hR.le
    nlinarith
  have hdR := mul_le_mul_of_nonneg_left hd hR.le
  rw [hid] at hdR
  have hfloor : (1+R^2-S^2)/(2*R) ≤ Real.cos (angle q p) := by
    apply (div_le_iff₀ (by positivity : 0 < 2*R)).2
    by_contra! hnot
    have hm := mul_pos hp0 (sub_pos.mpr hnot)
    nlinarith
  have h := Real.arccos_le_arccos hfloor
  rw [Real.arccos_cos (angle_mem_Icc q p).1 (angle_mem_Icc q p).2] at h
  exact h

theorem endpoint_angle {b q : Point} (hb0 : 0 < length b) (hq : sqNorm q = 1)
    (hd : sqDist q b ≤ U^2) : angle b q ≤ alpha (length b) := by
  have hqL : length q = 1 := by unfold length; rw [hq]; norm_num
  have he : sqDist q b = 1+(length b)^2-2*length b*Real.cos (angle b q) := by
    rw [sqDist_eq,hq,← length_sq b,dot_comm q b,gram b q,hqL]
    ring
  have hc : alphaArg U (length b) ≤ Real.cos (angle b q) := by
    apply (div_le_iff₀ (by positivity : 0 < 2*length b)).2
    nlinarith only [he,hd]
  have h := Real.arccos_le_arccos hc
  rwa [Real.arccos_cos (angle_mem_Icc b q).1 (angle_mem_Icc b q).2] at h

theorem root_outer_angle {b c : Point}
    (hb : length b ∈ Set.Icc (1-U) (3*U))
    (hc0 : 0 < length c) (hc : length c ≤ U)
    (hd : sqDist b c ≤ (2*U)^2) :
    angle b c ≤ delta (length b) := by
  have hU0 := parameter_facts.1
  have hb0 := (radial_facts hb).1
  have hid : sqDist b c = (length b)^2+(length c)^2-
      2*length b*length c*Real.cos (angle b c) := by
    rw [sqDist_eq,← length_sq b,← length_sq c,gram b c]
    ring
  have hfar : 5*U^2 ≤ (length b)^2 := by
    have h := mul_nonneg (sub_nonneg.mpr hb.1)
      (show 0 ≤ length b+(1-U) by linarith [parameter_facts.2.1])
    nlinarith [parameter_facts.2.2.2]
  have hprod : 0 ≤ (U-length c)*((length b)^2-4*U^2-U*length c) := by
    apply mul_nonneg (sub_nonneg.mpr hc)
    have hm := mul_le_mul_of_nonneg_left hc hU0.le
    nlinarith
  have hdU := mul_le_mul_of_nonneg_left hd hU0.le
  rw [hid] at hdU
  have hfloor : deltaArg U (length b) ≤ Real.cos (angle b c) := by
    apply (div_le_iff₀ (by positivity : 0 < 2*U*length b)).2
    by_contra! hnot
    have hm := mul_pos hc0 (sub_pos.mpr hnot)
    nlinarith
  have h := Real.arccos_le_arccos hfloor
  rwa [Real.arccos_cos (angle_mem_Icc b c).1 (angle_mem_Icc b c).2] at h

structure RootArc (c : Point) (ρ : ℝ) where
  outer : Point
  witness : Point
  lo : ℝ
  hi : ℝ
  ordered : lo ≤ hi
  short : hi-lo ≤ arcUpper
  root_rod : sqDist witness c ≤ ρ^2
  outer_rod : sqDist witness outer ≤ ρ^2
  left_rod : sqDist (boundaryPoint lo) outer ≤ ρ^2
  right_rod : sqDist (boundaryPoint hi) outer ≤ ρ^2

namespace RootArc

variable {c : Point} {ρ : ℝ} (a : RootArc c ρ)

/-- Bind an annulus neighbor to one literal face of the actual network.
The left endpoint is the preceding switch and the right endpoint is the
current switch; both rods therefore end at the same outer owner. -/
def ofRealization {B F : ℕ} (G : LiteralTransport.Network 20 B F) {ρ : ℝ}
    (x : LiteralTransport.Realization G ρ) (root : Fin 20) (o : Fin B)
    (f : Fin F) (rootSlot outerSlot : Fin 3)
    (hroot : G.face f rootSlot = root) (houter : G.face f outerSlot = G.owner o)
    (lo hi : ℝ) (hlo : x.anchor ((finRotate B).symm o) = boundaryPoint lo)
    (hhi : x.anchor o = boundaryPoint hi)
    (hord : lo ≤ hi) (hshort : hi-lo ≤ arcUpper) : RootArc (x.center root) ρ where
  outer := x.center (G.owner o)
  witness := x.witness f
  lo := lo
  hi := hi
  ordered := hord
  short := hshort
  root_rod := by simpa only [hroot] using x.face_rod f rootSlot
  outer_rod := by simpa only [houter] using x.face_rod f outerSlot
  left_rod := by simpa only [hlo,Equiv.apply_symm_apply] using x.right_rod ((finRotate B).symm o)
  right_rod := by simpa only [hhi] using x.left_rod o

theorem outer_root_distance (hρ : 0 ≤ ρ) (hρU : ρ ≤ U) :
    sqDist a.outer c ≤ (2*U)^2 := by
  have ho : sqDist a.outer a.witness ≤ ρ^2 := by
    rw [distance_swap]; exact a.outer_rod
  have hc : sqDist c a.witness ≤ ρ^2 := by
    rw [distance_swap]; exact a.root_rod
  have h := TwoDiskFiveCycle.same_disk_sqDist_le ho hc
  have hs : ρ^2 ≤ U^2 := by nlinarith [parameter_facts.1]
  nlinarith

theorem radial (hρ : 0 ≤ ρ) (hρU : ρ ≤ U) (hc : length c ≤ ρ) :
    length a.outer ∈ Set.Icc (1-U) (3*U) := by
  have hU0 := parameter_facts.1
  have hleft : sqDist (boundaryPoint a.lo) a.outer ≤ U^2 := by
    nlinarith [a.left_rod]
  have hboundary : length (boundaryPoint a.lo) = 1 := by
    unfold length
    rw [boundaryPoint_sqNorm]
    norm_num
  have hlo := length_le_add_of_sqDist hU0.le hleft
  rw [hboundary] at hlo
  have hhi := length_le_add_of_sqDist (by positivity : 0 ≤ 2*U)
    (a.outer_root_distance hρ hρU)
  exact ⟨by linarith,by linarith⟩

include a in
theorem root_pos (hρ : 0 ≤ ρ) (hρU : ρ ≤ U) (hc : length c ≤ ρ) :
    0 < length c := by
  have hb := a.radial hρ hρU hc
  have h := length_le_add_of_sqDist (by linarith [parameter_facts.1] : 0 ≤ 2*U)
    (a.outer_root_distance hρ hρU)
  linarith [parameter_facts.2.1,hb.1]

theorem root_endpoint_distance (hρ : 0 ≤ ρ) (hρU : ρ ≤ U)
    (θ : ℝ) (hθ : θ=a.lo ∨ θ=a.hi) : sqDist c (boundaryPoint θ) ≤ (3*U)^2 := by
  have hU0 := parameter_facts.1
  have hbc : length (vsub c a.outer) ≤ 2*U := by
    rw [Forest.point_distance_comm]
    exact length_le_of_sq_le (by positivity) (a.outer_root_distance hρ hρU)
  have hqo : length (vsub (boundaryPoint θ) a.outer) ≤ U := by
    apply length_le_of_sq_le hU0.le
    change sqDist (boundaryPoint θ) a.outer ≤ U^2
    rcases hθ with rfl | rfl <;> nlinarith [a.left_rod,a.right_rod]
  have ht := Forest.point_distance_triangle c a.outer (boundaryPoint θ)
  rw [Forest.point_distance_comm a.outer (boundaryPoint θ)] at ht
  have hlen : length (vsub c (boundaryPoint θ)) ≤ 3*U := by linarith
  have hn := length_nonneg (vsub c (boundaryPoint θ))
  have hs := length_sq (vsub c (boundaryPoint θ))
  change length (vsub c (boundaryPoint θ))^2 = sqDist c (boundaryPoint θ) at hs
  nlinarith

private theorem outer_projection (hρ : 0 ≤ ρ) (hρU : ρ ≤ U) :
    0 < dot (unitPoint (2*Real.pi*a.lo)) a.outer := by
  apply projection_pos_of_close (r := U/2) (by linarith [parameter_facts.1])
    (by linarith [parameter_facts.2.1])
  have he : unitPoint (2*Real.pi*a.lo) = boundaryPoint a.lo := by
    simp [unitPoint,polarPoint,boundaryPoint]
  rw [he]
  have hswap : sqDist a.outer (boundaryPoint a.lo) = sqDist (boundaryPoint a.lo) a.outer := by
    unfold sqDist; ring
  rw [hswap]
  nlinarith [a.left_rod]

def outerPhase : ℝ := angleLift a.outer (2*Real.pi*a.lo)
def rootPhase : ℝ := angleLift c a.outerPhase

theorem outer_represents (hρ : 0 ≤ ρ) (hρU : ρ ≤ U) :
    a.outer = polarPoint (length a.outer) a.outerPhase :=
  angleLift_represents (a.outer_projection hρ hρU)

theorem root_projection (hρ : 0 ≤ ρ) (hρU : ρ ≤ U) (hc : length c ≤ ρ) :
    0 < dot (unitPoint a.outerPhase) c := by
  have hb := a.radial hρ hρU hc
  have hb0 := (radial_facts hb).1
  have hd := a.outer_root_distance hρ hρU
  have hdot : 0 < dot a.outer c := by
    rw [sqDist_eq,← length_sq a.outer,← length_sq c] at hd
    have hfar : 4*U^2 < (length a.outer)^2 := by
      have hm := mul_nonneg (sub_nonneg.mpr hb.1)
        (show 0 ≤ length a.outer+(1-U) by linarith [parameter_facts.2.1])
      nlinarith [parameter_facts.2.1,sq_nonneg U]
    nlinarith [sq_nonneg (length c)]
  have he : dot a.outer c = length a.outer*dot (unitPoint a.outerPhase) c := by
    conv_lhs => rw [a.outer_represents hρ hρU]
    unfold dot unitPoint polarPoint
    ring
  rw [he] at hdot
  exact pos_of_mul_pos_right hdot hb0.le

theorem root_represents (hρ : 0 ≤ ρ) (hρU : ρ ≤ U) (hc : length c ≤ ρ) :
    c = polarPoint (length c) a.rootPhase :=
  angleLift_represents (a.root_projection hρ hρU hc)

/-- Both endpoints use one lift of the outer center; the actual short-arc
bound keeps the right endpoint inside the principal angular interval. -/
theorem endpoint_phase (hρ : 0 ≤ ρ) (hρU : ρ ≤ U) (hc : length c ≤ ρ) :
    |2*Real.pi*a.lo-a.outerPhase| ≤ alpha (length a.outer) ∧
    |2*Real.pi*a.hi-a.outerPhase| ≤ alpha (length a.outer) := by
  have hb := a.radial hρ hρU hc
  have hb0 := (radial_facts hb).1
  have hmem := angleLift_mem a.outer (2*Real.pi*a.lo)
  have hshort : 2*Real.pi*(a.hi-a.lo) ≤ Real.pi/2 := by
    have hA : arcUpper < 1/4 := by norm_num [arcUpper,arcUpperQ]
    nlinarith [a.short,Real.pi_pos]
  have hq (θ : ℝ) : boundaryPoint θ = polarPoint (length (boundaryPoint θ)) (2*Real.pi*θ) := by
    have hl : length (boundaryPoint θ) = 1 := by unfold length; rw [boundaryPoint_sqNorm]; norm_num
    rw [hl]
    simp [boundaryPoint,polarPoint]
  have hq0 (θ : ℝ) : 0 < length (boundaryPoint θ) := by
    unfold length
    rw [boundaryPoint_sqNorm]
    norm_num
  have hangle (θ : ℝ) (hθ : θ=a.lo ∨ θ=a.hi) :
      2*Real.pi*θ-a.outerPhase ∈ Set.Icc (-Real.pi) Real.pi := by
    dsimp [outerPhase]
    rcases hθ with rfl | rfl <;>
      constructor <;> nlinarith [hmem.1,hmem.2,Real.pi_pos,a.ordered]
  have he (θ : ℝ) (hθ : θ=a.lo ∨ θ=a.hi) :
      angle a.outer (boundaryPoint θ) = |2*Real.pi*θ-a.outerPhase| :=
    angle_of_polar (a.outer_represents hρ hρU) (hq θ) hb0 (hq0 θ) (hangle θ hθ)
  constructor
  · rw [← he a.lo (Or.inl rfl)]
    exact endpoint_angle hb0 (boundaryPoint_sqNorm _) (by nlinarith [a.left_rod])
  · rw [← he a.hi (Or.inr rfl)]
    exact endpoint_angle hb0 (boundaryPoint_sqNorm _) (by nlinarith [a.right_rod])

theorem center_phase (hρ : 0 ≤ ρ) (hρU : ρ ≤ U) (hc : length c ≤ ρ) :
    |a.outerPhase-a.rootPhase| ≤ delta (length a.outer) := by
  have hb := a.radial hρ hρU hc
  have hm := angleLift_mem c a.outerPhase
  have he := angle_of_polar (a.outer_represents hρ hρU) (a.root_represents hρ hρU hc)
    (radial_facts hb).1 (a.root_pos hρ hρU hc)
    (show a.rootPhase-a.outerPhase ∈ Set.Icc (-Real.pi) Real.pi by
      constructor <;> dsimp [rootPhase] <;> linarith [hm.1,hm.2,Real.pi_pos])
  rw [abs_sub_comm a.outerPhase a.rootPhase,← he]
  exact root_outer_angle hb (a.root_pos hρ hρU hc) (hc.trans hρU)
    (a.outer_root_distance hρ hρU)

theorem arc_bound (hρ : 0 ≤ ρ) (hρU : ρ ≤ U) (hc : length c ≤ ρ) :
    a.hi-a.lo ≤ arcCap := by
  obtain ⟨hl,hh⟩ := a.endpoint_phase hρ hρU hc
  have hb := a.radial hρ hρU hc
  have hupper := (alpha_monotone hb ⟨hb.1.trans hb.2,le_rfl⟩ hb.2).trans alpha_top
  have hL := (abs_le.mp hl).1
  have hH := (abs_le.mp hh).2
  nlinarith [Real.pi_pos]

/-- The midpoint inequality keeps the SAME root phase for both endpoints.
It is stronger than a pair of independent endpoint angle estimates. -/
theorem midpoint_line (hρ : 0 ≤ ρ) (hρU : ρ ≤ U) (hc : length c ≤ ρ)
    (line : RootedLines.Certificate) (hline : RootedLines.check line = true) :
    2*|(a.lo+a.hi)/2-a.rootPhase/(2*Real.pi)|+
      ((line.slope : ℝ)+1)*(a.hi-a.lo) ≤ line.price := by
  have hQ : 0 ≤ (line.slope : ℝ) := by
    have hcLine := hline
    unfold RootedLines.check at hcLine
    have h := (of_decide_eq_true hcLine).1
    exact_mod_cast h
  have hb := a.radial hρ hρU hc
  have hweighted := RootedLines.check_sound line hline (length a.outer) hb
  obtain ⟨hl,hh⟩ := a.endpoint_phase hρ hρU hc
  have hcphase := a.center_phase hρ hρU hc
  let mid := Real.pi*(a.lo+a.hi)
  let half := Real.pi*(a.hi-a.lo)
  have hhalf0 : 0 ≤ half := mul_nonneg Real.pi_pos.le (sub_nonneg.mpr a.ordered)
  have hmid : |mid-a.outerPhase|+half ≤ alpha (length a.outer) := by
    have hL := (abs_le.mp hl).1
    have hH := (abs_le.mp hh).2
    by_cases hm : 0 ≤ mid-a.outerPhase
    · rw [abs_of_nonneg hm]
      dsimp [mid,half] at *
      linarith
    · rw [abs_of_neg (lt_of_not_ge hm)]
      dsimp [mid,half] at *
      linarith
  have hroot := abs_sub_le mid a.outerPhase a.rootPhase
  have hma : |mid-a.rootPhase|+half ≤ alpha (length a.outer)+delta (length a.outer) := by
    linarith
  have hhalf : half ≤ alpha (length a.outer) := by linarith [abs_nonneg (mid-a.outerPhase)]
  have hQhalf := mul_le_mul_of_nonneg_left hhalf hQ
  have hmain : |mid-a.rootPhase|+((line.slope : ℝ)+1)*half ≤ Real.pi*line.price := by
    unfold RootedLines.weighted at hweighted
    nlinarith
  have he : mid-a.rootPhase = (2*Real.pi)*((a.lo+a.hi)/2-a.rootPhase/(2*Real.pi)) := by
    dsimp [mid]
    field_simp [Real.pi_pos.ne']
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)] at hmain
  dsimp [half] at hmain
  nlinarith [Real.pi_pos]

theorem endpoint_cone (hρ : 0 ≤ ρ) (hρU : ρ ≤ U) (hc : length c ≤ ρ)
    (θ : ℝ) (hθ : θ=a.lo ∨ θ=a.hi) :
    2*|θ-a.rootPhase/(2*Real.pi)| ≤ coneCap := by
  have hb := a.radial hρ hρU hc
  have hbTop := (alpha_monotone hb ⟨hb.1.trans hb.2,le_rfl⟩ hb.2).trans alpha_top
  have hphase : |2*Real.pi*θ-a.outerPhase| ≤ Real.pi*arcCap := by
    rcases hθ with rfl | rfl
    · exact (a.endpoint_phase hρ hρU hc).1.trans hbTop
    · exact (a.endpoint_phase hρ hρU hc).2.trans hbTop
  have hm := angleLift_mem c a.outerPhase
  have hcenter : |a.outerPhase-a.rootPhase| ≤ Real.pi/2 := by
    rw [abs_sub_comm]
    exact abs_le.mpr hm
  have htriangle := abs_sub_le (2*Real.pi*θ) a.outerPhase a.rootPhase
  have hprincipal : 2*Real.pi*θ-a.rootPhase ∈ Set.Icc (-Real.pi) Real.pi := by
    apply abs_le.mp
    nlinarith [Real.pi_pos,cap_constants.2.1]
  have hqL : length (boundaryPoint θ) = 1 := by
    unfold length; rw [boundaryPoint_sqNorm]; norm_num
  have hrepQ : boundaryPoint θ = polarPoint (length (boundaryPoint θ)) (2*Real.pi*θ) := by
    rw [hqL]
    simp [boundaryPoint,polarPoint]
  have he := angle_of_polar (a.root_represents hρ hρU hc) hrepQ
    (a.root_pos hρ hρU hc) (by rw [hqL]; norm_num) hprincipal
  have hvis := visibility_angle (R := U) (S := 3*U) parameter_facts.1
    (by linarith [parameter_facts.1]) (by nlinarith [parameter_facts.2.2.1])
    (a.root_pos hρ hρU hc) (hc.trans hρU) (boundaryPoint_sqNorm θ)
    (a.root_endpoint_distance hρ hρU θ hθ)
  have harg : (1+U^2-(3*U)^2)/(2*U) = (1-8*U^2)/(2*U) := by ring
  rw [harg,angle_symm,he] at hvis
  have hbound := hvis.trans cone_top
  have hidentity : 2*Real.pi*θ-a.rootPhase =
      (2*Real.pi)*(θ-a.rootPhase/(2*Real.pi)) := by
    field_simp [Real.pi_pos.ne']
  rw [hidentity,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)] at hbound
  nlinarith [Real.pi_pos]

theorem endpoint_line (hρ : 0 ≤ ρ) (hρU : ρ ≤ U) (hc : length c ≤ ρ)
    (line : RootedLines.Certificate) (hline : RootedLines.check line = true)
    (θ : ℝ) (hθ : θ=a.lo ∨ θ=a.hi) :
    2*|θ-a.rootPhase/(2*Real.pi)|+(line.slope : ℝ)*(a.hi-a.lo) ≤ line.price := by
  have hm := a.midpoint_line hρ hρU hc line hline
  let mid := (a.lo+a.hi)/2
  have hdist : |θ-mid| = (a.hi-a.lo)/2 := by
    rcases hθ with rfl | rfl
    · rw [abs_of_nonpos (by dsimp [mid]; linarith [a.ordered])]
      dsimp [mid]; ring
    · rw [abs_of_nonneg (by dsimp [mid]; linarith [a.ordered])]
      dsimp [mid]; ring
  have h := abs_sub_le θ mid (a.rootPhase/(2*Real.pi))
  rw [hdist] at h
  dsimp [mid] at h
  linarith

end RootArc

private theorem same_polar_direction {c : Point} {a b : ℝ}
    (hc : 0 < length c)
    (ha : c = polarPoint (length c) a) (hb : c = polarPoint (length c) b) :
    unitPoint a = unitPoint b := by
  have he := ha.symm.trans hb
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  change length c*Real.cos a = length c*Real.cos b at hx
  change length c*Real.sin a = length c*Real.sin b at hy
  have hcos := mul_left_cancel₀ hc.ne' hx
  have hsin := mul_left_cancel₀ hc.ne' hy
  ext <;> simp [unitPoint,polarPoint,hcos,hsin]

/-- One phase for the entire family, with explicit integral turn shifts.
Every midpoint and endpoint inequality below uses this same ζ.  The integer
shifts are forced by equality of the represented physical root center. -/
theorem common_phase {ι : Type*} [Nonempty ι] {c : Point} {ρ : ℝ}
    (arcs : ι → RootArc c ρ) (hρ : 0 ≤ ρ) (hρU : ρ ≤ U) (hc : length c ≤ ρ) :
    ∃ ζ : ℝ, ∃ shift : ι → ℤ,
      c = polarPoint (length c) (2*Real.pi*ζ) ∧
      ∀ i,
        (arcs i).hi-(arcs i).lo ≤ arcCap ∧
        2*|((arcs i).lo-(shift i : ℝ))-ζ| ≤ coneCap ∧
        2*|((arcs i).hi-(shift i : ℝ))-ζ| ≤ coneCap ∧
        ∀ line : RootedLines.Certificate, RootedLines.check line = true →
          2*|(((arcs i).lo-(shift i : ℝ))+((arcs i).hi-(shift i : ℝ)))/2-ζ|+
            ((line.slope : ℝ)+1)*((arcs i).hi-(arcs i).lo) ≤ line.price := by
  classical
  let base : ι := Classical.choice inferInstance
  let ζ := (arcs base).rootPhase/(2*Real.pi)
  have hc0 := (arcs base).root_pos hρ hρU hc
  have hshift : ∀ i, ∃ k : ℤ,
      (arcs i).rootPhase/(2*Real.pi)-ζ = (k : ℝ) := by
    intro i
    have he := same_polar_direction hc0 ((arcs i).root_represents hρ hρU hc)
      ((arcs base).root_represents hρ hρU hc)
    rw [CircleArcConvexity.unitPoint_eq_boundaryPoint,
      CircleArcConvexity.unitPoint_eq_boundaryPoint] at he
    exact UnitDiskVoronoi.RadialBoundaryRegularity.boundaryPoint_eq_implies_int_turn he
  choose shift hshift using hshift
  refine ⟨ζ,shift,?_,?_⟩
  · have he : 2*Real.pi*ζ = (arcs base).rootPhase := by
      dsimp [ζ]
      field_simp [Real.pi_pos.ne']
    rw [he]
    exact (arcs base).root_represents hρ hρU hc
  · intro i
    have hlo := (arcs i).endpoint_cone hρ hρU hc (arcs i).lo (Or.inl rfl)
    have hhi := (arcs i).endpoint_cone hρ hρU hc (arcs i).hi (Or.inr rfl)
    have hleft : (arcs i).lo-(arcs i).rootPhase/(2*Real.pi) =
        ((arcs i).lo-(shift i : ℝ))-ζ := by linarith [hshift i]
    have hright : (arcs i).hi-(arcs i).rootPhase/(2*Real.pi) =
        ((arcs i).hi-(shift i : ℝ))-ζ := by linarith [hshift i]
    rw [hleft] at hlo
    rw [hright] at hhi
    refine ⟨(arcs i).arc_bound hρ hρU hc,hlo,hhi,?_⟩
    intro line hline
    have hmid := (arcs i).midpoint_line hρ hρU hc line hline
    have harg : ((arcs i).lo+(arcs i).hi)/2-(arcs i).rootPhase/(2*Real.pi) =
        (((arcs i).lo-(shift i : ℝ))+((arcs i).hi-(shift i : ℝ)))/2-ζ := by
      linarith [hshift i]
    rwa [harg] at hmid

theorem common_phase_four_point {a b c d ζ P Q P' Q' : ℝ}
    (_hab : a ≤ b) (_hcd : c ≤ d)
    (hfirst : 2*|(a+b)/2-ζ|+(Q+1)*(b-a) ≤ P)
    (hsecond : 2*|(c+d)/2-ζ|+(Q'+1)*(d-c) ≤ P') :
    Q*(b-a)+Q'*(d-c)+2*(d-a) ≤ P+P' := by
  have hleft := neg_abs_le ((a+b)/2-ζ)
  have hright := le_abs_self ((c+d)/2-ζ)
  linarith

theorem midpoint_of_endpoint_cones {a b ζ C : ℝ} (_hab : a ≤ b)
    (ha : 2*|a-ζ| ≤ C) (hb : 2*|b-ζ| ≤ C) :
    2*|(a+b)/2-ζ|+(b-a) ≤ C := by
  have hl := neg_abs_le (a-ζ)
  have hh := le_abs_self (b-ζ)
  by_cases hm : 0 ≤ (a+b)/2-ζ
  · rw [abs_of_nonneg hm]
    linarith
  · rw [abs_of_neg (lt_of_not_ge hm)]
    linarith

end
end DiskCovering.N20.Classification.NormalForms.RootedGeometry
