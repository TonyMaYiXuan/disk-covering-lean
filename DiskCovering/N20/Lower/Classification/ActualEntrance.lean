module

public import DiskCovering.N20.Lower.Classification.CentralSix
public import DiskCovering.Geometry.Basic.PreparedCover
public import DiskCovering.Geometry.Radial.RadialArcCapacity
public import DiskCovering.Geometry.Radial.RadialCycleNeighbors
public import DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
public import DiskCovering.Geometry.Basic.Rotation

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
meta import DiskCovering.N20.Lower.Classification.CentralSix

@[expose] public section

/-!
The proved part of the real N20 classification entrance.  The output comes
from an arbitrary strict covering, not from a discrete graph record.  It has
between 12 and 14 actual boundary owners, at least six actual interior sites,
and the original budget m ≤ 20.  Establishing m=20 and a supported core of one
of the five prescribed shapes remains a separate, explicitly named task.
-/

namespace DiskCovering.N20.Classification

open UnitDiskVoronoi
open UnitDiskVoronoi.RadialBoundaryCycle
open UnitDiskVoronoi.RadialArcCapacity
open TwoLayerBoundaryCount

def radiusUpperQ : ℚ := 27084817843999/10^14
def arcUpperQ : ℚ := 873043/10^7
def fourRodUpperQ : ℚ := 1822179/10^7
def sixRodUpperQ : ℚ := 3019184/10^7

def angleChecks : Bool :=
  (RationalTrig.checkSinTurn (arcUpperQ/2) (2708486/10^7) (2708487/10^7) &&
  RationalTrig.checkSinTurn (fourRodUpperQ/2) (5416967/10^7) (5416969/10^7)) &&
  RationalTrig.checkSinTurn (sixRodUpperQ/2) (8125447/10^7) (8125449/10^7)

theorem actual_angleChecks : angleChecks = true := by native_decide

noncomputable section

def radiusUpper : ℝ := (radiusUpperQ : ℝ)
def arcUpper : ℝ := (arcUpperQ : ℝ)

theorem radiusUpper_pos : 0 < radiusUpper := by
  norm_num [radiusUpper,radiusUpperQ]

theorem radiusUpper_lt_third : radiusUpper < 1/3 := by
  norm_num [radiusUpper,radiusUpperQ]

theorem radiusUpper_lt_half : radiusUpper < 1/2 := by
  norm_num [radiusUpper,radiusUpperQ]

theorem eleven_arcUpper_lt_one : 11*arcUpper < 1 := by
  norm_num [arcUpper,arcUpperQ]

theorem sin_arcUpper_gt_radiusUpper : radiusUpper < Real.sin (Real.pi*arcUpper) := by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp actual_angleChecks).1).1
  have hs := (RationalTrig.sinTurnBounds_sound
    (arcUpperQ/2) (2708486/10^7) (2708487/10^7) h).1
  have hlow : radiusUpper < (1354243/5000000 : ℝ) := by
    norm_num [radiusUpper,radiusUpperQ]
  have harg : (2*Real.pi*((arcUpperQ/2 : ℚ) : ℝ)) = Real.pi*arcUpper := by
    simp [arcUpper]
    ring
  rw [harg] at hs
  norm_num at hs
  exact hlow.trans_le hs

/-- This bound uses the same real radius and applies on the entire arc
domain; the rational sine enclosure is only an outward bound. -/
theorem arcsin_le_pi_mul_arcUpper {r : ℝ} (hr0 : 0 ≤ r) (hrU : r < radiusUpper) :
    Real.arcsin r ≤ Real.pi*arcUpper := by
  have hr1 : r ≤ 1 := by linarith [radiusUpper_lt_half]
  have hA0 : 0 ≤ arcUpper := by norm_num [arcUpper,arcUpperQ]
  have hAhalf : arcUpper ≤ 1/2 := by norm_num [arcUpper,arcUpperQ]
  have harg : Real.pi*arcUpper ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
    constructor <;> nlinarith [Real.pi_pos]
  apply (Real.arcsin_le_iff_le_sin ⟨by linarith,hr1⟩ harg).2
  exact (hrU.trans sin_arcUpper_gt_radiusUpper).le

/-- A count bound for the actual interior Voronoi labels of any covering.
The central disk has radius 1−2U, so its margin is strict whenever r<U.
Its centers are a bijective restriction of the original interior centers. -/
theorem interior_count_ge_six {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (hc : covers n c r) (hrU : r < radiusUpper) :
    6 ≤ (interiorSites c).card := by
  let L := 1-2*radiusUpper
  have hL0 : 0 < L := by dsimp [L]; linarith [radiusUpper_lt_half]
  have hL1 : L ≤ 1 := by dsimp [L]; linarith [radiusUpper_pos]
  have hmargin : L+2*r < 1 := by dsimp [L]; linarith
  have hcentral := central_cover hc hL0 hL1 hmargin
  apply CentralSix.six_le_of_cover hcentral
  apply (div_le_iff₀ hL0).2
  have hUscaled : radiusUpper < CentralSix.sigma*L := by
    norm_num [radiusUpper,radiusUpperQ,CentralSix.sigma,CentralSix.sigmaQ,L]
  exact (hrU.trans hUscaled).le

theorem boundary_add_six_le {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (hc : covers n c r) (hrU : r < radiusUpper) :
    (unitBoundaryCells c).card+6 ≤ n := by
  have hi := interior_count_ge_six hc hrU
  have hsum := boundary_card_add_interior_card c
  omega

theorem boundaryCycle_count_ge_twelve {n : ℕ} {r : ℝ}
    (C : PreparedRadialCover n r) (cycle : BoundaryCycle C.center)
    (hrU : r < radiusUpper) : 12 ≤ cycle.count := by
  have hrhalf : r < 1/2 := hrU.trans radiusUpper_lt_half
  have hasin := arcsin_le_pi_mul_arcUpper C.cover.1 hrU
  have hbudget : (11 : ℝ)*Real.arcsin r < Real.pi := by
    have hm := mul_le_mul_of_nonneg_left hasin (by norm_num : (0 : ℝ) ≤ 11)
    have hs := mul_lt_mul_of_pos_left eleven_arcUpper_lt_one Real.pi_pos
    nlinarith [Real.pi_pos]
  have h := boundary_count_gt cycle C.normalizedCover hrhalf 11 hbudget
  omega

/-- Continuous data produced by the proved entrance, separate from all
finite certificates and from any proposed 36-core record. -/
structure Data (ceiling : ℝ) where
  workingRadius : ℝ
  workingRadius_pos : 0 < workingRadius
  below_ceiling : workingRadius < ceiling
  prepared : PreparedRadialCover 20 workingRadius
  cycle : BoundaryCycle prepared.center
  owners_lower : 12 ≤ cycle.count
  owners_upper : cycle.count ≤ 14
  interior_lower : 6 ≤ (interiorSites prepared.center).card

/-- No padding, extra symmetry, or prescribed graph is used. -/
theorem from_cover {c : Fin 20 → Point} {r R : ℝ}
    (hc : covers 20 c r) (hrR : r < R) (hRU : R ≤ radiusUpper) :
    ∃ D : Data R, r < D.workingRadius := by
  have hR1 : R < 1 := by linarith [radiusUpper_lt_half]
  obtain ⟨ρ,hrρ,hρR,⟨C⟩⟩ := prepare_strict_radial_cover hc hrR hR1
  have hρU : ρ < radiusUpper := hρR.trans_le hRU
  have hρhalf : ρ < 1/2 := hρU.trans radiusUpper_lt_half
  let cycle := C.boundaryCycle hρhalf
  have hBmin : 12 ≤ cycle.count := boundaryCycle_count_ge_twelve C cycle hρU
  have hImin := interior_count_ge_six C.cover hρU
  have hBmax : cycle.count ≤ 14 := by
    have hsum := boundary_card_add_interior_card C.center
    rw [← cycle.count_eq_boundary_card] at hsum
    have hm := C.within_budget
    omega
  exact ⟨⟨ρ,hc.1.trans_lt hrρ,hρR,C,cycle,hBmin,hBmax,hImin⟩,hrρ⟩

namespace Data

variable {R : ℝ} (D : Data R)

theorem actual_count_bounds : 18 ≤ D.prepared.m ∧ D.prepared.m ≤ 20 := by
  have hsum := boundary_card_add_interior_card D.prepared.center
  rw [← D.cycle.count_eq_boundary_card] at hsum
  exact ⟨by have := D.owners_lower; have := D.interior_lower; omega,
    D.prepared.within_budget⟩

theorem owner_count_cases : D.cycle.count = 12 ∨ D.cycle.count = 13 ∨
    D.cycle.count = 14 := by
  have := D.owners_lower
  have := D.owners_upper
  omega

/-- All genuine inner labels, without a proposed inner cycle, have degree≥4. -/
theorem inner_degree {i : Fin D.prepared.m}
    (hi : i ∉ unitBoundaryCells D.prepared.center) :
    4 ≤ (InteriorVoronoiDegree.neighbors D.prepared.center i).card :=
  InteriorVoronoiDegree.interior_degree_at_least_four
    D.prepared.normalizedCover D.prepared.private_points i hi

abbrev Face := VoronoiFace D.prepared.center

def faceWitness (f : D.Face) : Point := f.witness

theorem faceWitness_rods (f : D.Face) {i : Fin D.prepared.m} (hi : i ∈ f.val) :
    sqDist (D.faceWitness f) (D.prepared.center i) ≤ D.workingRadius^2 :=
  D.prepared.toPreparedCover.faceWitness_rods f hi

def anchor (i : Fin D.cycle.count) : Point := D.cycle.switch i

theorem anchor_unit (i : Fin D.cycle.count) : sqNorm (D.anchor i) = 1 :=
  D.cycle.switch_unit i

/-- Both rods at a switch share the very same real unit point. -/
theorem anchor_rods (i : Fin D.cycle.count) :
    sqDist (D.anchor i) (D.prepared.center (D.cycle.owner i)) ≤ D.workingRadius^2 ∧
    sqDist (D.anchor i) (D.prepared.center (D.cycle.owner (D.cycle.next i))) ≤
      D.workingRadius^2 :=
  ⟨cell_distance_le D.prepared.cover (D.cycle.switch_cells i).1,
    cell_distance_le D.prepared.cover (D.cycle.switch_cells i).2⟩

end Data
end
end DiskCovering.N20.Classification
