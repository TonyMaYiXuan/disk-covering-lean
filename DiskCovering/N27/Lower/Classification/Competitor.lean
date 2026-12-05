module

public import DiskCovering.N27.Lower.Constants
public import DiskCovering.Geometry.Basic.PreparedCover
public import DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
public import Mathlib.Data.Nat.Find

@[expose] public section

namespace DiskCovering.N27.Classification

open UnitDiskVoronoi TwoLayerBoundaryCount

noncomputable section

/-- An actual prepared competitor below the specified candidate radius.
`below_upper` is derived during preparation, never requested of the original
centers independently of their covering radius. -/
structure ActualCompetitor (R : ℝ) where
  coveringRadius : ℝ
  prepared : PreparedRadialCover 27 coveringRadius
  below_candidate : coveringRadius < R
  below_upper : coveringRadius < upperRadius
  minimum_disks : ∀ {n : ℕ} {c : Fin n → Point} {s : ℝ},
    covers n c s → s < R → prepared.m ≤ n

theorem actualCompetitor_of_strict_cover
    {c : Fin 27 → Point} {r R : ℝ}
    (hc : covers 27 c r) (hr : r < R) (hR : R ≤ upperRadius) :
    ∃ C : ActualCompetitor R, r < C.coveringRadius := by
  classical
  let feasibleBelow : ℕ → Prop := fun n =>
    ∃ s : ℝ, s < R ∧ ∃ d : Fin n → Point, covers n d s
  have hex : ∃ n, feasibleBelow n := ⟨27, r, hr, c, hc⟩
  let m : ℕ := Nat.find hex
  have hm27 : m ≤ 27 := Nat.find_min' hex ⟨r, hr, c, hc⟩
  obtain ⟨s, hsR, d, hd⟩ : feasibleBelow m := Nat.find_spec hex
  -- Starting preparation above both radii preserves the original strict
  -- comparison `r < C.coveringRadius`, even when the minimum uses another cover.
  have hmax : covers m d (max r s) :=
    RadialNormalization.covers_mono_radius hd (le_max_right r s)
  obtain ⟨ρ, hmaxρ, hρR, ⟨P⟩⟩ :=
    prepare_strict_radial_cover hmax (max_lt hr hsR)
      (hR.trans_lt upperRadius_lt_one)
  have hminimum : ∀ {n : ℕ} {c' : Fin n → Point} {s' : ℝ},
      covers n c' s' → s' < R → P.m ≤ n := by
    intro n c' s' hc' hs'
    exact P.within_budget.trans (Nat.find_min' hex ⟨s', hs', c', hc'⟩)
  let Q : PreparedRadialCover 27 ρ := {
    m := P.m
    positive := P.positive
    within_budget := P.within_budget.trans hm27
    center := P.center
    cover := P.cover
    private_points := P.private_points
    normalized := P.normalized
    general_position := P.general_position
    radial_wall := P.radial_wall
  }
  refine ⟨{
    coveringRadius := ρ
    prepared := Q
    below_candidate := hρR
    below_upper := hρR.trans_le hR
    minimum_disks := hminimum
  }, ?_⟩
  exact (le_max_left r s).trans_lt hmaxρ

namespace ActualCompetitor

variable {R : ℝ} (C : ActualCompetitor R)

abbrev siteCount : ℕ := C.prepared.m
abbrev centers : Fin C.siteCount → Point := C.prepared.center

def owners : Finset (Fin C.siteCount) := unitBoundaryCells C.centers
def nonowners : Finset (Fin C.siteCount) := interiorSites C.centers

theorem radius_nonneg : 0 ≤ C.coveringRadius := C.prepared.cover.1

theorem radius_lt_quarter : C.coveringRadius < 1 / 4 :=
  C.below_upper.trans upperRadius_lt_quarter

theorem radius_lt_half : C.coveringRadius < 1 / 2 := by
  linarith [C.radius_lt_quarter]

theorem covers_actual : covers C.siteCount C.centers C.coveringRadius :=
  C.prepared.cover

/-- The minimization allows arbitrary new centers and any smaller radius
below the same ceiling.  This is the hypothesis required by replacement
arguments such as filling a true quadrilateral with one new disk. -/
theorem minimum_feasible {n : ℕ} {s : ℝ} (h : feasible n s) (hs : s < R) :
    C.siteCount ≤ n := by
  obtain ⟨c, hc⟩ := h
  exact C.minimum_disks hc hs

theorem no_cover_of_fewer {n : ℕ} (hn : n < C.siteCount)
    {c : Fin n → Point} {s : ℝ} (hs : s < R) : ¬ covers n c s := by
  intro hc
  exact (not_le_of_gt hn) (C.minimum_disks hc hs)

theorem no_replacement_cover_of_fewer {n : ℕ} (hn : n < C.siteCount)
    (c : Fin n → Point) : ¬ covers n c C.coveringRadius :=
  C.no_cover_of_fewer hn C.below_candidate

abbrev Face := C.prepared.toPreparedCover.Face

def faceWitness (f : C.Face) : Point := C.prepared.toPreparedCover.faceWitness f

theorem faceWitness_nearest (f : C.Face) {i : Fin C.siteCount} (hi : i ∈ f.val) :
    VoronoiCell C.centers i (C.faceWitness f) :=
  C.prepared.toPreparedCover.faceWitness_nearest f hi

theorem faceWitness_rods (f : C.Face) {i : Fin C.siteCount} (hi : i ∈ f.val) :
    sqDist (C.faceWitness f) (C.centers i) ≤ C.coveringRadius ^ 2 :=
  C.prepared.toPreparedCover.faceWitness_rods f hi

theorem faceWitness_equal_distance (f : C.Face) {i j : Fin C.siteCount}
    (hi : i ∈ f.val) (hj : j ∈ f.val) :
    sqDist (C.faceWitness f) (C.centers i) =
      sqDist (C.faceWitness f) (C.centers j) :=
  C.prepared.toPreparedCover.faceWitness_equal_distance f hi hj

theorem actual_euler :
    (C.siteCount : ℤ) - ((voronoiEdges C.centers).card : ℤ) +
      ((voronoiFaces C.centers).card : ℤ) = 1 :=
  C.prepared.toPreparedCover.euler

end ActualCompetitor
end
end DiskCovering.N27.Classification
