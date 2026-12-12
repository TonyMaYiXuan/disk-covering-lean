module

public import DiskCovering.N12.Lower.Classification.Counts
public import DiskCovering.Geometry.Basic.Rotation
public import DiskCovering.Geometry.UnitDiskVoronoi.Graph

@[expose] public section

/-!
# Actual continuous data extracted from a strict twelve-disk competitor

The input is `covers 12 c r`.  Radial preparation, removal of redundant
sites, general-position perturbation, the one-arc boundary cycle, and the
six possible cardinality pairs are constructions from that input.

The single rotation below acts on **every** center, boundary point, and
face witness.  Consequently the zero initial angle and the physical rod
inequalities refer to the same configuration.  Faces are all actual
three-owner Voronoi faces, with their common circumcenter witnesses.

This module does not assert that these faces have already been identified
with one of the finite enumerated triangulated disks.  That independent
topological/enumerative step has not been hidden in this structure.
-/

namespace DiskCovering.N12.Lower.Classification
open Geometry.Basic (PreparedRadialCover Rotation prepare_strict_radial_cover sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le unitBoundaryCells)

open Geometry.UnitDiskVoronoi
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.Radial.UnitDiskVoronoi.RadialArcCapacity
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
open Geometry.Wheel.RelativeBoundaryAngle
open scoped BigOperators

noncomputable section

structure ActualCoverData (target arcCap : ℝ) where
  ρ : ℝ
  prepared : PreparedRadialCover 12 ρ
  below_target : ρ < target
  cycle : BoundaryCycle prepared.center
  boundary_ge_nine : 9 ≤ cycle.count
  boundary_lt_sites : cycle.count < prepared.m
  arc_cap : ∀ i : Fin cycle.count, 2 * cycle.halfArc i < arcCap

/-- The only scalar inputs are an upper ceiling and an arcsine inequality.
The N12 root module can discharge these without being imported here. -/
theorem strict_cover_actualData {c : Fin 12 → Point} {r target arcCap : ℝ}
    (hc : covers 12 c r) (hr : r < target)
    (ht : target ≤ 4/11) (hcap : 2 * Real.arcsin target < arcCap) :
    ∃ D : ActualCoverData target arcCap, r < D.ρ := by
  obtain ⟨ρ, hrρ, hρt, ⟨P⟩⟩ :=
    prepare_strict_radial_cover hc hr (by linarith)
  have hρ : ρ < 4/11 := hρt.trans_le ht
  have hhalf : ρ < 1/2 := by linarith
  let C := P.boundaryCycle hhalf
  obtain ⟨hB, hI, _⟩ := actual_boundary_counts P C hρ
  have hcaps (i : Fin C.count) : 2 * C.halfArc i < arcCap := by
    have hlocal := C.halfArc_le_arcsin P.normalizedCover hhalf i
    have hmono := Real.arcsin_le_arcsin hρt.le
    linarith
  exact ⟨⟨ρ, P, hρt, C, hB, hI, hcaps⟩, hrρ⟩

namespace ActualCoverData
open Geometry.Basic (Rotation sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le unitBoundaryCells)

variable {target arcCap : ℝ} (D : ActualCoverData target arcCap)

abbrev B : ℕ := D.cycle.count
abbrev N : ℕ := D.prepared.m
def I : ℕ := D.N - D.B

theorem interior_pos : 0 < D.I := by
  have h := D.boundary_lt_sites
  dsimp [I, N, B]
  omega

theorem boundary_add_interior : D.B + D.I = D.N := by
  have h := D.boundary_lt_sites
  dsimp [I, N, B]
  omega

theorem total_at_most_twelve : D.B + D.I ≤ 12 := by
  rw [D.boundary_add_interior]
  exact D.prepared.within_budget

theorem exists_family : ∃ f : Family,
    f.boundary = D.B ∧ f.interior = D.I :=
  family_of_counts D.boundary_ge_nine (by have h := D.interior_pos; omega)
    D.total_at_most_twelve

def family : Family := Classical.choose D.exists_family

theorem family_boundary : D.family.boundary = D.B :=
  (Classical.choose_spec D.exists_family).1

theorem family_interior : D.family.interior = D.I :=
  (Classical.choose_spec D.exists_family).2

theorem radius_nonneg : 0 ≤ D.ρ := D.prepared.cover.1

/-- The real angular origin is taken from the actual first boundary cut. -/
def originTurn : ℝ := D.cycle.turns ⟨0, by omega⟩

def alignment : Rotation := {
  c := Real.cos (2 * Real.pi * D.originTurn)
  s := -Real.sin (2 * Real.pi * D.originTurn)
  unit := by
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * D.originTurn)]
}

/-- Centers of the prepared cover after the one common rotation. -/
def center (i : Fin D.N) : Point := D.alignment.apply (D.prepared.center i)

theorem cover : covers D.N D.center D.ρ :=
  (D.alignment.covers_apply D.prepared.center D.ρ).2 D.prepared.cover

theorem center_injective : Function.Injective D.center := by
  intro i j hij
  apply D.prepared.general_position.injective
  have h := congrArg D.alignment.inverse.apply hij
  simpa only [center, Geometry.Basic.Rotation.inverse_apply] using h

def θ (i : Fin (D.B + 1)) : ℝ :=
  2 * Real.pi * (D.cycle.turns i - D.originTurn)

theorem theta_zero : D.θ ⟨0, by omega⟩ = 0 := by
  simp [θ, originTurn]

theorem theta_last : D.θ (Fin.last D.B) = 2 * Real.pi := by
  simp only [θ, originTurn, D.cycle.period]
  ring

theorem theta_strictMono : StrictMono D.θ := by
  intro i j hij
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right (D.cycle.turns_strict hij) _)
    (by positivity)

theorem theta_mem (i : Fin (D.B + 1)) : D.θ i ∈ Set.Icc 0 (2 * Real.pi) := by
  have hlo := D.theta_strictMono.monotone
    (show (⟨0, by omega⟩ : Fin (D.B+1)) ≤ i by exact Fin.zero_le i)
  have hhi := D.theta_strictMono.monotone (Fin.le_last i)
  rw [D.theta_zero] at hlo
  rw [D.theta_last] at hhi
  exact ⟨hlo, hhi⟩

def gap (i : Fin D.B) : ℝ := D.θ i.succ - D.θ i.castSucc

theorem gap_eq_two_halfArc (i : Fin D.B) : D.gap i = 2 * D.cycle.halfArc i := by
  dsimp [gap, θ, Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.halfArc]
  ring

theorem gap_pos (i : Fin D.B) : 0 < D.gap i := by
  rw [D.gap_eq_two_halfArc]
  exact mul_pos (by norm_num) (D.cycle.halfArc_pos i)

theorem gap_lt_cap (i : Fin D.B) : D.gap i < arcCap := by
  rw [D.gap_eq_two_halfArc]
  exact D.arc_cap i

theorem gap_sum : (∑ i : Fin D.B, D.gap i) = 2 * Real.pi := by
  simp_rw [D.gap_eq_two_halfArc]
  rw [← Finset.mul_sum, D.cycle.halfArc_sum]

/-- The full closed angle domain contains the actual strict competitor. -/
theorem closed_angle_domain :
    D.θ ⟨0, by omega⟩ = 0 ∧
    D.θ (Fin.last D.B) = 2 * Real.pi ∧
    (∀ i : Fin D.B, 0 ≤ D.gap i ∧ D.gap i ≤ arcCap) ∧
    (∑ i : Fin D.B, D.gap i) = 2 * Real.pi := by
  exact ⟨D.theta_zero, D.theta_last,
    fun i => ⟨(D.gap_pos i).le, (D.gap_lt_cap i).le⟩, D.gap_sum⟩

/-- All B+1 endpoints are kept; the last is the physical first anchor. -/
def anchorLift (i : Fin (D.B + 1)) : Point := unitPoint (D.θ i)

def anchor (i : Fin D.B) : Point := D.anchorLift i.castSucc

theorem alignment_boundaryPoint (t : ℝ) :
    D.alignment.apply (boundaryPoint t) =
      unitPoint (2 * Real.pi * (t - D.originTurn)) := by
  apply Prod.ext <;>
    simp only [alignment, Geometry.Basic.Rotation.apply, boundaryPoint, unitPoint,
      Geometry.Wheel.PolarChordDistance.polarPoint, one_mul, mul_sub, Real.cos_sub, Real.sin_sub]
  · ring
  · ring

theorem anchorLift_eq (i : Fin (D.B + 1)) :
    D.anchorLift i = D.alignment.apply (boundaryPoint (D.cycle.turns i)) := by
  rw [D.alignment_boundaryPoint]
  rfl

theorem anchorLift_unit (i : Fin (D.B + 1)) : sqNorm (D.anchorLift i) = 1 := by
  rw [D.anchorLift_eq, Geometry.Basic.Rotation.sqNorm_apply]
  exact boundaryPoint_sqNorm _

theorem anchor_unit (i : Fin D.B) : sqNorm (D.anchor i) = 1 :=
  D.anchorLift_unit i.castSucc

theorem anchorLift_last_eq_first :
    D.anchorLift (Fin.last D.B) = D.anchorLift ⟨0, by omega⟩ := by
  simp only [anchorLift, D.theta_last, D.theta_zero, unitPoint,
    Geometry.Wheel.PolarChordDistance.polarPoint, one_mul, Real.cos_two_pi,
    Real.sin_two_pi, Real.cos_zero, Real.sin_zero]

def owner (i : Fin D.B) : Fin D.N := D.cycle.owner i

theorem owner_injective : Function.Injective D.owner := D.cycle.owner_injective

theorem owner_range (j : Fin D.N) :
    j ∈ unitBoundaryCells D.prepared.center ↔ ∃ i : Fin D.B, D.owner i = j :=
  D.cycle.owner_range j

/-- Both ends of each actual owned arc lie in the same actual disk. -/
theorem boundary_rods (i : Fin D.B) :
    sqDist (D.anchorLift i.castSucc) (D.center (D.owner i)) ≤ D.ρ^2 ∧
    sqDist (D.anchorLift i.succ) (D.center (D.owner i)) ≤ D.ρ^2 := by
  have he := D.cycle.arc_endpoints i
  constructor
  · rw [D.anchorLift_eq]
    change sqDist (D.alignment.apply _) (D.alignment.apply _) ≤ D.ρ^2
    rw [Geometry.Basic.Rotation.sqDist_apply]
    exact cell_distance_le D.prepared.cover he.1
  · rw [D.anchorLift_eq]
    change sqDist (D.alignment.apply _) (D.alignment.apply _) ≤ D.ρ^2
    rw [Geometry.Basic.Rotation.sqDist_apply]
    exact cell_distance_le D.prepared.cover he.2

abbrev Face := VoronoiFace D.prepared.center

def faces : Finset (Finset (Fin D.N)) := voronoiFaces D.prepared.center

def faceWitness (f : D.Face) : Point := D.alignment.apply f.witness

theorem face_card (f : D.Face) : f.val.card = 3 := f.card

theorem faceWitness_rods (f : D.Face) {i : Fin D.N} (hi : i ∈ f.val) :
    sqDist (D.faceWitness f) (D.center i) ≤ D.ρ^2 := by
  change sqDist (D.alignment.apply _) (D.alignment.apply _) ≤ D.ρ^2
  rw [Geometry.Basic.Rotation.sqDist_apply]
  exact D.prepared.toPreparedCover.faceWitness_rods f hi

theorem faceWitness_in_disk (f : D.Face) : inUnitDisk (D.faceWitness f) := by
  apply (D.alignment.inUnitDisk_apply _).2
  exact D.prepared.toPreparedCover.faceWitness_in_disk f

theorem faceWitness_equal_distance (f : D.Face) {i j : Fin D.N}
    (hi : i ∈ f.val) (hj : j ∈ f.val) :
    sqDist (D.faceWitness f) (D.center i) =
      sqDist (D.faceWitness f) (D.center j) := by
  change sqDist (D.alignment.apply _) (D.alignment.apply _) =
    sqDist (D.alignment.apply _) (D.alignment.apply _)
  simp only [Geometry.Basic.Rotation.sqDist_apply]
  exact D.prepared.toPreparedCover.faceWitness_equal_distance f hi hj

theorem faceWitness_injective : Function.Injective D.faceWitness := by
  intro f g hfg
  apply Geometry.UnitDiskVoronoi.VoronoiFace.witness_injective D.prepared.general_position.no_three
    D.prepared.general_position.no_four D.prepared.general_position.no_boundary_three
  have h := congrArg D.alignment.inverse.apply hfg
  simpa only [faceWitness, Geometry.Basic.Rotation.inverse_apply] using h

/-- The face set is the complete geometric triple-owner set. -/
theorem face_mem_iff (s : Finset (Fin D.N)) :
    s ∈ D.faces ↔ s.card = 3 ∧
      ∃ p : Point, ∀ i ∈ s, VoronoiCell D.prepared.center i p :=
  mem_voronoiFaces_iff D.prepared.center s

theorem actual_euler :
    (D.N : ℤ) - ((voronoiEdges D.prepared.center).card : ℤ) +
      (D.faces.card : ℤ) = 1 :=
  D.prepared.toPreparedCover.euler

end ActualCoverData


end
end DiskCovering.N12.Lower.Classification
