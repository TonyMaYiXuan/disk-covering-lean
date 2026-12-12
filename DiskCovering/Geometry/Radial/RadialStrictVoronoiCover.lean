module

public import DiskCovering.Geometry.Basic.PreparedCover

@[expose] public section

/-! The actual clipped Voronoi diagram of a strict competitor at the
original cardinality budget and below the supplied radius. -/
namespace DiskCovering.Geometry.Radial
open DiskCovering.Geometry.Basic (PreparedCover PreparedRadialCover length length_nonneg length_sq prepare_strict_radial_cover sqNorm vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)

open scoped BigOperators
open DiskCovering.Geometry.UnitDiskVoronoi

noncomputable section

/-- A strict competitor, after the proved shared radial preparation. -/
structure RadialStrictVoronoiCover (n : ℕ) (R : ℝ) where
  rho : ℝ
  rho_lt : rho < R
  rho_half : rho < 1 / 2
  prepared : PreparedRadialCover n rho

/-- Every raw strict competitor yields genuine irredundant geometric data.
The radius is slightly increased, retaining a strict margin below `R`.
-/
theorem reduce_strict_radial_voronoi_cover {n : ℕ} {c : Fin n → Point} {r R : ℝ}
    (hc : covers n c r) (hr : r < R) (hR : R < 1 / 2) :
    ∃ D : RadialStrictVoronoiCover n R, r < D.rho := by
  obtain ⟨rho, hrho, hsmall, ⟨C⟩⟩ :=
    prepare_strict_radial_cover hc hr (by linarith : R < 1)
  exact ⟨⟨rho, hsmall, hsmall.trans hR, C⟩, hrho⟩

namespace RadialStrictVoronoiCover
open DiskCovering.Geometry.Basic (PreparedCover length length_nonneg length_sq sqNorm vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

abbrev m : ℕ := D.prepared.m
abbrev center : Fin D.m → Point := D.prepared.center
abbrev base : PreparedCover n D.rho := D.prepared.toPreparedCover

theorem positive : 0 < D.m := D.prepared.positive
theorem within_budget : D.m ≤ n := D.prepared.within_budget
theorem radius_nonneg : 0 ≤ D.rho := D.prepared.cover.1
theorem covering : covers D.m D.center D.rho := D.prepared.cover
theorem distinct : Function.Injective D.center := D.prepared.general_position.injective

theorem radial_wall (i : Fin D.m) : sqNorm (D.center i) < 1 - D.rho ^ 2 :=
  D.prepared.radial_wall i

theorem normalizedCover : DiskCovering.Geometry.Radial.RadialNormalization.NormalizedCover D.center D.rho :=
  D.prepared.normalizedCover

/-- The canonical cyclic list consists exactly of the actual boundary owners. -/
def boundary : UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle D.center :=
  D.prepared.boundaryCycle D.rho_half

abbrev B : ℕ := D.boundary.count

def boundaryOwners : Finset (Fin D.m) := D.base.boundaryOwners
def interiorSites : Finset (Fin D.m) := Finset.univ \ D.boundaryOwners

theorem boundary_count : D.B = D.boundaryOwners.card :=
  D.boundary.count_eq_boundary_card

theorem owner_iff (i : Fin D.m) :
    i ∈ D.boundaryOwners ↔ ∃ k, D.boundary.owner k = i :=
  D.boundary.owner_range i

theorem owner_injective : Function.Injective D.boundary.owner :=
  D.boundary.owner_injective

theorem boundary_count_lt_sites : D.B < D.m := by
  rw [D.boundary_count]
  exact D.base.boundary_count_lt (by linarith [D.rho_half])

theorem boundary_count_lt_budget : D.B < n :=
  D.boundary_count_lt_sites.trans_le D.within_budget

theorem has_actual_interior_site :
    ∃ i, ∀ p, sqNorm p = 1 → ¬ VoronoiCell D.center i p :=
  D.base.has_interior_site (by linarith [D.rho_half])

/-- Every endpoint and every intervening circle point belongs to its stated
actual cell.  Both endpoints are retained, hence adjacent rows can share a pin.
-/
theorem owns_closed_arc (k : Fin D.B) (u : ℝ)
    (hu : u ∈ Set.Icc (D.boundary.turns k.castSucc) (D.boundary.turns k.succ)) :
    VoronoiCell D.center (D.boundary.owner k) (boundaryPoint u) :=
  D.boundary.owns_arc k u hu

theorem anchor_rods (k : Fin D.B) :
    sqDist (boundaryPoint (D.boundary.turns k.castSucc))
      (D.center (D.boundary.owner k)) ≤ D.rho ^ 2 ∧
    sqDist (boundaryPoint (D.boundary.turns k.succ))
      (D.center (D.boundary.owner k)) ≤ D.rho ^ 2 := by
  exact ⟨cell_distance_le D.covering (D.boundary.arc_endpoints k).1,
    cell_distance_le D.covering (D.boundary.arc_endpoints k).2⟩

def halfArc (k : Fin D.B) : ℝ := D.boundary.halfArc k

theorem halfArc_pos (k : Fin D.B) : 0 < D.halfArc k :=
  D.boundary.halfArc_pos k

theorem halfArc_lt_pi_div_six (k : Fin D.B) : D.halfArc k < Real.pi / 6 :=
  D.boundary.halfArc_lt_pi_div_six D.normalizedCover D.rho_half k

theorem halfArc_sum : (∑ k : Fin D.B, D.halfArc k) = Real.pi :=
  D.boundary.halfArc_sum

theorem halfArc_sine_le (k : Fin D.B) : Real.sin (D.halfArc k) ≤ D.rho :=
  D.boundary.halfArc_sine_le D.normalizedCover D.rho_half D.covering k

theorem halfArc_sine_lt_radius (k : Fin D.B) : Real.sin (D.halfArc k) < R :=
  (D.halfArc_sine_le k).trans_lt D.rho_lt

theorem open_arcs_disjoint {i j : Fin D.B} (hij : i ≠ j) {u v : ℝ}
    (hu : u ∈ Set.Ioo (D.boundary.turns i.castSucc) (D.boundary.turns i.succ))
    (hv : v ∈ Set.Ioo (D.boundary.turns j.castSucc) (D.boundary.turns j.succ)) :
    boundaryPoint u ≠ boundaryPoint v :=
  D.boundary.open_arcs_point_disjoint hij hu hv

/-- These are all actual faces, not a chosen mesh or a finite list of guessed
face types.  Their witness is the shared explicit three-site circumcenter. -/
def faces : Finset (Finset (Fin D.m)) := D.base.faces
abbrev Face := D.base.Face
def witness (f : D.Face) : Point := D.base.faceWitness f

theorem face_card (f : D.Face) : f.val.card = 3 := f.card

theorem witness_nearest (f : D.Face) {i : Fin D.m} (hi : i ∈ f.val) :
    VoronoiCell D.center i (D.witness f) := D.base.faceWitness_nearest f hi

theorem witness_rods (f : D.Face) {i : Fin D.m} (hi : i ∈ f.val) :
    sqDist (D.witness f) (D.center i) ≤ D.rho ^ 2 :=
  D.base.faceWitness_rods f hi

theorem witness_rod_length (f : D.Face) {i : Fin D.m} (hi : i ∈ f.val) :
    length (vsub (D.witness f) (D.center i)) ≤ D.rho := by
  have hsq : length (vsub (D.witness f) (D.center i)) ^ 2 =
      sqDist (D.witness f) (D.center i) := by
    rw [length_sq]
    rfl
  have hd := D.witness_rods f hi
  have hn := length_nonneg (vsub (D.witness f) (D.center i))
  have hr := D.radius_nonneg
  nlinarith

theorem witness_rod_strict (f : D.Face) {i : Fin D.m} (hi : i ∈ f.val) :
    length (vsub (D.witness f) (D.center i)) < R :=
  (D.witness_rod_length f hi).trans_lt D.rho_lt

theorem witness_equal_distance (f : D.Face) {i j : Fin D.m}
    (hi : i ∈ f.val) (hj : j ∈ f.val) :
    sqDist (D.witness f) (D.center i) = sqDist (D.witness f) (D.center j) :=
  D.base.faceWitness_equal_distance f hi hj

/-- Every other actual site lies outside or on this physical empty circle. -/
theorem witness_empty_circle (f : D.Face) {i : Fin D.m} (hi : i ∈ f.val)
    (j : Fin D.m) :
    sqDist (D.witness f) (D.center i) ≤ sqDist (D.witness f) (D.center j) :=
  (D.witness_nearest f hi).2 j

theorem witness_owners_iff (f : D.Face) (i : Fin D.m) :
    VoronoiCell D.center i (D.witness f) ↔ i ∈ f.val :=
  f.owners_iff D.prepared.general_position.no_three
    D.prepared.general_position.no_four
    D.prepared.general_position.no_boundary_three i

theorem witness_injective : Function.Injective D.witness :=
  DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.witness_injective D.prepared.general_position.no_three
    D.prepared.general_position.no_four
    D.prepared.general_position.no_boundary_three

theorem witness_interior (f : D.Face) : sqNorm (D.witness f) < 1 := by
  exact (triple_voronoi_tie_is_trivalent_interior D.center
    D.prepared.general_position.no_three
    D.prepared.general_position.no_four
    D.prepared.general_position.no_boundary_three
    (f.labels.injective.ne (by decide : (0 : Fin 3) ≠ 1))
    (f.labels.injective.ne (by decide : (1 : Fin 3) ≠ 2))
    (f.labels.injective.ne (by decide : (0 : Fin 3) ≠ 2))
    (D.witness_nearest f (f.labels_mem 0))
    (D.witness_nearest f (f.labels_mem 1))
    (D.witness_nearest f (f.labels_mem 2))).1

/-- Completeness is stated for geometric ties, so a later chain extraction
cannot omit a face and cannot replace its physical point by a new variable. -/
theorem triple_tie_exhaustive {p : Point} {i j k : Fin D.m}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi : VoronoiCell D.center i p) (hj : VoronoiCell D.center j p)
    (hk : VoronoiCell D.center k p) :
    ∃ f : D.Face, f.val = {i, j, k} ∧ D.witness f = p :=
  triple_voronoi_tie_mem_faces D.center D.prepared.general_position.no_three
    hij hjk hik hi hj hk

theorem actual_euler :
    (D.m : ℤ) - ((voronoiEdges D.center).card : ℤ) +
      (D.faces.card : ℤ) = 1 := D.base.euler

end RadialStrictVoronoiCover
end
end DiskCovering.Geometry.Radial
