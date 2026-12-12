module

public import DiskCovering.Proof.StrictCompetitor
public import DiskCovering.N17.Root.Bounds
public import DiskCovering.N17.Lower.Classification.ArcBounds
public import DiskCovering.Geometry.UnitDiskVoronoi.Euler

@[expose] public section

/-! A complete, geometry-preserving entrance to the N17 lower-bound chain.

The common radial normalization retains all seventeen genuine, distinct
centers, with `sqNorm center < 1 - ρ²`.  That wall gives full-dimensional
Voronoi cells and the no-return property directly, so the private-point
deletion argument is unnecessary for this entrance.  The normalized cover
is a new possible competitor; it need not be congruent to the original
one, and no reflection symmetry is imposed on either competitor.

The definitions below retain the actual clipped cells, their complete
face set, the unique face witnesses, and the actual cyclic boundary order.
They do not assert the small-cycle exclusions, exact edge-face incidence,
Hamiltonian III boundary, five-kernel classification, or fan/ear transport.
-/

namespace DiskCovering.N17.Lower.Classification
open Root (radius)
open DiskCovering.Proof (NoStrictCover)
open Geometry.Basic (blend length length_le_of_sq_le sqNorm unitDisk_iff vsub)
open Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)
open Geometry.Circle (CircularCap)

open Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.Radial.UnitDiskVoronoi.RadialArcCapacity
open scoped BigOperators

noncomputable section

/-- Continuous data constructed from an arbitrary strict competitor.  The
only finite tables below are the actual Voronoi tables computed from these
centers; no alleged classification is included in this record. -/
structure PreparedCover (ρ : ℝ) where
  centers : Fin 17 → Point
  normalized : NormalizedCover centers ρ
  radius_lt : ρ < radius
  radius_upper : ρ < structuralUpper
  boundary : BoundaryCycle centers

namespace PreparedCover
open Geometry.Basic (blend length length_le_of_sq_le sqNorm unitDisk_iff vsub)
open Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)
open Geometry.Circle (CircularCap)

variable {ρ : ℝ} (G : PreparedCover ρ)

theorem covering : covers 17 G.centers ρ := G.normalized.covering

include G in
theorem radius_nonneg : 0 ≤ ρ := G.covering.1

include G in
theorem radius_lt_half : ρ < 1 / 2 :=
  G.radius_upper.trans structuralUpper_lt_half

theorem centers_in_disk (i : Fin 17) : inUnitDisk (G.centers i) := by
  apply (unitDisk_iff _).mpr
  have h := G.normalized.radial_wall i
  nlinarith [sq_nonneg ρ]

theorem cell_full_dimensional (i : Fin 17) :
    (interior {p : Point | VoronoiCell G.centers i p}).Nonempty :=
  G.normalized.cell_interior_nonempty i

/-- The complete short cap between two contacts remains in the same
actual cell.  In particular an owner cannot disappear and return along
its short boundary footprint. -/
theorem no_return (i : Fin 17) {A C x : Point}
    (hAunit : sqNorm A = 1) (hCunit : sqNorm C = 1)
    (hA : VoronoiCell G.centers i A) (hC : VoronoiCell G.centers i C)
    (hx : CircularCap A C x) : VoronoiCell G.centers i x :=
  G.normalized.no_return i hAunit hCunit hA hC hx

def boundaryCount : ℕ := G.boundary.count
def innerCount : ℕ := 17 - G.boundaryCount

theorem boundary_count_ge_eleven : 11 ≤ G.boundaryCount :=
  DiskCovering.N17.Lower.Classification.boundary_count_ge_eleven G.normalized G.radius_upper.le G.boundary

theorem boundary_count_lt_seventeen : G.boundaryCount < 17 :=
  boundary_count_lt_center_count G.boundary G.normalized G.radius_lt_half

theorem counts_sum : G.boundaryCount + G.innerCount = 17 := by
  have h := G.boundary_count_lt_seventeen
  dsimp [innerCount]
  omega

theorem inner_count_pos : 0 < G.innerCount := by
  have h := G.boundary_count_lt_seventeen
  dsimp [innerCount]
  omega

theorem inner_count_le_six : G.innerCount ≤ 6 := by
  have h := G.boundary_count_ge_eleven
  dsimp [innerCount]
  omega

def arc (i : Fin G.boundary.count) : ℝ :=
  G.boundary.turns i.succ - G.boundary.turns i.castSucc

theorem arc_pos (i : Fin G.boundary.count) : 0 < G.arc i :=
  G.boundary.arc_span_pos i

theorem arc_lt_cap (i : Fin G.boundary.count) : G.arc i < arcTurnCap :=
  boundary_arc_lt_cap G.normalized G.radius_upper.le G.boundary i

theorem arc_sum : (∑ i : Fin G.boundary.count, G.arc i) = 1 :=
  G.boundary.turn_gap_sum

/-- The anchor after owner `i`, in the actual cyclic order. -/
def anchor (i : Fin G.boundary.count) : Point :=
  boundaryPoint (G.boundary.turns i.succ)

def next (i : Fin G.boundary.count) : Fin G.boundary.count :=
  ⟨(i.val + 1) % G.boundary.count, Nat.mod_lt _ G.boundary.count_pos⟩

theorem next_ne (i : Fin G.boundary.count) : G.next i ≠ i := by
  have hB := G.boundary_count_ge_eleven
  change 11 ≤ G.boundary.count at hB
  intro he
  have hv := congrArg Fin.val he
  dsimp [next] at hv
  by_cases hlast : i.val + 1 < G.boundary.count
  · rw [Nat.mod_eq_of_lt hlast] at hv
    omega
  · have hi := i.isLt
    have heq : i.val + 1 = G.boundary.count := by omega
    rw [heq, Nat.mod_self] at hv
    omega

theorem anchor_unit (i : Fin G.boundary.count) : sqNorm (G.anchor i) = 1 :=
  boundaryPoint_sqNorm _

theorem anchor_left_cell (i : Fin G.boundary.count) :
    VoronoiCell G.centers (G.boundary.owner i) (G.anchor i) :=
  (G.boundary.arc_endpoints i).2

theorem anchor_right_cell (i : Fin G.boundary.count) :
    VoronoiCell G.centers (G.boundary.owner (G.next i)) (G.anchor i) := by
  have hstart := (G.boundary.arc_endpoints (G.next i)).1
  by_cases hlast : i.val + 1 < G.boundary.count
  · have hidx : (G.next i).castSucc = i.succ := by
      apply Fin.ext
      dsimp [next]
      exact Nat.mod_eq_of_lt hlast
    simpa only [hidx, anchor] using hstart
  · have hi := i.isLt
    have hilast : i.val + 1 = G.boundary.count := by omega
    have hzero : G.next i = ⟨0, G.boundary.count_pos⟩ := by
      apply Fin.ext
      simp only [next, Fin.val_mk, hilast, Nat.mod_self]
    have hlastidx : i.succ = Fin.last G.boundary.count := by
      apply Fin.ext
      exact hilast
    have hanchor : G.anchor i =
        boundaryPoint (G.boundary.turns (⟨0, by omega⟩ : Fin (G.boundary.count + 1))) := by
      dsimp only [anchor]
      rw [hlastidx, G.boundary.period, boundaryPoint_period_one]
    rw [hanchor]
    simpa [hzero, Fin.castSucc] using hstart

theorem adjacent_owners_ne (i : Fin G.boundary.count) :
    G.boundary.owner i ≠ G.boundary.owner (G.next i) := by
  intro he
  exact G.next_ne i (G.boundary.owner_injective he).symm

/-- Exactly the two consecutive owners meet at a boundary anchor. -/
theorem anchor_owners (i : Fin G.boundary.count) (j : Fin 17)
    (hj : VoronoiCell G.centers j (G.anchor i)) :
    j = G.boundary.owner i ∨ j = G.boundary.owner (G.next i) := by
  by_cases hleft : j = G.boundary.owner i
  · exact Or.inl hleft
  by_cases hright : j = G.boundary.owner (G.next i)
  · exact Or.inr hright
  exact False.elim
    (no_three_way_boundary_voronoi_tie_of_no_boundary_circumcenter
      G.centers G.normalized.no_boundary_circumcenter (G.anchor_unit i)
      (G.adjacent_owners_ne i) (Ne.symm hright) (Ne.symm hleft)
      (G.anchor_left_cell i) (G.anchor_right_cell i) hj)

theorem cell_rod {i : Fin 17} {p : Point}
    (hp : VoronoiCell G.centers i p) :
    length (vsub p (G.centers i)) ≤ ρ := by
  apply length_le_of_sq_le G.radius_nonneg
  exact cell_distance_le G.covering hp

theorem anchor_rods (i : Fin G.boundary.count) :
    length (vsub (G.anchor i) (G.centers (G.boundary.owner i))) ≤ ρ ∧
      length (vsub (G.anchor i) (G.centers (G.boundary.owner (G.next i)))) ≤ ρ :=
  ⟨G.cell_rod (G.anchor_left_cell i), G.cell_rod (G.anchor_right_cell i)⟩

/-- Complete actual face set, with the common circumcenter witnesses from
the shared Voronoi provider. -/
abbrev Face := VoronoiFace G.centers

theorem face_complete (s : Finset (Fin 17)) :
    s ∈ voronoiFaces G.centers ↔
      s.card = 3 ∧ ∃ p, ∀ i ∈ s, VoronoiCell G.centers i p :=
  mem_voronoiFaces_iff G.centers s

theorem face_witness_cell (f : G.Face) (i : Fin 17) (hi : i ∈ f.val) :
    VoronoiCell G.centers i f.witness :=
  f.witness_mem G.normalized.no_three_collinear i hi

theorem face_witness_rods (f : G.Face) (i : Fin 17) (hi : i ∈ f.val) :
    length (vsub f.witness (G.centers i)) ≤ ρ :=
  G.cell_rod (G.face_witness_cell f i hi)

theorem face_witness_equidistant (f : G.Face) (i j : Fin 17)
    (hi : i ∈ f.val) (hj : j ∈ f.val) :
    sqDist f.witness (G.centers i) = sqDist f.witness (G.centers j) := by
  exact le_antisymm ((G.face_witness_cell f i hi).2 j)
    ((G.face_witness_cell f j hj).2 i)

theorem face_witness_inside (f : G.Face) : sqNorm f.witness < 1 := by
  exact (triple_voronoi_tie_is_trivalent_interior G.centers
    G.normalized.no_three_collinear G.normalized.no_four_cocircular
    G.normalized.no_boundary_circumcenter
    (f.labels.injective.ne (by decide : (0 : Fin 3) ≠ 1))
    (f.labels.injective.ne (by decide : (1 : Fin 3) ≠ 2))
    (f.labels.injective.ne (by decide : (0 : Fin 3) ≠ 2))
    (G.face_witness_cell f _ (f.labels_mem 0))
    (G.face_witness_cell f _ (f.labels_mem 1))
    (G.face_witness_cell f _ (f.labels_mem 2))).1

theorem face_witness_owners (f : G.Face) (i : Fin 17) :
    VoronoiCell G.centers i f.witness ↔ i ∈ f.val :=
  f.owners_iff G.normalized.no_three_collinear G.normalized.no_four_cocircular
    G.normalized.no_boundary_circumcenter i

theorem face_witness_injective : Function.Injective
    (fun f : G.Face => f.witness) :=
  Geometry.UnitDiskVoronoi.VoronoiFace.witness_injective G.normalized.no_three_collinear
    G.normalized.no_four_cocircular G.normalized.no_boundary_circumcenter

theorem euler : (17 : ℤ) - ((voronoiEdges G.centers).card : ℤ) +
    ((voronoiFaces G.centers).card : ℤ) = 1 :=
  voronoi_dual_euler G.centers G.centers_in_disk G.normalized.no_four_cocircular

theorem graph_connected (i j : Fin 17) :
    Relation.ReflTransGen (VoronoiAdjacent G.centers) i j :=
  voronoiDualGraph_reachable G.centers G.centers_in_disk i j

theorem pair_face_card_le_two {i j : Fin 17} (hij : i ≠ j) :
    (voronoiPairFaces G.centers i j).card ≤ 2 :=
  voronoiPairFaces_card_le_two G.centers G.normalized.distinct
    G.normalized.no_three_collinear G.normalized.no_four_cocircular
    G.normalized.no_boundary_circumcenter hij

/-- Actual common cells are whole line segments.  This conclusion alone
does not assert distinct endpoints or exact one/two-face incidence. -/
theorem shared_cell_segment {i j : Fin 17} (hij : i ≠ j)
    (hne : ∃ p, VoronoiCell G.centers i p ∧ VoronoiCell G.centers j p) :
    ∃ pmin pmax,
      VoronoiCell G.centers i pmin ∧ VoronoiCell G.centers j pmin ∧
      VoronoiCell G.centers i pmax ∧ VoronoiCell G.centers j pmax ∧
      ∀ q, (VoronoiCell G.centers i q ∧ VoronoiCell G.centers j q) ↔
        ∃ a, 0 ≤ a ∧ a ≤ 1 ∧ q = blend a pmin pmax :=
  shared_pair_cell_is_segment G.centers G.normalized.distinct hij hne

end PreparedCover

/-- Every strict competitor for the *original* 17-disk problem produces
the actual geometry above.  The only candidate-root fact consumed here is
the certified bound `radius < 14927/50000`.

All seventeen original slots become distinct actual centers; no smaller
cover is padded with repeated or virtual centers.  The output is a genuine
cover at an intermediate radius, not a prescribed symmetric model. -/
theorem strict_cover_to_prepared
    {centers : Fin 17 → Point} {r : ℝ}
    (hcover : covers 17 centers r) (hr : r < radius) :
    ∃ ρ : ℝ, r < ρ ∧ Nonempty (PreparedCover ρ) := by
  have hradius : radius < structuralUpper := Root.radius_lt_upper
  have hhalf : radius < 1 / 2 := hradius.trans structuralUpper_lt_half
  obtain ⟨ρ, moved, hrρ, hρradius, hnormalized⟩ :=
    strict_cover_has_radial_general_position hcover hr (by linarith)
  obtain ⟨boundary⟩ := boundaryCycle_exists hnormalized (hρradius.trans hhalf)
  exact ⟨ρ, hrρ, ⟨⟨moved, hnormalized, hρradius,
    hρradius.trans hradius, boundary⟩⟩⟩

/-- Consumer form: excluding all of the actually constructed normalized
records excludes every strict competitor.  This does not provide the
missing exclusion premise. -/
theorem lowerGoal_of_prepared_exclusion
    (hexclude : ∀ ρ : ℝ, PreparedCover ρ → False) : NoStrictCover 17 radius := by
  intro centers r hc hr
  obtain ⟨ρ, _, ⟨G⟩⟩ := strict_cover_to_prepared hc hr
  exact hexclude ρ G

end
end DiskCovering.N17.Lower.Classification
