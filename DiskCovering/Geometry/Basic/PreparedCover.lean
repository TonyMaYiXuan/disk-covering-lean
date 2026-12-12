module

public import DiskCovering.Geometry.Basic.Normalization
public import DiskCovering.Geometry.Basic.CoverStability
public import DiskCovering.Geometry.Basic.GeneralPosition
public import DiskCovering.Geometry.UnitDiskVoronoi.Euler
public import DiskCovering.Geometry.Radial.RadialNormalization
public import DiskCovering.Geometry.Radial.RadialBoundaryCycle

@[expose] public section

/-!
The preparation of a strict covering counterexample, for arbitrary cardinality.
Every field is constructed from the original cover.  In particular the number
of sites is allowed to decrease, and no combinatorial classification, boundary
count, central-block property or fictitious padding site is assumed here.
-/

namespace DiskCovering.Geometry.Basic
open DiskCovering.Geometry.UnitDiskVoronoi (PrivateWitnesses VoronoiCell cell_distance_le exists_voronoi_cell_missing_unit_boundary irredundant_cell_contains_cap unitBoundaryCells unitBoundaryCells_card_lt)
open DiskCovering.Geometry.Circle (CircularCap)

noncomputable section

/-- The geometric nondegeneracies used by the restricted Voronoi theory. -/
structure SiteGeneralPosition {m : ℕ} (c : Fin m → Point) : Prop where
  injective : Function.Injective c
  no_three : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    PerturbationCurve.orientation (c i) (c j) (c k) ≠ 0
  no_four : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l →
    j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (c i) (c j) (c k) (c l)
  no_boundary_three : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    ¬ BoundaryCircumcenter (c i) (c j) (c k)

theorem SiteGeneralPosition.comp {m k : ℕ} {c : Fin m → Point}
    (h : SiteGeneralPosition c) (f : Fin k → Fin m)
    (hf : Function.Injective f) : SiteGeneralPosition (c ∘ f) := by
  refine ⟨h.injective.comp hf, ?_, ?_, ?_⟩
  · intro i j k hij hjk hik
    exact h.no_three _ _ _ (hf.ne hij) (hf.ne hjk) (hf.ne hik)
  · intro i j k l hij hik hil hjk hjl hkl
    exact h.no_four _ _ _ _ (hf.ne hij) (hf.ne hik) (hf.ne hil)
      (hf.ne hjk) (hf.ne hjl) (hf.ne hkl)
  · intro i j k hij hjk hik
    exact h.no_boundary_three _ _ _ (hf.ne hij) (hf.ne hjk) (hf.ne hik)

/-- A genuine nonempty irredundant cover after projection and perturbation.
`m` counts actual sites.  It is not silently replaced by the original budget.
The continuous geometric fields are deliberately separate from certificates.
-/
structure PreparedCover (budget : ℕ) (ρ : ℝ) where
  m : ℕ
  positive : 0 < m
  within_budget : m ≤ budget
  center : Fin m → Point
  cover : covers m center ρ
  private_points : PrivateWitnesses center ρ
  normalized : ∀ i, inUnitDisk (center i)
  general_position : SiteGeneralPosition center

/-- Projection, irredundant restriction, a uniform positive radius margin and
finite general-position perturbation compose without a new geometric premise.
The output still has a strict radius margin below the supplied ceiling. -/
theorem prepare_strict_cover {n : ℕ} {c : Fin n → Point} {r R : ℝ}
    (hc : covers n c r) (hsmall : r < R) :
    ∃ ρ : ℝ, r < ρ ∧ ρ < R ∧ Nonempty (PreparedCover n ρ) := by
  obtain ⟨m, hm, hmn, old, hold, hprivate, hnormalized, _hinjective⟩ :=
    normalize_cover hc
  obtain ⟨δ, ρ, hδ, hrρ, hρR, hstable⟩ :=
    strict_cover_perturbation_slack hold hprivate hsmall
  obtain ⟨new, hnewDisk, hmove, hnewInj, hnoThree, hnoFour, hnoBoundary⟩ :=
    exists_finite_general_position_perturbation old hnormalized δ hδ
  obtain ⟨hcover, hprivateNew, _hinj, hnormalizedNew⟩ :=
    hstable new (fun i => (hmove i).le) hnewDisk
  exact ⟨ρ, hrρ, hρR, ⟨{
    m := m
    positive := hm
    within_budget := hmn
    center := new
    cover := hcover
    private_points := hprivateNew
    normalized := hnormalizedNew
    general_position := ⟨hnewInj, hnoThree, hnoFour, hnoBoundary⟩
  }⟩⟩

namespace PreparedCover
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le exists_voronoi_cell_missing_unit_boundary irredundant_cell_contains_cap unitBoundaryCells unitBoundaryCells_card_lt)
open DiskCovering.Geometry.Circle (CircularCap)

variable {n : ℕ} {ρ : ℝ} (C : PreparedCover n ρ)

theorem radius_nonneg (C : PreparedCover n ρ) : 0 ≤ ρ := C.cover.1

theorem centers_injective : Function.Injective C.center :=
  C.general_position.injective

/-- The actual finite boundary-owner set, without a chosen cyclic numbering. -/
def boundaryOwners : Finset (Fin C.m) := unitBoundaryCells C.center

/-- All actual three-site faces, not a proposed or partially selected mesh. -/
def faces : Finset (Finset (Fin C.m)) := DiskCovering.Geometry.UnitDiskVoronoi.voronoiFaces C.center

abbrev Face := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace C.center

/-- Every actual Voronoi face has one physical witness shared by its three
incident sites.  Consumers do not get separate points for separate rods. -/
def faceWitness (f : C.Face) : Point := f.witness

theorem faceWitness_in_disk (f : C.Face) : inUnitDisk (C.faceWitness f) := by
  exact (f.witness_mem C.general_position.no_three _ (f.labels_mem 0)).1

theorem faceWitness_nearest (f : C.Face) {i : Fin C.m} (hi : i ∈ f.val) :
    VoronoiCell C.center i (C.faceWitness f) := by
  exact f.witness_mem C.general_position.no_three i hi

theorem faceWitness_rods (f : C.Face) {i : Fin C.m} (hi : i ∈ f.val) :
    sqDist (C.faceWitness f) (C.center i) ≤ ρ ^ 2 :=
  cell_distance_le C.cover (C.faceWitness_nearest f hi)

theorem faceWitness_equal_distance (f : C.Face) {i j : Fin C.m}
    (hi : i ∈ f.val) (hj : j ∈ f.val) :
    sqDist (C.faceWitness f) (C.center i) =
      sqDist (C.faceWitness f) (C.center j) := by
  exact le_antisymm ((C.faceWitness_nearest f hi).2 j)
    ((C.faceWitness_nearest f hj).2 i)

/-- Euler's relation for the actual clipped diagram is obtained before any
face enumeration or combinatorial normal form is introduced. -/
theorem euler :
    (C.m : ℤ) - ((DiskCovering.Geometry.UnitDiskVoronoi.voronoiEdges C.center).card : ℤ) +
      (C.faces.card : ℤ) = 1 := by
  let : NeZero C.m := ⟨ne_of_gt C.positive⟩
  exact DiskCovering.Geometry.UnitDiskVoronoi.voronoi_dual_euler C.center C.normalized
    C.general_position.no_four

theorem no_return (hρ : ρ ^ 2 < 1) (i : Fin C.m) (a b : Point)
    (ha : sqNorm a = 1) (hb : sqNorm b = 1)
    (hai : VoronoiCell C.center i a) (hbi : VoronoiCell C.center i b) :
    ∀ x, CircularCap a b x → VoronoiCell C.center i x := by
  let : NeZero C.m := ⟨ne_of_gt C.positive⟩
  exact irredundant_cell_contains_cap C.cover C.private_points C.normalized
    hρ i a b ha hb hai hbi

theorem has_interior_site (hρ : 2 * ρ < 1) :
    ∃ i, ∀ p, sqNorm p = 1 → ¬ VoronoiCell C.center i p := by
  let : NeZero C.m := ⟨ne_of_gt C.positive⟩
  exact exists_voronoi_cell_missing_unit_boundary C.center C.cover hρ

theorem boundary_count_lt (hρ : 2 * ρ < 1) : C.boundaryOwners.card < C.m := by
  let : NeZero C.m := ⟨ne_of_gt C.positive⟩
  exact unitBoundaryCells_card_lt C.center C.cover hρ

end PreparedCover

/-- The radial-wall variant can use the existing constructive boundary-cycle
theory while retaining genuine irredundancy and the actual number of sites. -/
structure PreparedRadialCover (budget : ℕ) (ρ : ℝ)
    extends PreparedCover budget ρ where
  radial_wall : ∀ i, sqNorm (center i) < 1 - ρ ^ 2

theorem prepare_strict_radial_cover {n : ℕ} {c : Fin n → Point} {r R : ℝ}
    (hc : covers n c r) (hsmall : r < R) (hR : R < 1) :
    ∃ ρ : ℝ, r < ρ ∧ ρ < R ∧ Nonempty (PreparedRadialCover n ρ) := by
  classical
  obtain ⟨ρ, d, hrρ, hρR, hd⟩ :=
    Radial.RadialNormalization.strict_cover_has_radial_general_position hc hsmall hR
  obtain ⟨s, hs, hsn, hscover, hsprivate⟩ := exists_irredundant_subcover hd.covering
  let f : Fin s.card → Fin n := fun i => (s.equivFin.symm i).val
  have hf : Function.Injective f := by
    intro i j hij
    exact s.equivFin.symm.injective (Subtype.ext hij)
  have hgp : SiteGeneralPosition d :=
    ⟨hd.distinct, hd.no_three_collinear, hd.no_four_cocircular,
      hd.no_boundary_circumcenter⟩
  have hnormalized : ∀ i, inUnitDisk (restrictCenters d s i) := by
    intro i
    apply (unitDisk_iff _).mpr
    have hwall := hd.radial_wall (f i)
    change sqNorm (d (f i)) ≤ 1
    nlinarith [sq_nonneg ρ]
  refine ⟨ρ, hrρ, hρR, ⟨{
    m := s.card
    positive := Finset.card_pos.mpr hs
    within_budget := hsn
    center := restrictCenters d s
    cover := covers_restrict hscover
    private_points := private_restrict hsprivate
    normalized := hnormalized
    general_position := ?_
    radial_wall := ?_
  }⟩⟩
  · exact hgp.comp f hf
  · intro i
    exact hd.radial_wall (f i)

namespace PreparedRadialCover

variable {n : ℕ} {ρ : ℝ} (C : PreparedRadialCover n ρ)

theorem normalizedCover : Radial.RadialNormalization.NormalizedCover C.center ρ :=
  ⟨C.cover, C.radial_wall, C.general_position.injective,
    C.general_position.no_three, C.general_position.no_four,
    C.general_position.no_boundary_three⟩

noncomputable def boundaryCycle (hρ : ρ < 1/2) :
    Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle C.center :=
  (Radial.UnitDiskVoronoi.RadialBoundaryCycle.boundaryCycle_exists C.normalizedCover hρ).some

end PreparedRadialCover
end
end DiskCovering.Geometry.Basic
