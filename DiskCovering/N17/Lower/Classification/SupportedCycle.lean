module

public import DiskCovering.N17.Lower.Classification.Winding

@[expose] public section

/-! A genuine supported simple inner cycle extracted from every strict
competitor after radial normalization.  Its nonzero winding, its distinct
inner labels, each BII face, and every supporting owner are derived here.
No five-kernel or Hamiltonian-cycle premise occurs in the construction.
-/

namespace DiskCovering.N17.Lower.Classification
open Geometry.Basic (length sqNorm vadd vsmul vsub)
open Geometry.UnitDiskVoronoi (cell_distance_le unitBoundaryCells)

open Geometry.UnitDiskVoronoi
open Geometry.Radial.UnitDiskVoronoi.RadialFaceExtension
open Geometry.Basic.AngleIncrement
open Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators

noncomputable section

namespace PreparedCover
open Geometry.Basic (length sqNorm vadd vsmul vsub)
open Geometry.UnitDiskVoronoi (cell_distance_le unitBoundaryCells)

variable {ρ : ℝ} (G : PreparedCover ρ)

def InnerSite (i : Fin 17) : Prop := i ∉ unitBoundaryCells G.centers

theorem inner_face_iff (f : G.Face) :
    f ∈ innerVoronoiFaces G.centers ↔ ∀ i ∈ f.val, G.InnerSite i := by
  classical
  simp only [innerVoronoiFaces, InnerSite, unitBoundaryCells,
    Finset.mem_filter, Finset.mem_univ, true_and]

theorem inner_boundary_vertices {i j : Fin 17} (he : (i, j) ∈ G.innerBoundary) :
    G.InnerSite i ∧ G.InnerSite j := by
  have hkeep := Finset.mem_filter.mp he
  obtain ⟨f, hf, hef⟩ := Finset.mem_biUnion.mp hkeep.1
  obtain ⟨_, _, _, _, hi, hj, _, _⟩ := f.positive_edge_side
    G.normalized.no_three_collinear (i, j) hef
  exact ⟨(G.inner_face_iff f).mp hf i hi, (G.inner_face_iff f).mp hf j hj⟩

/-- Every retained III edge has the actual BII face on its other side.
Its outer owner is returned in the genuine boundary-cycle indexing. -/
theorem inner_boundary_support {i j : Fin 17} (he : (i, j) ∈ G.innerBoundary) :
    ∃ o : Fin G.boundary.count, ∃ g : G.Face,
      i ∈ g.val ∧ j ∈ g.val ∧ G.boundary.owner o ∈ g.val := by
  classical
  have hkeep := Finset.mem_filter.mp he
  obtain ⟨f, hf, hef⟩ := Finset.mem_biUnion.mp hkeep.1
  obtain ⟨hij, _, _, _, hif, hjf, _, _⟩ := f.positive_edge_side
    G.normalized.no_three_collinear (i, j) hef
  have hinner := G.inner_boundary_vertices he
  have hn : ¬ G.BoundaryPair i j := by
    rintro ⟨q, hq, hqi, _⟩
    apply hinner.1
    simp only [unitBoundaryCells, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨q, hq, hqi⟩
  obtain ⟨g, hgf, hig, hjg⟩ :=
    (face_pair_boundary_or_second G.normalized f hif hjf hij).resolve_left hn
  have hreverse : (j, i) ∈ g.positiveEdges := by
    rcases (g.positive_edge_iff_pair (i, j) hij).mpr ⟨hig, hjg⟩ with hg | hg
    · exact (hgf (positive_actual_edge_unique G.normalized.distinct
        G.normalized.no_three_collinear G.normalized.no_four_cocircular
        G.normalized.no_boundary_circumcenter g f (i, j) hg hef)).elim
    · exact hg
  have hnot : g ∉ innerVoronoiFaces G.centers := by
    intro hg
    exact hkeep.2 (Finset.mem_biUnion.mpr ⟨g, hg, hreverse⟩)
  have hnot' : ¬ ∀ k ∈ g.val, G.InnerSite k := by rwa [← G.inner_face_iff g]
  push Not at hnot'
  obtain ⟨k, hkg, houter⟩ := hnot'
  have hboundary : k ∈ unitBoundaryCells G.centers := by
    simpa only [InnerSite, not_not] using houter
  obtain ⟨o, ho⟩ := (G.boundary.owner_range k).mp hboundary
  exact ⟨o, g, hig, hjg, by simpa only [ho] using hkg⟩

theorem inner_boundary_common_disk {i j : Fin 17} (he : (i, j) ∈ G.innerBoundary) :
    ∃ p : Point, ρ ^ 2 < sqNorm p ∧
      sqDist (G.centers i) p ≤ ρ ^ 2 ∧ sqDist (G.centers j) p ≤ ρ ^ 2 := by
  obtain ⟨o, f, hi, hj, ho⟩ := G.inner_boundary_support he
  have hsmall : 3 * ρ < 1 := by
    have h := G.radius_upper.trans structuralUpper_lt_third
    linarith
  have hq : sqNorm (G.startAnchor o) = 1 := boundaryPoint_sqNorm _
  have hqb : length (vsub (G.startAnchor o) (G.centers (G.boundary.owner o))) ≤ ρ :=
    G.cell_rod (G.boundary.arc_endpoints o).1
  have hfar := boundary_supported_witness_far hq G.radius_nonneg hsmall hqb
    (G.face_witness_rods f _ ho)
  have rod (k : Fin 17) (hk : k ∈ f.val) : sqDist (G.centers k) f.witness ≤ ρ ^ 2 := by
    have hr := cell_distance_le G.covering (G.face_witness_cell f k hk)
    have heq : sqDist (G.centers k) f.witness = sqDist f.witness (G.centers k) := by
      unfold sqDist
      ring
    rwa [heq]
  exact ⟨f.witness, hfar, rod i hi, rod j hj⟩

theorem inner_boundary_weight_eq_signed {i j : Fin 17} (he : (i, j) ∈ G.innerBoundary) :
    boundaryAngleWeight G.centers (i, j) = signedIncrement (G.centers i) (G.centers j) := by
  have hij := (actualDirectedBoundary_simple G.normalized.no_three_collinear
    (innerVoronoiFaces G.centers)).1 (i, j) he
  obtain ⟨p, hp, hi, hj⟩ := G.inner_boundary_common_disk he
  exact boundaryAngleWeight_eq_signed G.centers (i, j) hij hp hi hj

theorem inner_boundary_segment_nonzero {i j : Fin 17} (he : (i, j) ∈ G.innerBoundary)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    vadd (vsmul (1 - t) (G.centers i)) (vsmul t (G.centers j)) ≠ (0, 0) := by
  obtain ⟨p, hp, hi, hj⟩ := G.inner_boundary_common_disk he
  exact segment_avoids_origin_of_common_disk hp hi hj t ht0 ht1

theorem inner_boundary_vertex_nonzero {i j : Fin 17} (he : (i, j) ∈ G.innerBoundary) :
    G.centers i ≠ (0, 0) := by
  simpa [vadd, vsmul] using G.inner_boundary_segment_nonzero he 0 (by norm_num) (by norm_num)

end PreparedCover

/-- The cycle and supporting BII faces are actual extracted objects. -/
structure SupportedCycle {ρ : ℝ} (G : PreparedCover ρ) where
  cycle : SimpleCycle G.innerBoundary
  support : Fin cycle.length → Fin G.boundary.count
  supportFace : Fin cycle.length → G.Face
  first_mem : ∀ i, cycle.vertex i ∈ (supportFace i).val
  second_mem : ∀ i, cycle.vertex (finRotate cycle.length i) ∈ (supportFace i).val
  owner_mem : ∀ i, G.boundary.owner (support i) ∈ (supportFace i).val
  winding_nonzero : (∑ i : Fin cycle.length,
    signedIncrement (G.centers (cycle.vertex i))
      (G.centers (cycle.vertex (finRotate cycle.length i)))) ≠ 0

/-- The local geometric facts used by capacity estimates.  This record
permits any points and witnesses with the displayed real rods.  The
construction below supplies it from actual supported Voronoi faces. -/
structure LocalCycle {ρ : ℝ} (G : PreparedCover ρ) (k : ℕ) where
  point : Fin k → Point
  point_nonzero : ∀ i, point i ≠ (0, 0)
  support : Fin k → Fin G.boundary.count
  witness : Fin k → Point
  first_rod : ∀ i, length (vsub (witness i) (point i)) ≤ ρ
  second_rod : ∀ i, length (vsub (witness i) (point (finRotate k i))) ≤ ρ
  owner_rod : ∀ i,
    length (vsub (witness i) (G.centers (G.boundary.owner (support i)))) ≤ ρ

theorem PreparedCover.supported_cycle_exists {ρ : ℝ} (G : PreparedCover ρ) :
    Nonempty (SupportedCycle G) := by
  classical
  have hbal : Balanced G.innerBoundary := by
    intro v
    exact actualDirectedBoundary_balanced G.normalized.distinct
      G.normalized.no_three_collinear G.normalized.no_four_cocircular
      G.normalized.no_boundary_circumcenter (innerVoronoiFaces G.centers) v
  obtain ⟨c, hc⟩ := exists_nonzero_weight_cycle G.innerBoundary
    (fun i j => boundaryAngleWeight G.centers (i, j)) hbal G.inner_boundary_angle_nonzero
  have hs (i : Fin c.length) := G.inner_boundary_support (c.edge_mem i)
  choose support face hfirst hsecond howner using hs
  have hsum : (∑ i : Fin c.length, boundaryAngleWeight G.centers
      (c.vertex i, c.vertex (finRotate c.length i))) =
      ∑ i : Fin c.length, signedIncrement (G.centers (c.vertex i))
        (G.centers (c.vertex (finRotate c.length i))) := by
    apply Finset.sum_congr rfl
    intro i _
    exact G.inner_boundary_weight_eq_signed (c.edge_mem i)
  refine ⟨⟨c, support, face, hfirst, hsecond, howner, ?_⟩⟩
  rwa [← hsum]

namespace SupportedCycle
open Geometry.Basic (length vadd vsmul vsub)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

variable {ρ : ℝ} {G : PreparedCover ρ} (S : SupportedCycle G)

def point (i : Fin S.cycle.length) : Point := G.centers (S.cycle.vertex i)
def witness (i : Fin S.cycle.length) : Point := (S.supportFace i).witness

theorem length_ge_three : 3 ≤ S.cycle.length := by
  have hs := actualDirectedBoundary_simple G.normalized.no_three_collinear
    (innerVoronoiFaces G.centers)
  exact S.cycle.length_ge_three (fun x hx => hs.1 (x, x) hx rfl)
    (fun x y hxy => hs.2 (x, y) hxy)

theorem vertex_inner (i : Fin S.cycle.length) : G.InnerSite (S.cycle.vertex i) :=
  (G.inner_boundary_vertices (S.cycle.edge_mem i)).1

theorem length_le_inner : S.cycle.length ≤ G.innerCount := by
  classical
  have hsub : Finset.univ.image S.cycle.vertex ⊆ (unitBoundaryCells G.centers)ᶜ := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_compl.mpr (S.vertex_inner i)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ S.cycle.vertex_injective] at hcard
  simp only [Finset.card_fin, Finset.card_compl, Fintype.card_fin] at hcard
  rw [← G.boundary.count_eq_boundary_card] at hcard
  exact hcard

theorem point_injective : Function.Injective S.point :=
  G.normalized.distinct.comp S.cycle.vertex_injective

theorem point_nonzero (i : Fin S.cycle.length) : S.point i ≠ (0, 0) :=
  G.inner_boundary_vertex_nonzero (S.cycle.edge_mem i)

theorem edge_nonzero (i : Fin S.cycle.length) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    vadd (vsmul (1 - t) (S.point i))
      (vsmul t (S.point (finRotate S.cycle.length i))) ≠ (0, 0) :=
  G.inner_boundary_segment_nonzero (S.cycle.edge_mem i) t ht0 ht1

theorem witness_rods (i : Fin S.cycle.length) :
    length (vsub (S.witness i) (S.point i)) ≤ ρ ∧
    length (vsub (S.witness i) (S.point (finRotate S.cycle.length i))) ≤ ρ ∧
    length (vsub (S.witness i) (G.centers (G.boundary.owner (S.support i)))) ≤ ρ :=
  ⟨G.face_witness_rods _ _ (S.first_mem i), G.face_witness_rods _ _ (S.second_mem i),
    G.face_witness_rods _ _ (S.owner_mem i)⟩

def toLocal : LocalCycle G S.cycle.length where
  point := S.point
  point_nonzero := S.point_nonzero
  support := S.support
  witness := S.witness
  first_rod := fun i => (S.witness_rods i).1
  second_rod := fun i => (S.witness_rods i).2.1
  owner_rod := fun i => (S.witness_rods i).2.2

theorem winding_integral :
    ((∑ i : Fin S.cycle.length, signedIncrement (S.point i)
      (S.point (finRotate S.cycle.length i)) : ℝ) : Real.Angle) = 0 :=
  cycle_sum_coe_eq_zero (finRotate S.cycle.length) S.point S.point_nonzero

/-- Any proved strict one-turn capacity estimate contradicts this genuine
cycle; the integral winding condition is derived, not supplied. -/
theorem excludes_of_capacity
    (h : |∑ i : Fin S.cycle.length, signedIncrement (S.point i)
      (S.point (finRotate S.cycle.length i))| < 2 * Real.pi) : False :=
  S.winding_nonzero (angle_zero_of_abs_lt_two_pi S.winding_integral h)

end SupportedCycle
end
end DiskCovering.N17.Lower.Classification
