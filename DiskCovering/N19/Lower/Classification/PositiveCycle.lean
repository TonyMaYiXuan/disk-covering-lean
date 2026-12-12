module

public import DiskCovering.N19.Lower.Classification.OriginGenericity
public import DiskCovering.Geometry.Radial.BoundaryFaceOrientation
public import DiskCovering.Geometry.CentralPatch.CentralPatchRim
public import DiskCovering.Energy.SupportCapacity.ComplexVectorAngle

@[expose] public section

/-!
An actual supported positive circle extracted from the complete III face
boundary.  The full face boundary winds once, every discarded mixed face
has zero signed turn by its true common witness, and a balanced positive
edge family contains a positive simple cycle.  The source edges and their
outside BII faces retain the original site and face labels throughout.
-/

namespace DiskCovering.N19.Lower.Classification.PositiveCycle
open Root (radius)
open Geometry.Basic (PreparedRadialCover cross length sqNorm sqNorm_pos vsub)
open Geometry.Radial (sqDist_swap)
open Geometry.UnitDiskVoronoi (cell_distance_le unitBoundaryCells)

open DiskCovering.N19.Lower.Classification.Model Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.FiniteComplex.FiniteBoundaryIntegral Geometry.FiniteComplex.FiniteDirectedCycles
open Geometry.CentralPatch.CentralPatchBoundary
open scoped BigOperators
noncomputable section

/-- Positive, rather than merely nonzero, total weight is inherited by one
simple cycle.  Removing a nonpositive cycle only increases the remainder. -/
theorem exists_positive_weight_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (w : V → V → ℝ)
    (hbal : Balanced E) (hsum : 0 < ∑ e ∈ E, w e.1 e.2) :
    ∃ c : SimpleCycle E, 0 < ∑ i : Fin c.length,
      w (c.vertex i) (c.vertex (finRotate c.length i)) := by
  classical
  revert hbal hsum
  induction E using Finset.strongInduction with
  | H E ih =>
      intro hbal hsum
      have hne : E.Nonempty := by
        by_contra he
        have hempty := Finset.not_nonempty_iff_eq_empty.mp he
        simp [hempty] at hsum
      obtain ⟨c⟩ := exists_simpleCycle hbal hne
      by_cases hc : 0 < ∑ i : Fin c.length,
          w (c.vertex i) (c.vertex (finRotate c.length i))
      · exact ⟨c, hc⟩
      · have hnonpos : (∑ e ∈ c.edges, w e.1 e.2) ≤ 0 := by
          rw [Geometry.FiniteComplex.FiniteDirectedCycles.SimpleCycle.edges, Finset.sum_image c.edge_map_injective.injOn]
          exact le_of_not_gt hc
        have hrest : 0 < ∑ e ∈ E \ c.edges, w e.1 e.2 := by
          rw [Finset.sum_sdiff_eq_sub c.edges_subset]
          linarith
        obtain ⟨d, hd⟩ := ih (E \ c.edges)
          (Finset.sdiff_ssubset c.edges_subset c.edges_nonempty)
          (balanced_sdiff hbal c.balanced c.edges_subset) hrest
        exact ⟨⟨d.length, d.length_pos, d.vertex, d.vertex_injective,
          fun i => (Finset.mem_sdiff.mp (d.edge_mem i)).1⟩, hd⟩

private theorem site_length_pos {n : ℕ} {c : Fin n → Point}
    (hzero : ∀ i, c i ≠ (0, 0)) (i : Fin n) : 0 < length (c i) :=
  Real.sqrt_pos.mpr (sqNorm_pos _ (hzero i))

theorem turn_antisymm_of_origin_generic {n : ℕ} {c : Fin n → Point}
    (hline : ∀ i j, i ≠ j → orientation (0, 0) (c i) (c j) ≠ 0)
    {i j : Fin n} (hij : i ≠ j) :
    Geometry.Basic.SignedAngle.turn (c i) (c j) + Geometry.Basic.SignedAngle.turn (c j) (c i) = 0 := by
  have hcross : cross (c i) (c j) ≠ 0 := by
    simpa only [orientation, cross, sub_zero] using hline i j hij
  have hswap : cross (c j) (c i) = -cross (c i) (c j) := by
    dsimp [cross]
    ring
  unfold Geometry.Basic.SignedAngle.turn Geometry.Basic.SignedAngle.value
  rw [hswap, Geometry.Basic.VectorAngle.angle_symm (c j) (c i)]
  by_cases h : 0 ≤ cross (c i) (c j)
  · have hn : ¬ 0 ≤ -cross (c i) (c j) := by
      have hp : 0 < cross (c i) (c j) := by
        rcases lt_or_eq_of_le h with hp | heq
        · exact hp
        · exact False.elim (hcross heq.symm)
      linarith
    simp [h, hn, neg_div]
  · have hn : 0 ≤ -cross (c i) (c j) := by linarith
    simp [h, hn, neg_div]

/-- A mixed actual face has zero turn because its circumcenter is farther
than ρ from zero.  The radius bound is obtained by TWO real rods from the
same boundary contact, not by an enclosing-disk surrogate. -/
theorem mixed_face_turn_zero {n : ℕ} {ρ : ℝ} (C : PreparedRadialCover n ρ)
    (hρ : ρ < radius) (hzero : ∀ i, C.center i ≠ (0, 0))
    (f : VoronoiFace C.center) (hnot : ¬ f.val ⊆ interiorSites C.center) :
    (∑ e ∈ directedEdges (positiveTriangle f),
      Geometry.Basic.SignedAngle.turn (C.center e.1) (C.center e.2)) = 0 := by
  classical
  obtain ⟨i, hif, hiout⟩ := Finset.not_subset.mp hnot
  have hiB : i ∈ unitBoundaryCells C.center := by
    by_contra hi
    exact hiout (mem_interiorSites.mpr hi)
  obtain ⟨q, hq, hqi⟩ := (Finset.mem_filter.mp hiB).2
  have hqb : length (vsub q (C.center i)) ≤ ρ :=
    length_le_radius_of_sqDist_le C.cover.1 (cell_distance_le C.cover hqi)
  have hwb : length (vsub f.witness (C.center i)) ≤ ρ :=
    length_le_radius_of_sqDist_le C.cover.1 (C.toPreparedCover.faceWitness_rods f hif)
  have hw : ρ ^ 2 < sqNorm f.witness :=
    Geometry.Basic.AngleIncrement.boundary_supported_witness_far hq C.cover.1
      (by linarith [DiskCovering.N19.Lower.Classification.PreparedGeometry.radius_lt_one_third]) hqb hwb
  let t := positiveTriangle f
  have ht := positiveTriangle_valid C.normalizedCover f
  have hab : t.a ≠ t.b := ht.1.1
  have hbc : t.b ≠ t.c := ht.2.1.1
  have hca : t.c ≠ t.a := ht.2.2.1
  have ha : t.a ∈ f.val := by
    rw [← positiveTriangle_vertices f]
    simp [t, Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have hb : t.b ∈ f.val := by
    rw [← positiveTriangle_vertices f]
    simp [t, Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have hc : t.c ∈ f.val := by
    rw [← positiveTriangle_vertices f]
    simp [t, Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have hrod (j : Fin C.m) (hj : j ∈ f.val) :
      sqDist (C.center j) f.witness ≤ ρ ^ 2 := by
    rw [sqDist_swap]
    exact C.toPreparedCover.faceWitness_rods f hj
  have hsum := Geometry.Basic.AngleIncrement.triangle_signedIncrement_zero hw
    (hrod t.a ha) (hrod t.b hb) (hrod t.c hc)
  have hturn (a b : Fin C.m) : Geometry.Basic.SignedAngle.turn (C.center a) (C.center b) =
      Geometry.Basic.AngleIncrement.signedIncrement (C.center a) (C.center b) / (2 * Real.pi) := by
    rw [Geometry.Basic.SignedAngle.turn, DiskCovering.Energy.SupportCapacity.AngleIncrement.signed_value_eq_increment
      (site_length_pos hzero a) (site_length_pos hzero b)]
  have hsum' : Geometry.Basic.SignedAngle.turn (C.center t.a) (C.center t.b) +
      Geometry.Basic.SignedAngle.turn (C.center t.b) (C.center t.c) +
      Geometry.Basic.SignedAngle.turn (C.center t.c) (C.center t.a) = 0 := by
    simp only [hturn, ← add_div, hsum, zero_div]
  change (∑ e ∈ directedEdges t,
    Geometry.Basic.SignedAngle.turn (C.center e.1) (C.center e.2)) = 0
  simpa [directedEdges, hab, hbc, hca, Ne.symm hab, Ne.symm hbc, Ne.symm hca,
    Prod.mk.injEq, add_assoc] using hsum'

/-- The rim of ALL actual III faces has one full positive turn, even when
that rim has several components or repeated vertices. -/
theorem inner_rim_turn_one {n : ℕ} {ρ : ℝ} (C : PreparedRadialCover n ρ)
    (hρ : ρ < radius) (hzero : ∀ i, C.center i ≠ (0, 0))
    (hline : ∀ i j, i ≠ j → orientation (0, 0) (C.center i) (C.center j) ≠ 0) :
    (∑ e ∈ rim C.center (interiorSites C.center),
      Geometry.Basic.SignedAngle.turn (C.center e.1) (C.center e.2)) = 1 := by
  classical
  let P := C.boundaryCycle (by linarith [DiskCovering.N19.Lower.Classification.PreparedGeometry.radius_lt_one_third])
  let weight : Fin C.m × Fin C.m → ℝ := fun e =>
    Geometry.Basic.SignedAngle.turn (C.center e.1) (C.center e.2)
  let edges := fun f : VoronoiFace C.center => directedEdges (positiveTriangle f)
  have hanti (F : Finset (VoronoiFace C.center))
      (e : Fin C.m × Fin C.m) (he : e ∈ allEdges F edges) :
      weight e + weight e.swap = 0 := by
    obtain ⟨f, _hf, hef⟩ := Finset.mem_biUnion.mp he
    obtain ⟨_, _, _, _, hne, _⟩ := directed_edge_owners C.normalizedCover f hef
    exact turn_antisymm_of_origin_generic hline hne
  have hunique (F : Finset (VoronoiFace C.center)) :
      ∀ f ∈ F, ∀ g ∈ F, ∀ e, e ∈ edges f → e ∈ edges g → f = g := by
    intro f _ g _ e hf hg
    exact directed_edge_unique C.normalizedCover f g e hf hg
  have hfull : (∑ f : VoronoiFace C.center, ∑ e ∈ edges f, weight e) = 1 := by
    rw [sum_faces_eq_boundary Finset.univ edges weight (hunique _) (hanti _)]
    rw [Geometry.Radial.BoundaryFaceOrientation.full_boundary_eq_outer P C.normalizedCover
      (by linarith [DiskCovering.N19.Lower.Classification.PreparedGeometry.radius_lt_one_third])]
    exact Geometry.Radial.BoundaryFaceOrientation.outer_turn_one P C.normalizedCover
      (by linarith [DiskCovering.N19.Lower.Classification.PreparedGeometry.radius_lt_one_third])
  have hretain : (∑ f ∈ faces C.center (interiorSites C.center),
      ∑ e ∈ edges f, weight e) =
      ∑ f : VoronoiFace C.center, ∑ e ∈ edges f, weight e := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro f _hf hnot
    apply mixed_face_turn_zero C hρ hzero f
    intro hsub
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩)
  change (∑ e ∈ boundaryEdges (faces C.center (interiorSites C.center)) edges,
    weight e) = 1
  rw [← sum_faces_eq_boundary _ edges weight (hunique _) (hanti _), hretain, hfull]

/-- An exposed III edge has a genuine BII face on its other side.  The
proof uses the actual second-face theorem and all interior labels, so no
abstract exterior triangulation or guessed supporting owner is introduced. -/
theorem inner_rim_support {n : ℕ} {ρ : ℝ} (C : PreparedRadialCover n ρ)
    {a b : Fin C.m} (he : (a, b) ∈ rim C.center (interiorSites C.center)) :
    ∃ g : VoronoiFace C.center, ∃ o : Fin C.m,
      o ∈ unitBoundaryCells C.center ∧ g.val = {a, b, o} ∧
        (b, a) ∈ directedEdges (positiveTriangle g) := by
  classical
  obtain ⟨haI, _hbI, _habAdj⟩ := rim_endpoints C.normalizedCover he
  obtain ⟨f, _hfI, hfe⟩ := rim_inside_face he
  obtain ⟨_, _, haf, hbf, hab, _⟩ := directed_edge_owners C.normalizedCover f hfe
  obtain ⟨g, hgf, hag, hbg⟩ := Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_edge_second_face
    C.normalizedCover (mem_interiorSites.mp haI) f haf hbf hab
  have hge : (b, a) ∈ directedEdges (positiveTriangle g) := by
    rcases (directed_or_swap_iff (Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.center)
      (positiveTriangle g) (positiveTriangle_valid C.normalizedCover g) a b).mpr
      ⟨hab, by simpa only [positiveTriangle_vertices] using hag,
        by simpa only [positiveTriangle_vertices] using hbg⟩ with hg | hg
    · exact False.elim (hgf (directed_edge_unique C.normalizedCover g f (a, b) hg hfe))
    · exact hg
  have hgnot : ¬ g.val ⊆ interiorSites C.center := by
    intro hgI
    exact (Finset.mem_filter.mp he).2 (Finset.mem_biUnion.mpr
      ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgI⟩, hge⟩)
  obtain ⟨o, hog, hoa, hob⟩ := Geometry.UnitDiskVoronoi.face_exists_third_label g a b
  have hgval : g.val = {a, b, o} :=
    face_vertices_of_three C.normalizedCover g hab hoa.symm hob.symm hag hbg hog
  have hoB : o ∈ unitBoundaryCells C.center := by
    by_contra ho
    have hoI := mem_interiorSites.mpr ho
    apply hgnot
    rw [hgval]
    have hends := rim_endpoints C.normalizedCover he
    simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, hends.1, hends.2.1, hoI]
  exact ⟨g, o, hoB, hgval, hge⟩

theorem positive_integral_winding {n k : ℕ} {c : Fin n → Point}
    (v : Fin k → Fin n) (hzero : ∀ i, c i ≠ (0, 0))
    (hpos : 0 < ∑ j : Fin k, Geometry.Basic.SignedAngle.turn (c (v j)) (c (v (finRotate k j)))) :
    ∃ w : ℕ, 0 < w ∧
      (∑ j : Fin k, Geometry.Basic.AngleIncrement.signedIncrement (c (v j))
        (c (v (finRotate k j)))) = 2 * Real.pi * (w : ℝ) := by
  have hturn (i j : Fin n) : Geometry.Basic.SignedAngle.turn (c i) (c j) =
      Geometry.Basic.AngleIncrement.signedIncrement (c i) (c j) / (2 * Real.pi) := by
    rw [Geometry.Basic.SignedAngle.turn, DiskCovering.Energy.SupportCapacity.AngleIncrement.signed_value_eq_increment
      (site_length_pos hzero i) (site_length_pos hzero j)]
  simp_rw [hturn] at hpos
  rw [← Finset.sum_div] at hpos
  have hpi : 0 < 2 * Real.pi := by positivity
  have hpositive := (div_pos_iff_of_pos_right hpi).mp hpos
  obtain ⟨w, hw⟩ := Real.Angle.coe_eq_zero_iff.mp
    (Geometry.Basic.AngleIncrement.cycle_sum_coe_eq_zero (finRotate k) (fun j => c (v j))
      (fun j => hzero (v j)))
  rw [zsmul_eq_mul] at hw
  have hwprod : 0 < (w : ℝ) * (2 * Real.pi) := by rw [hw]; exact hpositive
  have hwR : (0 : ℝ) < (w : ℝ) := (mul_pos_iff_of_pos_right hpi).mp hwprod
  have hwZ : (0 : ℤ) < w := by exact_mod_cast hwR
  have hwN : 0 < w.toNat := by omega
  have hcast : ((w.toNat : ℕ) : ℝ) = (w : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hwZ.le
  refine ⟨w.toNat, hwN, ?_⟩
  rw [hcast]
  nlinarith

/-- Actual positive supported circle; its vertex count is bounded by the
number of actual interior sites, with no padding or assumed filling. -/
theorem exists_supported_positive_cycle {n : ℕ} {ρ : ℝ}
    (C : PreparedRadialCover n ρ) (hρ : ρ < radius)
    (hzero : ∀ i, C.center i ≠ (0, 0))
    (hline : ∀ i j, i ≠ j → orientation (0, 0) (C.center i) (C.center j) ≠ 0) :
    ∃ d : SimpleCycle (rim C.center (interiorSites C.center)),
      3 ≤ d.length ∧ d.length ≤ (interiorSites C.center).card ∧
      (∃ w : ℕ, 0 < w ∧
        (∑ j : Fin d.length, Geometry.Basic.AngleIncrement.signedIncrement (C.center (d.vertex j))
          (C.center (d.vertex (finRotate d.length j)))) = 2 * Real.pi * (w : ℝ)) ∧
      ∀ j : Fin d.length, ∃ g : VoronoiFace C.center, ∃ o : Fin C.m,
        o ∈ unitBoundaryCells C.center ∧
        g.val = {d.vertex j, d.vertex (finRotate d.length j), o} ∧
        (d.vertex (finRotate d.length j), d.vertex j) ∈ directedEdges (positiveTriangle g) := by
  classical
  have htotal := inner_rim_turn_one C hρ hzero hline
  obtain ⟨d, hpositive⟩ := exists_positive_weight_cycle
    (rim C.center (interiorSites C.center))
    (fun a b => Geometry.Basic.SignedAngle.turn (C.center a) (C.center b))
    (rim_balanced C.normalizedCover _) (by rw [htotal]; norm_num)
  have hthree : 3 ≤ d.length := d.length_ge_three
    (rim_no_self C.center _) (fun _ _ he => rim_no_reverse he)
  have himage : Finset.univ.image d.vertex ⊆ interiorSites C.center := by
    intro i hi
    obtain ⟨j, _hj, rfl⟩ := Finset.mem_image.mp hi
    exact (rim_endpoints C.normalizedCover (d.edge_mem j)).1
  have hcard : d.length ≤ (interiorSites C.center).card := by
    have h := Finset.card_le_card himage
    simpa only [Finset.card_image_of_injective _ d.vertex_injective,
      Finset.card_univ, Fintype.card_fin] using h
  refine ⟨d, hthree, hcard, positive_integral_winding d.vertex hzero hpositive, ?_⟩
  intro j
  exact inner_rim_support C (d.edge_mem j)

end
end DiskCovering.N19.Lower.Classification.PositiveCycle
