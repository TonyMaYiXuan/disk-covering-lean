module

public import DiskCovering.N19.Lower.Classification.InnerTopology
public import DiskCovering.N19.Lower.Classification.PositiveCycle
public import DiskCovering.N19.Lower.Geometry.TriangleOriginWinding

@[expose] public section

/-!
The strict origin face is selected from the ORIGINAL complete III face
table.  Finite cancellation transfers the actual circle's positive winding
to an actual triangle, then its own three vectors supply positive weights.
-/

namespace DiskCovering.N19.Lower.Classification.OriginFace
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Basic (cross length sqNorm_pos)

open DiskCovering.N19.Lower.Classification.Model DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators
noncomputable section

theorem sites_nonzero {ρ : ℝ} (raw : RawCircle ρ) (i : Fin (raw.B + raw.I)) :
    raw.sites i ≠ (0, 0) := by
  let : Nontrivial (Fin (raw.B + raw.I)) := Fin.nontrivial_iff_two_le.mpr
    (by have := raw.boundary_min; omega)
  obtain ⟨j, hj⟩ := exists_ne i
  intro hi
  have h := raw.origin_off_lines i j hj.symm
  rw [hi] at h
  simp [orientation] at h

theorem sites_length_pos {ρ : ℝ} (raw : RawCircle ρ) (i : Fin (raw.B + raw.I)) :
    0 < length (raw.sites i) := Real.sqrt_pos.mpr (sqNorm_pos _ (sites_nonzero raw i))

theorem sites_cross_ne {ρ : ℝ} (raw : RawCircle ρ)
    {i j : Fin (raw.B + raw.I)} (hij : i ≠ j) : cross (raw.sites i) (raw.sites j) ≠ 0 := by
  simpa only [orientation, cross, sub_zero] using raw.origin_off_lines i j hij

theorem inner_turn_positive {ρ : ℝ} (raw : RawCircle ρ) (hall : raw.k = raw.I) :
    0 < ∑ f ∈ DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces raw.sites (interiorSites raw.sites),
      ∑ e ∈ directedEdges (positiveTriangle f),
        DiskCovering.Geometry.Basic.SignedAngle.turn (raw.sites e.1) (raw.sites e.2) := by
  classical
  let fs := DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces raw.sites (interiorSites raw.sites)
  let edges := fun f : VoronoiFace raw.sites => directedEdges (positiveTriangle f)
  let weight := fun e : Fin (raw.B + raw.I) × Fin (raw.B + raw.I) =>
    DiskCovering.Geometry.Basic.SignedAngle.turn (raw.sites e.1) (raw.sites e.2)
  have hunique : ∀ f ∈ fs, ∀ g ∈ fs, ∀ e, e ∈ edges f → e ∈ edges g → f = g := by
    intro f _ g _ e hf hg
    exact directed_edge_unique (DiskCovering.N19.Lower.Classification.RawGeometry.normalized raw) f g e hf hg
  have hanti : ∀ e ∈ allEdges fs edges, weight e + weight e.swap = 0 := by
    intro e he
    obtain ⟨f, _hf, hef⟩ := Finset.mem_biUnion.mp he
    obtain ⟨_, _, _, _, hne, _⟩ := directed_edge_owners (DiskCovering.N19.Lower.Classification.RawGeometry.normalized raw) f hef
    exact DiskCovering.N19.Lower.Classification.PositiveCycle.turn_antisymm_of_origin_generic raw.origin_off_lines hne
  have hcancel := sum_faces_eq_boundary fs edges weight hunique hanti
  have hrim : (∑ e ∈ DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim raw.sites (interiorSites raw.sites),
      weight e) = ∑ j : Fin raw.k,
        DiskCovering.Geometry.Basic.SignedAngle.turn (raw.cycleNode j) (raw.cycleNode (raw.next j)) := by
    rw [DiskCovering.N19.Lower.Classification.InnerTopology.rim_complete raw hall, DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.SimpleCycle.edges,
      Finset.sum_image (DiskCovering.N19.Lower.Classification.RawGeometry.cycle raw).edge_map_injective.injOn]
    apply Finset.sum_congr rfl
    intro j _
    change DiskCovering.Geometry.Basic.SignedAngle.turn (raw.sites (raw.cycleSiteIndex j))
        (raw.sites (raw.cycleSiteIndex (finRotate raw.k j))) =
      DiskCovering.Geometry.Basic.SignedAngle.turn (raw.sites (raw.cycleSiteIndex j))
        (raw.sites (raw.cycleSiteIndex (raw.next j)))
    rw [DiskCovering.N19.Lower.Classification.RawGeometry.next_eq_rotate raw j]
  have hturn (j : Fin raw.k) :
      DiskCovering.Geometry.Basic.SignedAngle.turn (raw.cycleNode j) (raw.cycleNode (raw.next j)) =
        DiskCovering.Geometry.Basic.AngleIncrement.signedIncrement (raw.cycleNode j) (raw.cycleNode (raw.next j)) /
          (2 * Real.pi) := by
    change DiskCovering.Geometry.Basic.SignedAngle.turn (raw.sites (raw.cycleSiteIndex j))
        (raw.sites (raw.cycleSiteIndex (raw.next j))) =
      DiskCovering.Geometry.Basic.AngleIncrement.signedIncrement (raw.sites (raw.cycleSiteIndex j))
        (raw.sites (raw.cycleSiteIndex (raw.next j))) / (2 * Real.pi)
    rw [DiskCovering.Geometry.Basic.SignedAngle.turn, DiskCovering.Energy.SupportCapacity.AngleIncrement.signed_value_eq_increment
      (sites_length_pos raw (raw.cycleSiteIndex j))
      (sites_length_pos raw (raw.cycleSiteIndex (raw.next j)))]
  have hc : (∑ j : Fin raw.k, DiskCovering.Geometry.Basic.SignedAngle.turn (raw.cycleNode j)
      (raw.cycleNode (raw.next j))) = (raw.winding : ℝ) := by
    simp_rw [hturn]
    rw [← Finset.sum_div]
    change (∑ j : Fin raw.k, Complex.arg
      (toComplex (raw.cycleNode (raw.next j)) / toComplex (raw.cycleNode j))) /
        (2 * Real.pi) = _
    have hcycle : (∑ j : Fin raw.k, Complex.arg
        (toComplex (raw.cycleNode (raw.next j)) / toComplex (raw.cycleNode j))) =
        2 * Real.pi * (raw.winding : ℝ) := by
      simpa only [Model.RawCircle.cycleNode, Model.RawCircle.cycleSiteIndex, Model.RawCircle.next] using raw.cycle_turn
    rw [hcycle]
    field_simp [Real.pi_ne_zero]
  change 0 < ∑ f ∈ fs, ∑ e ∈ edges f, weight e
  rw [hcancel]
  change 0 < ∑ e ∈ DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim raw.sites (interiorSites raw.sites), weight e
  rw [hrim, hc]
  exact_mod_cast raw.winding_pos

theorem origin_face {ρ : ℝ} (raw : RawCircle ρ) (hall : raw.k = raw.I) :
    ∃ f ∈ innerFaces raw.faces, ∃ l₁ l₂ l₃ : ℝ,
      0 < l₁ ∧ 0 < l₂ ∧ 0 < l₃ ∧ l₁ + l₂ + l₃ = 1 ∧
        l₁ * (raw.sites f.1).1 + l₂ * (raw.sites f.2.1).1 +
          l₃ * (raw.sites f.2.2).1 = 0 ∧
        l₁ * (raw.sites f.1).2 + l₂ * (raw.sites f.2.1).2 +
          l₃ * (raw.sites f.2.2).2 = 0 := by
  classical
  have hpositive := inner_turn_positive raw hall
  have hex : ∃ f ∈ DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces raw.sites (interiorSites raw.sites),
      0 < ∑ e ∈ directedEdges (positiveTriangle f),
        DiskCovering.Geometry.Basic.SignedAngle.turn (raw.sites e.1) (raw.sites e.2) := by
    by_contra! hn
    have hnonpos := Finset.sum_nonpos hn
    linarith
  obtain ⟨f, hf, hft⟩ := hex
  let t := positiveTriangle f
  have ht := positiveTriangle_valid (DiskCovering.N19.Lower.Classification.RawGeometry.normalized raw) f
  have hab := ht.1.1
  have hbc := ht.2.1.1
  have hca := ht.2.2.1
  have hturn : 0 < DiskCovering.Geometry.Basic.SignedAngle.value (raw.sites t.a) (raw.sites t.b) +
      DiskCovering.Geometry.Basic.SignedAngle.value (raw.sites t.b) (raw.sites t.c) +
      DiskCovering.Geometry.Basic.SignedAngle.value (raw.sites t.c) (raw.sites t.a) := by
    have hs : 0 < (DiskCovering.Geometry.Basic.SignedAngle.value (raw.sites t.a) (raw.sites t.b) +
        DiskCovering.Geometry.Basic.SignedAngle.value (raw.sites t.b) (raw.sites t.c) +
        DiskCovering.Geometry.Basic.SignedAngle.value (raw.sites t.c) (raw.sites t.a)) / (2 * Real.pi) := by
      simpa [t, directedEdges, DiskCovering.Geometry.Basic.SignedAngle.turn, hab, hbc, hca,
        Ne.symm hab, Ne.symm hbc, Ne.symm hca, Prod.mk.injEq, add_assoc, ← add_div]
        using hft
    exact (div_pos_iff_of_pos_right (by positivity : 0 < 2 * Real.pi)).mp hs
  obtain ⟨lam, hlam, hsum, hx, hy⟩ := DiskCovering.N19.Lower.Geometry.TriangleOriginWinding.positive_turn_barycentric
    (sites_nonzero raw t.a) (sites_nonzero raw t.b) (sites_nonzero raw t.c)
    (sites_cross_ne raw hab) (sites_cross_ne raw hbc) (sites_cross_ne raw hca) hturn
  have hmem : DiskCovering.N19.Lower.Classification.FaceTable.triple f ∈ innerFaces raw.faces := by
    rw [DiskCovering.N19.Lower.Classification.RawGeometry.faces_eq raw, DiskCovering.N19.Lower.Classification.FaceTable.innerFaces_image (DiskCovering.N19.Lower.Classification.RawGeometry.interior_iff raw)]
    exact Finset.mem_image.mpr ⟨f, hf, rfl⟩
  have h0 := hlam 0
  have h1 := hlam 1
  have h2 := hlam 2
  simp [Fin.sum_univ_succ] at hsum hx hy
  refine ⟨DiskCovering.N19.Lower.Classification.FaceTable.triple f, hmem, ?_⟩
  by_cases hp : 0 < orient (raw.sites (f.labels 0)) (raw.sites (f.labels 1))
      (raw.sites (f.labels 2))
  · simp only [t, positiveTriangle, ite_eq_left hp] at hx hy
    exact ⟨lam 0, lam 1, lam 2, h0, h1, h2,
      by simpa only [add_assoc] using hsum,
      by simpa only [DiskCovering.N19.Lower.Classification.FaceTable.triple, add_assoc] using hx,
      by simpa only [DiskCovering.N19.Lower.Classification.FaceTable.triple, add_assoc] using hy⟩
  · simp only [t, positiveTriangle, ite_eq_right hp] at hx hy
    refine ⟨lam 0, lam 2, lam 1, h0, h2, h1, ?_, ?_, ?_⟩
    · linarith only [hsum]
    · dsimp [DiskCovering.N19.Lower.Classification.FaceTable.triple]
      linarith only [hx]
    · dsimp [DiskCovering.N19.Lower.Classification.FaceTable.triple]
      linarith only [hy]

end
end DiskCovering.N19.Lower.Classification.OriginFace
