module

public import DiskCovering.Geometry.CentralPatch.CentralPatchBoundaryData
public import DiskCovering.Geometry.Basic.SignedAngle
public import DiskCovering.Geometry.Radial.BoundaryFaceOrientation
public import DiskCovering.Geometry.FiniteComplex.FiniteBoundaryPartition

@[expose] public section

/-!
Winding of one actual Voronoi face partition. Exterior vertices must lie
strictly outside the covering radius; this is supplied by each consumer.
No containment assumption on all deep sites is built into the common layer.
All faces, edge orientations and witnesses belong to the same normalized cover.
-/
namespace DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPatchWinding
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation CentralPatch.CentralPatchBoundary CentralPatch.CentralBarrier
open Radial.UnitDiskVoronoi.RadialBoundaryCycle
open Rod.TwoLayerBoundaryCount FiniteComplex.FiniteLinkEuler
open FiniteComplex.FiniteBoundaryIntegral Radial.BoundaryFaceOrientation
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {c : Fin n → Point} {r : ℝ}

def exteriorFaces (c : Fin n → Point) (Q : Finset (Fin n)) :
    Finset (VoronoiFace c) := Finset.univ.filter (fun f => ¬f.val ⊆ Q)

theorem face_turn_zero (h : Radial.RadialNormalization.NormalizedCover c r)
    (f : VoronoiFace c) (hout : ∀ i ∈ f.val, r < length (c i)) :
    (∑ e ∈ directedEdges (positiveTriangle f), Basic.SignedAngle.turn (c e.1) (c e.2)) = 0 := by
  let t := positiveTriangle f
  have ht := positiveTriangle_valid h f
  have ha : t.a ∈ f.val := by
    rw [← positiveTriangle_vertices f]
    simp [t, FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have hb : t.b ∈ f.val := by
    rw [← positiveTriangle_vertices f]
    simp [t, FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have hc : t.c ∈ f.val := by
    rw [← positiveTriangle_vertices f]
    simp [t, FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have hzero := Basic.SignedAngle.triangle_turn_zero_of_common_witness
    (w := f.witness) h.covering.1 (hout _ ha) (hout _ hb) (hout _ hc)
    (cell_distance_le h.covering (f.witness_mem h.no_three_collinear _ ha))
    (cell_distance_le h.covering (f.witness_mem h.no_three_collinear _ hb))
    (cell_distance_le h.covering (f.witness_mem h.no_three_collinear _ hc))
  have hAB : (t.a,t.b) ≠ (t.b,t.c) := fun he => ht.1.1 (congrArg Prod.fst he)
  have hAC : (t.a,t.b) ≠ (t.c,t.a) := fun he => ht.2.2.1 (congrArg Prod.fst he).symm
  have hBC : (t.b,t.c) ≠ (t.c,t.a) := fun he => ht.2.1.1 (congrArg Prod.fst he)
  change (∑ e ∈ directedEdges t, Basic.SignedAngle.turn (c e.1) (c e.2)) = 0
  simpa only [directedEdges, Finset.sum_insert, Finset.mem_insert,
    Finset.mem_singleton, hAB, hAC, hBC, or_self, not_false_eq_true,
    Finset.sum_singleton, Prod.fst, Prod.snd, add_assoc] using hzero

theorem edge_turn_antisymm (h : Radial.RadialNormalization.NormalizedCover c r)
    (F : Finset (VoronoiFace c)) (hout : ∀ f ∈ F, ∀ i ∈ f.val, r < length (c i))
    (e : Fin n × Fin n) (he : e ∈ allEdges F (fun f => directedEdges (positiveTriangle f))) :
    Basic.SignedAngle.turn (c e.1) (c e.2) + Basic.SignedAngle.turn (c e.2) (c e.1) = 0 := by
  obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp he
  obtain ⟨d,hd,ha,hb,_,_,_,_⟩ := directed_edge_owners h f hef
  have hh := Basic.SignedAngle.turn_antisymm_of_common_witness (w := f.witness) h.covering.1
    (hout f hf _ ha) (hout f hf _ hb)
    (cell_distance_le h.covering (f.witness_mem h.no_three_collinear _ ha))
    (cell_distance_le h.covering (f.witness_mem h.no_three_collinear _ hb))
  linarith

theorem boundary_turn_zero (h : Radial.RadialNormalization.NormalizedCover c r)
    (F : Finset (VoronoiFace c)) (hout : ∀ f ∈ F, ∀ i ∈ f.val, r < length (c i)) :
    (∑ e ∈ boundaryEdges F (fun f => directedEdges (positiveTriangle f)),
      Basic.SignedAngle.turn (c e.1) (c e.2)) = 0 := by
  apply boundary_sum_zero
  · intro f hf g hg e hef heg
    exact directed_edge_unique h f g e hef heg
  · exact edge_turn_antisymm h F hout
  · exact fun f hf => face_turn_zero h f (hout f hf)

theorem face_partition (Q : Finset (Fin n)) :
    faces c Q ∪ exteriorFaces c Q = (Finset.univ : Finset (VoronoiFace c)) := by
  ext f
  simp [faces, exteriorFaces]
  exact Classical.em _

theorem edges_disjoint (h : Radial.RadialNormalization.NormalizedCover c r) (Q : Finset (Fin n)) :
    Disjoint (allEdges (faces c Q) (fun f => directedEdges (positiveTriangle f)))
      (allEdges (exteriorFaces c Q) (fun f => directedEdges (positiveTriangle f))) := by
  apply Finset.disjoint_left.mpr
  intro e heF heG
  obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp heF
  obtain ⟨g,hg,heg⟩ := Finset.mem_biUnion.mp heG
  have hfg := directed_edge_unique h f g e hef heg
  subst g
  exact (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hf).2

theorem rim_reverse_exterior {Q : Finset (Fin n)} (hQI : Q ⊆ interiorSites c)
    (D : Data c Q) {e : Fin n × Fin n} (he : e ∈ rim c Q) :
    e.swap ∈ allEdges (exteriorFaces c Q) (fun f => directedEdges (positiveTriangle f)) := by
  rw [D.rim_complete] at he
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  apply Finset.mem_biUnion.mpr
  exact ⟨D.outsideFace i,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.outside_not_subset hQI i⟩, D.outside_edge i⟩

theorem exterior_boundary_partition (h : Radial.RadialNormalization.NormalizedCover c r)
    (hr : r < 1/2) (C : BoundaryCycle c)
    {Q : Finset (Fin n)} (hQI : Q ⊆ interiorSites c) (D : Data c Q) :
    boundaryEdges (exteriorFaces c Q) (fun f => directedEdges (positiveTriangle f)) =
      outerEdges C ∪ (rim c Q).image Prod.swap ∧
    Disjoint (outerEdges C) ((rim c Q).image Prod.swap) := by
  have hp := boundary_partition (faces c Q) (exteriorFaces c Q)
    (fun f => directedEdges (positiveTriangle f)) (edges_disjoint h Q)
    (fun _ he => rim_reverse_exterior hQI D he)
  rw [face_partition Q, full_boundary_eq_outer C h hr] at hp
  exact hp

theorem central_boundary_turn_one (h : Radial.RadialNormalization.NormalizedCover c r)
    (hr : r < 1/2) (C : BoundaryCycle c)
    {Q : Finset (Fin n)} (hQI : Q ⊆ interiorSites c) (D : Data c Q)
    (hout : ∀ f ∈ exteriorFaces c Q, ∀ i ∈ f.val, r < length (c i)) :
    (∑ i : Fin D.size, Basic.SignedAngle.turn (c (D.vertex i))
      (c (D.vertex (finRotate D.size i)))) = 1 := by
  let v : Fin n × Fin n → ℝ := fun e => Basic.SignedAngle.turn (c e.1) (c e.2)
  have hreverse : (∑ e ∈ (rim c Q).image Prod.swap, v e) = -(∑ e ∈ rim c Q, v e) := by
    calc
      _ = ∑ e ∈ rim c Q, v e.swap := by
        rw [Finset.sum_image]
        exact fun _ _ _ _ hab => Prod.swap_injective hab
      _ = ∑ e ∈ rim c Q, -v e := by
        apply Finset.sum_congr rfl
        intro e he
        have hh := edge_turn_antisymm h (exteriorFaces c Q) hout e.swap
          (rim_reverse_exterior hQI D he)
        change v e.swap + v e = 0 at hh
        linarith
      _ = -(∑ e ∈ rim c Q, v e) := Finset.sum_neg_distrib _
  have houtside : (∑ e ∈ outerEdges C, v e) = 1 := outer_turn_one C h hr
  have hzero := boundary_turn_zero h (exteriorFaces c Q) hout
  change (∑ e ∈ boundaryEdges (exteriorFaces c Q)
    (fun f => directedEdges (positiveTriangle f)), v e) = 0 at hzero
  have hp := exterior_boundary_partition h hr C hQI D
  rw [hp.1, Finset.sum_union hp.2, houtside, hreverse] at hzero
  have hrim : (∑ e ∈ rim c Q, v e) = 1 := by linarith
  rw [D.rim_complete, Finset.sum_image] at hrim
  · exact hrim
  · exact fun _ _ _ _ hij => D.vertex.injective (congrArg Prod.fst hij)

end
end DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPatchWinding
