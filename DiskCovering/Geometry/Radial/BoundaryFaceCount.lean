module

public import DiskCovering.Geometry.Radial.BoundaryFaceOrientation
public import DiskCovering.Geometry.CentralPatch.CentralPatchEuler

@[expose] public section

/-!
The complete actual Voronoi diagram has F+B+2=2n.  Its free directed
edges have already been identified with the genuine boundary-owner cycle.
Every actual adjacency has an actual face; the resulting one/two-face
incidence is then combined with the actual Voronoi Euler relation.
-/

namespace DiskCovering.Geometry.Radial.BoundaryFaceOrientation
open DiskCovering.Geometry.Basic (unitDisk_iff)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.RadialNormalization
open UnitDiskVoronoi.RadialBoundaryCycle UnitDiskVoronoi.RadialBoundaryVertices
open CentralPatch.CentralPatchBoundary CentralPatch.CentralPatchIncidence DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling
open FiniteComplex.FiniteBoundaryIntegral DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical BigOperators
noncomputable section

/-- Each original adjacency has an original face.  At a shared-segment
endpoint, an interior triple is already a face; a circle endpoint extends
to an interior triple by the actual normalized covering geometry. -/
theorem edge_has_face {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (hr : r < 1/2) (e : Edge c) :
    ∃ f : VoronoiFace c, e.src ∈ f.val ∧ e.dst ∈ f.val := by
  have hadj := e.adjacent
  obtain ⟨p, _, hps, hpt, hp, _⟩ := shared_pair_cell_extrema_are_boundary_or_face
    c h.distinct h.no_three_collinear e.src_ne_dst hadj.2
  rcases hp with hp | ⟨f, hfs, hft, _⟩
  · obtain ⟨w, k, _, hks, hkt, hws, hwt, hwk⟩ :=
      boundary_switch_has_inner_triple h hr e.src_ne_dst hp hps hpt
    obtain ⟨f, hf, _⟩ := triple_voronoi_tie_mem_faces c h.no_three_collinear
      e.src_ne_dst hkt.symm hks.symm hws hwt hwk
    exact ⟨f, by rw [hf]; simp, by rw [hf]; simp⟩
  · exact ⟨f, hfs, hft⟩

theorem full_rim_eq_outer {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c r) (hr : r < 1/2) :
    rim c Finset.univ = outerEdges C := by
  simpa [rim, faces] using full_boundary_eq_outer C h hr

theorem full_boundary_pairs_card {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c r) (hr : r < 1/2) :
    (CentralPatch.CentralPatchEuler.boundaryPairs c Finset.univ).card = C.count := by
  have he (i : Fin C.count) : (C.owner i, C.owner (C.next i)) ∈ rim c Finset.univ := by
    rw [full_rim_eq_outer C h hr]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hinj : Function.Injective
      (fun i : Fin C.count => ({C.owner i, C.owner (C.next i)} : Finset (Fin n))) := by
    intro i j hij
    exact C.owner_injective
      (rim_order_of_edge_eq h (he i) (he j) (Subtype.ext hij)).1
  rw [CentralPatch.CentralPatchEuler.boundaryPairs, full_rim_eq_outer C h hr,
    outerEdges, Finset.image_image]
  change (Finset.univ.image (fun i : Fin C.count =>
    ({C.owner i, C.owner (C.next i)} : Finset (Fin n)))).card = C.count
  rw [Finset.card_image_of_injective _ hinj]
  simp

theorem full_edge_incidence {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (hr : r < 1/2)
    (e : Finset (Fin n)) (he : e ∈ CentralPatch.CentralPatchEuler.edges c Finset.univ) :
    ((CentralPatch.CentralPatchEuler.faceSets c Finset.univ).filter (fun f => e ⊆ f)).card =
      if e ∈ CentralPatch.CentralPatchEuler.boundaryPairs c Finset.univ then 1 else 2 := by
  let E : Edge c := ⟨e, (Finset.mem_filter.mp he).1⟩
  obtain ⟨f, hfs, hft⟩ := edge_has_face h hr E
  have hne : (pairFaces c Finset.univ E.src E.dst).Nonempty :=
    ⟨f, mem_pairFaces.mpr ⟨Finset.subset_univ _, hfs, hft⟩⟩
  have hc := (CentralPatch.CentralPatchEuler.pair_count_eq Finset.univ E).trans
    (pair_card h E.src_ne_dst hne)
  simpa only [← CentralPatch.CentralPatchEuler.mem_boundaryPairs h Finset.univ E] using hc

/-- The actual full face count, with the boundary counted by its original
owner cycle rather than an external combinatorial boundary table. -/
theorem face_count {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c r) (hr : r < 1/2) :
    (voronoiFaces c).card + C.count + 2 = 2 * n := by
  let i : Fin n := C.owner ⟨0, C.count_pos⟩
  let : NeZero n := ⟨by have hi := i.isLt; omega⟩
  have hunit (j : Fin n) : inUnitDisk (c j) := by
    apply (unitDisk_iff _).mpr
    nlinarith [h.radial_wall j, sq_nonneg r]
  have hEuler := voronoi_dual_euler c hunit h.no_four_cocircular
  have he : (n : ℤ) - ((CentralPatch.CentralPatchEuler.edges c Finset.univ).card : ℤ) +
      ((CentralPatch.CentralPatchEuler.faceSets c Finset.univ).card : ℤ) = 1 := by
    simpa [CentralPatch.CentralPatchEuler.edges, CentralPatch.CentralPatchEuler.faceSets] using hEuler
  have hc := FiniteComplex.FiniteFaceCount.face_count_from_euler n
    (CentralPatch.CentralPatchEuler.edges c Finset.univ) (CentralPatch.CentralPatchEuler.faceSets c Finset.univ)
    (CentralPatch.CentralPatchEuler.boundaryPairs c Finset.univ)
    (fun _ he => CentralPatch.CentralPatchEuler.edge_card_two he)
    (fun _ hf => CentralPatch.CentralPatchEuler.face_card_three hf)
    (fun _ hf e hef hcard => CentralPatch.CentralPatchEuler.face_pair_mem_edges hf e hef hcard)
    (CentralPatch.CentralPatchEuler.boundaryPairs_subset h Finset.univ)
    (full_edge_incidence h hr) he
  rw [full_boundary_pairs_card C h hr] at hc
  simpa [CentralPatch.CentralPatchEuler.faceSets] using hc


end
end DiskCovering.Geometry.Radial.BoundaryFaceOrientation
