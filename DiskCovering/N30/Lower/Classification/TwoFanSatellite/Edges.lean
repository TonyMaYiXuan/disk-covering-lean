module

public import DiskCovering.Geometry.CentralPatch.CentralPatchRim
public import DiskCovering.N30.Lower.Classification.TwoFanSatellite.Propagation

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFanSatellite
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchLink DiskCovering.Geometry.CentralPatch.CentralPatchIncidence
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open scoped Classical
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
noncomputable section

theorem rim_nonempty_via_filling {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c)
    (hroot : root.val ∉ shellSites c) (hfillPatch : Fills c (originalBlock root))
    (hcard : 3 ≤ (originalBlock root).card) : (rim c (originalBlock root)).Nonempty := by
  obtain ⟨a, ha, hva⟩ := original_neighbor_exists root (by omega) (origin_mem root)
  obtain ⟨f, _, _, hfQ⟩ := original_edge_has_face_via_filling h root hroot hfillPatch hcard
    (origin_mem root) ha hva
  have hF : (faces c (originalBlock root)).Nonempty :=
    ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfQ⟩⟩
  obtain ⟨e, he⟩ := free_edge h (faces c (originalBlock root)) hF
  have hp : (faces c (originalBlock root)).filter (fun f => touch f e) =
      pairFaces c (originalBlock root) e.src e.dst := by
    ext g
    simp only [Finset.mem_filter, touch_iff, pairFaces]
  rw [hp] at he
  rcases rim_of_pair_card_one h e.src_ne_dst he with he | he
  · exact ⟨(e.src, e.dst), he⟩
  · exact ⟨(e.dst, e.src), he⟩

theorem shell_incident_rim_via_filling {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c)
    (hroot : root.val ∉ shellSites c) (hfillPatch : Fills c (originalBlock root))
    (hcard : 3 ≤ (originalBlock root).card)
    {v : Fin n} (hv : v ∈ originalBlock root) (hvS : v ∈ shellSites c) :
    ∃ a, (v, a) ∈ rim c (originalBlock root) ∨ (a, v) ∈ rim c (originalBlock root) := by
  obtain ⟨a, ha⟩ := shell_restricted_endpoint_via_filling h root hroot hfillPatch hcard hv hvS
  rw [restricted_degree_pairFaces h] at ha
  exact ⟨a.val, rim_of_pair_card_one h a.property.1.1 ha⟩

end
end DiskCovering.N30.Lower.Classification.TwoFanSatellite
