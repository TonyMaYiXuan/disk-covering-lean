module

public import DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
public import DiskCovering.N30.Lower.Classification.TwoFanSatellite.Cycle

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFanSatellite
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralPatchIncidence
open DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open scoped Classical
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
noncomputable section

theorem rim_cycle_vertex_image_via_filling {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c)
    (hroot : root.val ∉ shellSites c) (hfillPatch : Fills c (originalBlock root))
    (hcard : 3 ≤ (originalBlock root).card)
    (C : SimpleCycle (rim c (originalBlock root)))
    (hC : rim c (originalBlock root) = C.edges) :
    Finset.univ.image C.vertex = originalBlock root ∩ shellSites c := by
  ext v
  constructor
  · intro hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact (rim_shell_endpoints h root (C.edge_mem i)).1
  · intro hv
    obtain ⟨a, ha | ha⟩ := shell_incident_rim_via_filling h root hroot hfillPatch hcard
      (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2
    · rw [hC] at ha
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg Prod.fst hi⟩
    · rw [hC] at ha
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha
      exact Finset.mem_image.mpr
        ⟨finRotate C.length i, Finset.mem_univ _, congrArg Prod.snd hi⟩

theorem exists_data_via_filling {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c)
    (hroot : root.val ∉ shellSites c) (hfillPatch : Fills c (originalBlock root))
    (hcard : 3 ≤ (originalBlock root).card) : Nonempty (Data c (originalBlock root)) := by
  obtain ⟨C, hC⟩ := exists_rim_cycle_via_filling h root hroot hfillPatch hcard
  have hinside (i : Fin C.length) := rim_inside_face (C.edge_mem i)
  choose inside hinsideQ hinsideEdge using hinside
  have houtside (i : Fin C.length) := rim_outside_face h root (C.edge_mem i)
  choose outside supporter hsupporter houtsideVal houtsideEdge using houtside
  refine ⟨{
    size := C.length
    size_ge_three := C.length_ge_three (rim_no_self c (originalBlock root))
      (fun _ _ hh => rim_no_reverse hh)
    vertex := ⟨C.vertex, C.vertex_injective⟩
    vertex_image := rim_cycle_vertex_image_via_filling h root hroot hfillPatch hcard C hC
    insideFace := inside
    outsideFace := outside
    inside_subset := hinsideQ
    inside_edge := hinsideEdge
    outside_edge := houtsideEdge
    support := supporter
    support_outer := hsupporter
    outside_vertices := houtsideVal
    rim_complete := hC }⟩

end
end DiskCovering.N30.Lower.Classification.TwoFanSatellite
