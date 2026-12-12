module

public import DiskCovering.N26.Lower.Classification.CentralBranches
public import DiskCovering.N26.Lower.Classification.ActualWord
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar

@[expose] public section

namespace DiskCovering.N26.Lower.Classification
open DiskCovering.N26.Lower.Exact (workingUpper)
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.Basic (length)

open Geometry.UnitDiskVoronoi Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical BigOperators
noncomputable section

/-- The degree is counted in the original site graph. Every neighbour is
one of the eight specified shell sites. The resulting rim mask can be used
with the degree-specific marked-disk certificate tables. -/
theorem seventeen_deep_mask {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (cap : R≤workingUpper)
    (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle (atCap D cap))) (z : Fin D.m)
    (h8 : C.cycle.length=8) (deep : deepSites D.center={z})
    (shell : Finset.univ.image C.cycle.vertex=shellSites D.center) :
    ∃ mask : Finset (Fin C.cycle.length),
      mask.image C.cycle.vertex=neighbors D.center z ∧
      4≤mask.card ∧ mask.card≤8 ∧
      ∀ i, i∈mask ↔ VoronoiAdjacent D.center z (C.cycle.vertex i) := by
  have hz : z∈deepSites D.center := by rw [deep]; simp
  obtain ⟨zi,zs⟩ := Finset.mem_sdiff.mp hz
  have near : neighbors D.center z ⊆ shellSites D.center := by
    intro x hx
    have rad := mem_neighbors.mp hx
    have inside := deep_neighbor_interior zi zs rad
    by_contra outside
    have hdeep : x∈deepSites D.center := Finset.mem_sdiff.mpr ⟨inside,outside⟩
    rw [deep,Finset.mem_singleton] at hdeep
    exact rad.1 hdeep.symm
  let mask := Finset.univ.filter (fun i => C.cycle.vertex i ∈ neighbors D.center z)
  have eq : mask.image C.cycle.vertex=neighbors D.center z := by
    ext v
    constructor
    · rintro hv
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hi).2
    · intro hv
      obtain ⟨i,_,hiv⟩ := Finset.mem_image.mp (shell.symm ▸ near hv)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hiv.symm ▸ hv⟩,hiv⟩
  have hc : mask.card=(neighbors D.center z).card := by
    rw [←eq,Finset.card_image_of_injective _ C.cycle.vertex_injective]
  refine ⟨mask,eq,?_,?_,?_⟩
  · rw [hc]
    exact interior_degree_at_least_four D.normalizedCover D.prepared.private_points z (mem_interiorSites.mp zi)
  · calc
      _ ≤ Fintype.card (Fin C.cycle.length) := Finset.card_le_univ _
      _ = 8 := by simp [h8]
  · intro i
    rw [show i ∈ mask ↔ C.cycle.vertex i ∈ neighbors D.center z by simp [mask]]
    exact mem_neighbors

/-- In the same diagram, the central root block is all nine interior sites,
with eight rim vertices, one deep site and exactly eight central faces. -/
theorem seventeen_frame_size {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (cap : R≤workingUpper)
    (A : ActualCentral.Frame D.center D.rho D.boundary) (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle (atCap D cap)))
    (hm : D.m=26) (hb : D.B=17) :
    (originalBlock A.root).card=9 ∧ A.rim.size=8 ∧
    (Geometry.CentralPatch.CentralPatchEuler.faceSets D.center (originalBlock A.root)).card=8 := by
  have hQ := ActualCentral.full_at_seventeen D A hb hm
  have hi := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
  change D.B+(interiorSites D.center).card=D.m at hi
  have nine : (originalBlock A.root).card=9 := by rw [hQ]; omega
  obtain ⟨z,hz,_,hc⟩ := seventeen_deep C hm hb
  have hlen := ((shell_cases C hm).2.2.2 hb).1
  have he : (shellSites D.center).card=8 := by
    rw [←hc,Finset.card_image_of_injective _ C.cycle.vertex_injective,Finset.card_univ,Fintype.card_fin,hlen]
  have subset : shellSites D.center ⊆ interiorSites D.center := Finset.filter_subset _ _
  have eq : A.rim.size=8 := by rw [A.rim.size_eq_shell_card,hQ,Finset.inter_eq_right.mpr subset,he]
  exact ⟨nine,eq,by have := A.faces; omega⟩

end
end DiskCovering.N26.Lower.Classification
