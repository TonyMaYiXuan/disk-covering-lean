module

public import DiskCovering.N28.Lower.B18.K9.Shell.Links
public import DiskCovering.N28.Lower.Classification.ActualWord
public import DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree

@[expose] public section

namespace DiskCovering.N28.Lower.B18.SingleDeep.Links
open Classification.ActualCentral Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Energy.Area.Network
open scoped Classical
noncomputable section

variable {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ} (A : Frame d σ C)

abbrev Mask := K9.Shell.NineShell.Links.Mask
abbrev maskOf := K9.Shell.NineShell.Links.maskOf
abbrev count := K9.Shell.NineShell.Links.count
abbrev neighbor := K9.Shell.NineShell.Links.neighbor
theorem neighbor_maskOf (f : Fin 9 → Bool) (i : Fin 9) : neighbor (maskOf f) i=f i :=
  K9.Shell.NineShell.Links.neighbor_maskOf f i

def site (h9 : A.rim.size=9) (i : Fin 9) := A.rim.vertex (Fin.cast h9.symm i)
def flags (h9 : A.rim.size=9) (i : Fin 9) : Bool :=
  decide (site A h9 i ∈ neighbors d A.root.val)

theorem actual_neighbors (h9 : A.rim.size=9) (hd : (deepSites d).card=1) :
    (Finset.univ.filter (fun i => flags A h9 i=true)).image (site A h9) = neighbors d A.root.val := by
  ext v
  constructor
  · rintro hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    simpa [flags] using (Finset.mem_filter.mp hi).2
  · intro hv
    have hA := mem_neighbors.mp hv
    have hQ := block_deep_neighbors A.root (deep_bypass A.diagram.normalized) (origin_mem A.root) A.rootDeep hA
    have hroot : A.root.val ∈ deepSites d := Finset.mem_sdiff.mpr ⟨A.root.property,A.rootDeep⟩
    have hS : v ∈ shellSites d := by
      by_contra h
      have hdv : v ∈ deepSites d := Finset.mem_sdiff.mpr ⟨originalBlock_subset A.root hQ,h⟩
      obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hd
      rw [hz,Finset.mem_singleton] at hroot hdv
      exact hA.1 (hroot.trans hdv.symm)
    have hmem := Finset.mem_inter.mpr ⟨hQ,hS⟩
    rw [← A.rim.vertex_image] at hmem
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hmem
    let i : Fin 9 := Fin.cast h9 k
    have he : site A h9 i=v := by simpa [site,i] using hk
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [flags,he,hv]⟩,he⟩

end
end DiskCovering.N28.Lower.B18.SingleDeep.Links
