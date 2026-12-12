module

public import DiskCovering.Geometry.CentralPatch.StarBoundaryCover

@[expose] public section

/-! A compact set whose whole frontier is in a star-shaped region lies
in that region. The compact set need not be connected or a disk. -/
namespace DiskCovering.Geometry.CentralPatch.CompactStarEnclosure
open DiskCovering.Geometry.Basic (blend)
noncomputable section

theorem subset_of_frontier_subset {K D : Set Point} (hK : IsCompact K)
    (m : Point) (hm : m∈D)
    (hstar : ∀x∈D, ∀t : ℝ, 0≤t → t≤1 → blend t x m∈D)
    (hfront : frontier K⊆D) : K⊆D := by
  intro x hx
  by_cases he : x=m
  · simpa only [he] using hm
  obtain ⟨t,ht,hf⟩ := DiskCovering.Geometry.CentralPatch.StarBoundaryCover.ray_frontier hK m x hx he
  have htpos : 0<t := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) ht
  have h := hstar (DiskCovering.Geometry.CentralPatch.StarBoundaryCover.ray m x t) (hfront hf) (1/t)
    (by positivity) ((div_le_iff₀ htpos).mpr (by simpa using ht))
  rwa [DiskCovering.Geometry.CentralPatch.StarBoundaryCover.blend_ray htpos.ne'] at h

end
end DiskCovering.Geometry.CentralPatch.CompactStarEnclosure
