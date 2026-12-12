module

public import DiskCovering.Geometry.CentralPatch.CentralPatchBoundaryData

@[expose] public section

/-! An original central rim edge has exactly one original outer
supporter.  The assertion concerns an actual Voronoi face.  Its positive
orientation either agrees with the inside face, which cannot contain an
outer site, or agrees with the stored outside face. -/
namespace DiskCovering.N23.Lower.Geometry.CentralPatchBoundary
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary (Data)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open scoped Classical
noncomputable section

theorem Data.support_eq_of_outer_face {n : Nat} {c : Fin n → Point}
    {r : ℝ} {Q : Finset (Fin n)} (h : NormalizedCover c r)
    (hQI : Q ⊆ interiorSites c) (D : Data c Q) (i : Fin D.size)
    (f : VoronoiFace c) (o : Fin n) (ho : o ∈ unitBoundaryCells c)
    (hof : o ∈ f.val) (ha : D.vertex i ∈ f.val)
    (hb : D.vertex (finRotate D.size i) ∈ f.val) : D.support i = o := by
  have hor := (directed_or_swap_iff (siteGraph c) (positiveTriangle f)
    (positiveTriangle_valid h f) (D.vertex i)
    (D.vertex (finRotate D.size i))).mpr
      ⟨D.consecutive_ne h i,
        by simpa only [positiveTriangle_vertices] using ha,
        by simpa only [positiveTriangle_vertices] using hb⟩
  rcases hor with hfor | hrev
  · have he : f = D.insideFace i :=
      directed_edge_unique h f (D.insideFace i) _ hfor (D.inside_edge i)
    have hi : o ∈ interiorSites c :=
      hQI (D.inside_subset i (he ▸ hof))
    exact False.elim ((mem_interiorSites.mp hi) ho)
  · have he : f = D.outsideFace i :=
      directed_edge_unique h f (D.outsideFace i) _ hrev (D.outside_edge i)
    have hm : o ∈ ({D.vertex i, D.vertex (finRotate D.size i), D.support i} :
        Finset (Fin n)) := by
      rw [←D.outside_vertices i, ←he]
      exact hof
    rcases Finset.mem_insert.mp hm with heo | hm
    · have hi := hQI (Finset.mem_inter.mp (D.vertex_mem i)).1
      exact False.elim ((mem_interiorSites.mp hi) (heo ▸ ho))
    · rcases Finset.mem_insert.mp hm with heo | hm
      · have hi := hQI (Finset.mem_inter.mp
          (D.vertex_mem (finRotate D.size i))).1
        exact False.elim ((mem_interiorSites.mp hi) (heo ▸ ho))
      · exact (Finset.mem_singleton.mp hm).symm


end
end DiskCovering.N23.Lower.Geometry.CentralPatchBoundary
