module

public import DiskCovering.Geometry.CentralPatch.CentralPatchBoundaryData

@[expose] public section

/-! The supporter of an actual central rim edge is determined by the
original face family.  No supplied planar embedding, face multiplicity
bound, or source-role assertion is used. -/
namespace DiskCovering.N30.Lower.Geometry.CentralPatchSupportUnique
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical
noncomputable section

theorem outside_eq_of_face {n : Nat} {c : Fin n → Point}
    {Q : Finset (Fin n)} {r : ℝ}
    (h : DiskCovering.Geometry.Radial.RadialNormalization.NormalizedCover c r)
    (hQI : Q ⊆ interiorSites c) (D : Data c Q) (i : Fin D.size)
    (f : VoronoiFace c) {o : Fin n} (ho : o ∈ unitBoundaryCells c)
    (ha : D.vertex i ∈ f.val)
    (hb : D.vertex (finRotate D.size i) ∈ f.val) (hof : o ∈ f.val) :
    f = D.outsideFace i := by
  rcases (directed_or_swap_iff (siteGraph c) (positiveTriangle f)
    (positiveTriangle_valid h f) _ _).mpr
    ⟨D.consecutive_ne h i,
      by simpa only [positiveTriangle_vertices] using ha,
      by simpa only [positiveTriangle_vertices] using hb⟩ with hf | hf
  · have he := directed_edge_unique h f (D.insideFace i) _ hf (D.inside_edge i)
    have hi : o ∈ interiorSites c := hQI (D.inside_subset i (he ▸ hof))
    exact False.elim ((mem_interiorSites.mp hi) ho)
  · exact directed_edge_unique h f (D.outsideFace i) _ hf (D.outside_edge i)

theorem support_eq_of_face {n : Nat} {c : Fin n → Point}
    {Q : Finset (Fin n)} {r : ℝ}
    (h : DiskCovering.Geometry.Radial.RadialNormalization.NormalizedCover c r)
    (hQI : Q ⊆ interiorSites c) (D : Data c Q) (i : Fin D.size)
    (f : VoronoiFace c) {o : Fin n} (ho : o ∈ unitBoundaryCells c)
    (ha : D.vertex i ∈ f.val)
    (hb : D.vertex (finRotate D.size i) ∈ f.val) (hof : o ∈ f.val) :
    o = D.support i := by
  have he := outside_eq_of_face h hQI D i f ho ha hb hof
  rw [he,D.outside_vertices] at hof
  have hna : o ≠ D.vertex i := by
    intro hh
    exact (mem_interiorSites.mp (hQI (Finset.mem_inter.mp (D.vertex_mem i)).1)) (hh ▸ ho)
  have hnb : o ≠ D.vertex (finRotate D.size i) := by
    intro hh
    exact (mem_interiorSites.mp (hQI (Finset.mem_inter.mp (D.vertex_mem _)).1)) (hh ▸ ho)
  simpa only [Finset.mem_insert,Finset.mem_singleton,hna,hnb,false_or] using hof


end
end DiskCovering.N30.Lower.Geometry.CentralPatchSupportUnique
