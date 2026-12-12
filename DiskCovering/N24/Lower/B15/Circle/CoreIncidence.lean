module

public import DiskCovering.N24.Lower.B15.Circle.CoreLabels
public import DiskCovering.Geometry.CentralPatch.CentralPatchLinkDegree
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
public import DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Circle.CoreIncidence
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open B13.CoreExtension DiskCovering.N24.Lower.B15.Circle.CoreLabels DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open scoped BigOperators Classical
noncomputable section
def incident (P : Family (Fin 9)) (v : Fin 9) := P.filter (fun f=>v∈f.image Prod.fst)
variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : DiskCovering.N24.Lower.B14.CentralGeometry D) (L : Labels D C)

def physical (v : Fin 9) := (original D C).filter (fun f=>L.site v∈f.val)
def whole (v : Fin 9) := Finset.univ.filter (fun f : VoronoiFace D.center=>L.site v∈f.val)

theorem site_mem (v : Fin 9) : L.site v∈originalBlock C.root := by
  rw [←L.image]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem occurs {f : VoronoiFace D.center} (hf : f∈original D C) (v : Fin 9) :
    v∈(encoded D C L f).image Prod.fst ↔ L.site v∈f.val := by
  let s:=positiveTriangle f
  constructor
  · intro h
    obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp h
    have H := (encoded_iff D C L hf e).mp he
    obtain ⟨_,_,a,_,_⟩:= directed_edge_owners D.normalizedCover f H
    exact a
  · intro h
    have H : L.site v∈s.vertices := by rw [positiveTriangle_vertices]; exact h
    have get {a b : Fin D.m} (eq : L.site v=a) (h : (a,b)∈directed D f) :
        v∈(encoded D C L f).image Prod.fst := by
      refine Finset.mem_image.mpr ⟨code D C L (a,b),Finset.mem_image_of_mem _ h,?_⟩
      change index D C L a=v
      rw [←eq,inverse]
    simp only [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices,Finset.mem_insert,Finset.mem_singleton] at H
    rcases H with a|b|c
    · exact get a (show (s.a,s.b)∈directedEdges s from by simp [directedEdges])
    · exact get b (show (s.b,s.c)∈directedEdges s from by simp [directedEdges])
    · exact get c (show (s.c,s.a)∈directedEdges s from by simp [directedEdges])

theorem incidence_card (v : Fin 9) : (incident (family D C L) v).card=(physical D C L v).card := by
  have eq : incident (family D C L) v=(physical D C L v).image (encoded D C L) := by
    ext t
    constructor
    · intro ht
      obtain ⟨orig,hit⟩:=Finset.mem_filter.mp ht
      obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp orig
      exact Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨hf,(occurs D C L hf v).mp hit⟩,rfl⟩
    · intro ht
      obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp ht
      obtain ⟨orig,hit⟩:=Finset.mem_filter.mp hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ orig,(occurs D C L orig v).mpr hit⟩
  rw [eq,Finset.card_image_of_injOn]
  exact (DiskCovering.N24.Lower.B15.Circle.CoreLabels.injOn D C L).mono (Finset.filter_subset _ _)

theorem whole_card (v : Fin 9) : (whole D C L v).card=(neighbors D.center (L.site v)).card := by
  have hi:=originalBlock_subset C.root (site_mem D C L v)
  have H:=incident_card_eq_neighbor_card D.normalizedCover (mem_interiorSites.mp hi)
  change Fintype.card {f : VoronoiFace D.center // L.site v∈f.val}=_ at H
  rwa [Fintype.card_subtype] at H

theorem four (j : Fin 1) :
    4≤(physical D C L (Fin.natAdd 8 j)).card := by
  let v:=Fin.natAdd 8 j
  have dep:=Finset.mem_sdiff.mp (L.deep j)
  have eq : physical D C L v=whole D C L v := by
    ext f
    constructor
    · intro h; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩
    · intro h
      have hf:=(Finset.mem_filter.mp h).2
      have sub:=DiskCovering.Geometry.CentralPatch.CentralPatchLink.deep_face_subset D.normalizedCover C.root (site_mem D C L v) dep.2 f hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub⟩,hf⟩
  change 4≤(physical D C L v).card
  rw [eq,whole_card]
  exact interior_degree_at_least_four D.normalizedCover D.prepared.private_points _ (mem_interiorSites.mp dep.1)


end
end DiskCovering.N24.Lower.B15.Circle.CoreIncidence
