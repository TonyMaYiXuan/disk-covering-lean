module

public import DiskCovering.N27.Lower.Classification.CliqueFaces
public import DiskCovering.N27.Lower.Classification.ActualFaces

@[expose] public section

/-! Exact induced-link counts in any finite injective atlas containing
all actual neighbors of one nonowner.  Atlas entries need not themselves
be neighbors.  Actual adjacency and the same original three-clique face
theorem determine every link edge; no proposed cyclic star is an input. -/
namespace DiskCovering.N27.Classification.ActualNeighborAtlas

open UnitDiskVoronoi VoronoiInteriorLink
open scoped Classical
noncomputable section
variable {R : ℝ} {n : ℕ} (C : ActualCompetitor R)
variable (x : Fin C.siteCount) (v : Fin n → Fin C.siteCount)

def neighbors : Finset (Fin n) := Finset.univ.filter (fun a => VoronoiAdjacent C.centers x (v a))
def linkNeighbors (a : Fin n) : Finset (Fin n) :=
  (neighbors C x v).filter (fun b => VoronoiAdjacent C.centers (v a) (v b))

@[simp] theorem mem_neighbors (a : Fin n) :
    a∈neighbors C x v ↔ VoronoiAdjacent C.centers x (v a) := by
  simp only [neighbors,Finset.mem_filter,Finset.mem_univ,true_and]

theorem neighbors_image
    (hcover : ∀ y,VoronoiAdjacent C.centers x y → ∃ a,v a=y) :
    (neighbors C x v).image v=InteriorVoronoiDegree.neighbors C.centers x := by
  ext y
  constructor
  · rintro hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
    simpa only [InteriorVoronoiDegree.neighbors,Finset.mem_filter,Finset.mem_univ,true_and]
      using (mem_neighbors C x v a).mp ha
  · intro hy
    have hadj : VoronoiAdjacent C.centers x y := by
      simpa only [InteriorVoronoiDegree.neighbors,Finset.mem_filter,Finset.mem_univ,true_and] using hy
    obtain ⟨a,rfl⟩ := hcover y hadj
    exact Finset.mem_image.mpr ⟨a,(mem_neighbors C x v a).mpr hadj,rfl⟩

theorem neighbors_card (hinj : Function.Injective v)
    (hcover : ∀ y,VoronoiAdjacent C.centers x y → ∃ a,v a=y) :
    (neighbors C x v).card=(InteriorVoronoiDegree.neighbors C.centers x).card := by
  rw [← neighbors_image C x v hcover,Finset.card_image_of_injective _ hinj]

theorem neighbors_card_ge_four (hx : x∉C.owners) (hinj : Function.Injective v)
    (hcover : ∀ y,VoronoiAdjacent C.centers x y → ∃ a,v a=y) :
    4≤(neighbors C x v).card := by
  rw [neighbors_card C x v hinj hcover]
  exact C.nonowner_degree (TwoLayerBoundaryCount.mem_interiorSites.mpr hx)

def lift (a : Fin n) (ha : a∈neighbors C x v) : Neighbor C.centers x :=
  ⟨v a,(mem_neighbors C x v a).mp ha⟩

theorem linkNeighbors_image
    (hcover : ∀ y,VoronoiAdjacent C.centers x y → ∃ a,v a=y)
    (a : Fin n) (ha : a∈neighbors C x v) :
    ((activeLink C.centers x).neighborFinset (lift C x v a ha)).image Subtype.val=
      (linkNeighbors C x v a).image v := by
  ext y
  constructor
  · rintro hy
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
    have hlink := ((activeLink C.centers x).mem_neighborFinset _ _).mp hq
    obtain ⟨b,hb⟩ := hcover q.val q.property
    refine Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨?_,?_⟩,hb⟩
    · apply (mem_neighbors C x v b).mpr
      rw [hb]
      exact q.property
    · rw [hb]
      exact (activeLink_edge_sites C.prepared.normalizedCover hlink).2.2
  · rintro hy
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    have hb' := Finset.mem_filter.mp hb
    let q := lift C x v b hb'.1
    refine Finset.mem_image.mpr ⟨q,?_,rfl⟩
    apply ((activeLink C.centers x).mem_neighborFinset _ _).mpr
    apply (activeLink_adj_iff (lift C x v a ha) q).mpr
    obtain ⟨f,hf⟩ := C.clique_has_actual_face ((mem_neighbors C x v a).mp ha) hb'.2
      (voronoiDualGraph_symmetric C.centers ((mem_neighbors C x v b).mp hb'.1))
    refine ⟨?_,f,?_,?_,?_⟩
    · intro h
      exact hb'.2.1 (congrArg Subtype.val h)
    · rw [hf];simp
    · rw [hf];simp [lift]
    · rw [hf];simp [q,lift]

theorem linkNeighbors_card (hx : x∉C.owners) (hinj : Function.Injective v)
    (hcover : ∀ y,VoronoiAdjacent C.centers x y → ∃ a,v a=y)
    (a : Fin n) (ha : a∈neighbors C x v) : (linkNeighbors C x v a).card=2 := by
  calc
    _ = ((linkNeighbors C x v a).image v).card := (Finset.card_image_of_injective _ hinj).symm
    _ = (((activeLink C.centers x).neighborFinset (lift C x v a ha)).image Subtype.val).card :=
      congrArg Finset.card (linkNeighbors_image C x v hcover a ha).symm
    _ = (activeLink C.centers x).degree (lift C x v a ha) := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective,
        SimpleGraph.card_neighborFinset_eq_degree]
    _ = 2 := activeLink_degree_two C.prepared.normalizedCover hx _

end
end DiskCovering.N27.Classification.ActualNeighborAtlas
