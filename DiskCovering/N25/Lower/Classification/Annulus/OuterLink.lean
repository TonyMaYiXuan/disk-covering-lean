module

public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
public import DiskCovering.N25.Lower.Classification.BoundaryArcBounds
public import DiskCovering.N25.Lower.Classification.BoundarySupport

@[expose] public section

/-! Connectivity of the actual outer neighbours at a shell vertex. The only
two deleted vertices of the exterior link are its degree-one rim endpoints. -/

namespace DiskCovering.N25.Lower.Classification.Annulus

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical
noncomputable section

variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock) (i : Fin D.size)

abbrev Neighbor := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.Neighbor C.center C.centralBlock (D.vertex i)

private theorem inner_leaf (v : Neighbor C D i) (hin : v.val ∈ C.centralBlock) :
    ∃ u : Neighbor C D i, ∀ w, (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.link C.center C.centralBlock (D.vertex i)).Adj v w ↔ w=u := by
  let G := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.link C.center C.centralBlock (D.vertex i)
  have hc : 3≤(originalBlock C.originSite).card := by
    have hh := C.central_block_eight
    change 8≤(originalBlock C.originSite).card at hh
    omega
  have hd := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.inner_exterior_neighbor C.normalizedCover C.originSite
    (Finset.mem_sdiff.mp C.originSite_deep).2 C.deep_in_centralBlock hc D i hin v.property
  have degree : G.degree v=1 := by
    rcases hd with h | h
    · have hv : v=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previousNeighbor C.normalizedCover C.originSite D i := Subtype.ext h
      rw [hv]
      exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.degree_previous C.normalizedCover C.originSite D i
    · have hv : v=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.nextNeighbor C.normalizedCover C.originSite D i := Subtype.ext h
      rw [hv]
      exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.degree_next C.normalizedCover C.originSite D i
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp ((G.card_neighborFinset_eq_degree _).trans degree)
  refine ⟨u,fun w => ?_⟩
  change G.Adj v w ↔ w=u
  rw [←G.mem_neighborFinset,hu,Finset.mem_singleton]

private theorem outer_partner {v w : Neighbor C D i}
    (edge : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.link C.center C.centralBlock (D.vertex i)).Adj v w)
    (hin : v.val ∈ C.centralBlock) : w.val ∉ C.centralBlock := by
  intro hw
  obtain ⟨hne,f,outside,hif,hvf,hwf⟩ := (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.link_adj_iff v w).mp edge
  have vne := v.property.1
  have wne := w.property.1
  have vw : v.val≠w.val := fun e => hne (Subtype.ext e)
  have sub : ({D.vertex i,v.val,w.val} : Finset (Fin C.m)) ⊆ f.val := by
    simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro hif ⟨hvf,hwf⟩
  have eqf : ({D.vertex i,v.val,w.val} : Finset (Fin C.m)) = f.val := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [f.card]
    simp [vne,wne,vw]
  apply outside
  rw [←eqf]
  simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using
    And.intro (Finset.mem_inter.mp (D.vertex_mem i)).1 ⟨hin,hw⟩

theorem outer_color (color : Fin C.m → Bool)
    (step : ∀ (v w : Neighbor C D i), v.val ∉ C.centralBlock → w.val ∉ C.centralBlock →
      VoronoiAdjacent C.center v.val w.val → color v.val = color w.val)
    (a b : Neighbor C D i) (ha : a.val ∉ C.centralBlock) (hb : b.val ∉ C.centralBlock) :
    color a.val=color b.val := by
  let G := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.link C.center C.centralBlock (D.vertex i)
  let move (x : Neighbor C D i) : Neighbor C D i :=
    if h : x.val∈C.centralBlock then Classical.choose (inner_leaf C D i x h) else x
  have inner (x y : Neighbor C D i) (hx : x.val∈C.centralBlock) (hxy : G.Adj x y) : move x=y := by
    dsimp only [move]
    rw [dite_eq_left hx]
    exact ((Classical.choose_spec (inner_leaf C D i x hx) y).mp hxy).symm
  have outer (x : Neighbor C D i) (hx : x.val∉C.centralBlock) : move x=x := dite_eq_right hx
  have edge {x y : Neighbor C D i} (hxy : G.Adj x y) : color (move x).val=color (move y).val := by
    by_cases hx : x.val∈C.centralBlock
    · rw [inner x y hx hxy,outer y (outer_partner C D i hxy hx)]
    by_cases hy : y.val∈C.centralBlock
    · rw [inner y x hy hxy.symm,outer x hx]
    rw [outer x hx,outer y hy]
    obtain ⟨hne,f,_,_,hxf,hyf⟩ := (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.link_adj_iff x y).mp hxy
    exact step x y hx hy ⟨fun he => hne (Subtype.ext he),f.witness,
      f.witness_mem C.normalizedCover.no_three_collinear _ hxf,
      f.witness_mem C.normalizedCover.no_three_collinear _ hyf⟩
  have traverse {x y : Neighbor C D i} (p : G.Walk x y) : color (move x).val=color (move y).val := by
    induction p with
    | nil => rfl
    | cons h p ih => exact (edge h).trans ih
  have hc : 3≤(originalBlock C.originSite).card := by
    have hh := C.central_block_eight
    change 8≤(originalBlock C.originSite).card at hh
    omega
  obtain ⟨p⟩ := (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.link_connected C.normalizedCover C.originSite
    (Finset.mem_sdiff.mp C.originSite_deep).2 C.deep_in_centralBlock hc D i).preconnected a b
  simpa only [outer a ha,outer b hb] using traverse p

def endNeighbor (j : Fin D.size) (hi : i=j ∨ i=finRotate D.size j) : Neighbor C D i := by
  have adj : VoronoiAdjacent C.center (D.support j) (D.vertex i) := by
    rcases hi with h | h
    · rw [h]; exact C.central_support_left_adj D _
    · rw [h]; exact C.central_support_right_adj D _
  refine ⟨D.support j,adj.1.symm,D.outsideFace j,D.outside_not_subset (originalBlock_subset C.originSite) j,?_,?_⟩
  · rcases hi with h | h <;> rw [h,D.outside_vertices] <;> simp
  · rw [D.outside_vertices]; simp

theorem supporter_colors (color : Fin C.m → Bool)
    (same : ∀ (v w : Neighbor C D i), v.val ∉ C.centralBlock → w.val ∉ C.centralBlock →
      VoronoiAdjacent C.center v.val w.val → color v.val = color w.val) :
    color (D.support (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D i))=color (D.support i) := by
  have outside (j : Fin D.size) : D.support j ∉ C.centralBlock := fun h =>
    mem_interiorSites.mp (C.centralCutData.interior h) (D.support_outer j)
  exact outer_color C D i color same
    (endNeighbor C D i _ (Or.inr (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.next_previous D i).symm))
    (endNeighbor C D i i (Or.inl rfl)) (outside _) (outside _)

end
end DiskCovering.N25.Lower.Classification.Annulus
