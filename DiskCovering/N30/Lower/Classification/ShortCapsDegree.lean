module

public import DiskCovering.N30.Lower.Classification.ShortCapsBlockTree

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ShortCaps
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification.ShortSeparator DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.CentralPatch.CentralRootBlock
open scoped Classical
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

/-- Original labels on the closed short arc, including its last endpoint. A boundary
owner absent from these labels has a zero seed at its unit switch and no incident
selected triangle. -/
theorem owner_on_closed_arc {i j : Fin D.B} {k : ℕ} (P : Bridge D i (path D i k))
    {f : D.Face} (hf : f∈capFaces D P) (hj : D.boundary.owner j∈f.val) : j∈steps D i (k+1) := by
  by_contra no
  have missing (u : ℕ) (hu : u≤k) : D.boundary.owner j≠D.boundary.owner (path D i u) := by
    intro h
    apply no
    exact Finset.mem_image.mpr ⟨u,Finset.mem_range.mpr (by omega),(D.boundary.owner_injective h).symm⟩
  have hm : D.boundary.owner j≠P.middle := by
    intro h
    exact (Finset.mem_sdiff.mp P.inside).2 (h ▸ D.boundary.owner_boundary j)
  have zero (e : Edge D.center) (he : D.boundary.owner j∈e.val) : edgeCoefficient (coefficients D P) e=0 := by
    rw [cap_edge D P]
    have edge (t : ℕ) (ht : t<k) : e≠outerRod D (path D i t) := by
      intro h; rw [h] at he
      obtain H|H := Finset.mem_insert.mp he
      · exact missing t (by omega) H
      · have h' := Finset.mem_singleton.mp H
        exact missing (t+1) (by omega) (by rwa [path_step])
    have a : e≠edgeOfAdjacent P.left.symm := by
      intro h; rw [h] at he
      rcases Finset.mem_insert.mp he with h|h
      · exact hm h
      · exact missing 0 (by omega) (Finset.mem_singleton.mp h)
    have b : e≠edgeOfAdjacent P.right.symm := by
      intro h; rw [h] at he
      rcases Finset.mem_insert.mp he with h|h
      · exact missing k le_rfl h
      · exact hm (Finset.mem_singleton.mp h)
    have h0 : arcChain D i k e=0 := by
      simp only [arcChain,Finset.sum_apply]
      exact Finset.sum_eq_zero (fun t ht=>ite_eq_right (edge t (Finset.mem_range.mp ht)))
    simp [capChain,h0,atom,a,b]
  exact (Finset.mem_filter.mp hf).2 (boundary_site_faces_zero D.normalizedCover (coefficients D P)
    (D.boundary.owner j) (D.boundary.owner_boundary j) zero f hj)

theorem actual_leaf_degree {p x : Fin D.m} (L : PhysicalLeaf D p x)
    (hB : 16≤D.B ∧ D.B≤18) (hN : D.m≤30) (hU : D.rho<upperRadius) :
    (neighbors D.center x).card=4 ∨ (neighbors D.center x).card=5 := by
  obtain ⟨W,k,P,hm,_,hs,hS⟩ := actual_leaf_cap D L hB hN hU
  have hin : x∈insideSites D P := by rw [hS]; simp
  have sub : neighbors D.center x⊆insert p ((steps D W.a (k+1)).image D.boundary.owner) := by
    intro z hz
    have he := mem_neighbors.mp hz
    by_cases hZ : z∈D.interiorSites
    · exact Finset.mem_insert.mpr (Or.inl (L.only_neighbor z hZ he))
    · obtain ⟨j,hj⟩ := (D.owner_iff z).mp (by simpa [DiskCovering.Geometry.Radial.RadialStrictVoronoiCover.interiorSites] using hZ)
      obtain ⟨f,hxf,hzf⟩ := neighbor_has_face D.normalizedCover (Finset.mem_sdiff.mp L.leaf_mem).2 hz
      have hFin := inside_star D P hin f hxf
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,owner_on_closed_arc D P hFin (hj ▸ hzf),hj⟩)
  have count := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  rw [Finset.card_image_of_injective _ D.boundary.owner_injective,steps_card D W.a (by omega)] at count
  have min := interior_degree_at_least_four D.normalizedCover D.prepared.private_points x
    (Finset.mem_sdiff.mp L.leaf_mem).2
  omega

variable {ρ : ℝ} (M : StrictModel ρ)

/-- All genuinely remaining 16--18-owner original diagrams have a single autonomous
block and at most one singly attached exterior point. At seventeen owners with at most
29 sites and at eighteen owners the block exhausts the whole nonowner set. -/
theorem upper_owner_block_tree (hB : 16≤M.diagram.B ∧ M.diagram.B≤18) (hN : M.diagram.m≤30) :
    (annex M).card≤1 ∧
    (M.diagram.m≤29 ∨ M.diagram.B=18 → originalBlock M.root=M.diagram.interiorSites) ∧
    ∀ x∈annex M,∃ p∈originalBlock M.root, PhysicalLeaf M.diagram p x ∧
       ((neighbors M.diagram.center x).card=4 ∨ (neighbors M.diagram.center x).card=5) := by
  obtain ⟨_,budget⟩ := attachments_budget M hN (by omega) hB.2
  change (annex M).card+12+M.diagram.B≤M.diagram.m at budget
  have hU := M.diagram.rho_lt.trans radius_lt_upperRadius
  by_cases h16 : M.diagram.B=16
  · obtain ⟨hc,hL⟩ := block_tree_sixteen M h16 hN
    refine ⟨hc,?_,?_⟩
    · rintro (hn|hb)
      · exact sixteen_twenty_nine_no_annex M h16 hn
      · omega
    · intro x hx
      obtain ⟨p,hp,L⟩ := hL x hx
      exact ⟨p,hp,L,actual_leaf_degree M.diagram L hB hN hU⟩
  · have hc : (annex M).card≤1 := by omega
    refine ⟨hc,?_,?_⟩
    · intro h
      have he : annex M=∅ := Finset.card_eq_zero.mp (by omega)
      apply Finset.Subset.antisymm (originalBlock_subset M.root)
      intro x hx
      by_contra hn
      have H : x∈annex M := Finset.mem_sdiff.mpr ⟨hx,hn⟩
      rw [he] at H
      exact Finset.notMem_empty _ H
    · intro x hx
      have pos := Finset.card_pos.mpr (show (annex M).Nonempty from ⟨x,hx⟩)
      have h17 : M.diagram.B=17 := by omega
      obtain ⟨p,hp,L⟩ := isolated_annex_leaf M hx (nonowner_connected_seventeen M.diagram h17 hN hU)
        (fun y hy e=>e.1 (Finset.card_le_one_iff.mp hc hx hy))
      exact ⟨p,hp,L,actual_leaf_degree M.diagram L hB hN hU⟩

end
end DiskCovering.N30.Lower.Classification.ShortCaps
