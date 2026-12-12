module

public import DiskCovering.Geometry.CentralPatch.CentralPatchLinkDegree
public import DiskCovering.N30.Lower.Classification.TwoFanSatellite.Links

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFanSatellite
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralPatchIncidence
open DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
open scoped Classical
open DiskCovering.Geometry.CentralPatch.CentralPatchLink
noncomputable section

theorem original_restricted_link_connected_via_filling {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c)
    (hroot : root.val ∉ shellSites c) (hfillPatch : Fills c (originalBlock root))
    (hcard : 2 ≤ (originalBlock root).card)
    {v : Fin n} (hv : v ∈ originalBlock root) :
    (restrictedLink c (originalBlock root) v).Connected := by
  obtain ⟨a, ha, hva⟩ := original_neighbor_exists root hcard hv
  exact restrictedLink_connected_via_filling h root hroot hfillPatch hv ⟨⟨a, hva, ha⟩⟩

theorem original_restricted_degree_pos_via_filling {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c)
    (hroot : root.val ∉ shellSites c) (hfillPatch : Fills c (originalBlock root))
    (hcard : 3 ≤ (originalBlock root).card)
    {v : Fin n} (hv : v ∈ originalBlock root)
    (a : Neighbor c (originalBlock root) v) :
    0 < (restrictedLink c (originalBlock root) v).degree a := by
  obtain ⟨b, hb, hba, hvb⟩ := another_original_neighbor h root hroot hcard
    hv a.property.2 a.property.1
  exact DiskCovering.Geometry.FiniteComplex.FiniteLinkMaxDegree.degree_pos_of_connected _
    (original_restricted_link_connected_via_filling h root hroot hfillPatch (by omega) hv)
    a ⟨b, hvb, hb⟩ (fun he => hba (congrArg Subtype.val he).symm)

theorem shell_restricted_endpoint_via_filling {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c)
    (hroot : root.val ∉ shellSites c) (hfillPatch : Fills c (originalBlock root))
    (hcard : 3 ≤ (originalBlock root).card)
    {v : Fin n} (hv : v ∈ originalBlock root) (hvS : v ∈ shellSites c) :
    ∃ a : Neighbor c (originalBlock root) v,
      (restrictedLink c (originalBlock root) v).degree a = 1 := by
  let Q := originalBlock root
  have hvI := originalBlock_subset root hv
  obtain ⟨o, ho, hvo⟩ := (Finset.mem_filter.mp hvS).2
  obtain ⟨a, ha, hva⟩ := original_neighbor_exists root (by omega) hv
  let S : Finset (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.Neighbor c v) :=
    Finset.univ.filter (fun j => j.val ∈ Q)
  have haS : (⟨a, hva⟩ : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.Neighbor c v) ∈ S := by
    simpa [S, Q] using ha
  have hoS : (⟨o, hvo⟩ : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.Neighbor c v) ∉ S := by
    intro hh
    have hoQ : o ∈ Q := (Finset.mem_filter.mp hh).2
    exact (mem_interiorSites.mp (originalBlock_subset root hoQ)) ho
  obtain ⟨x, hxS, y, hyS, hxy⟩ := DiskCovering.Geometry.FiniteComplex.FiniteLinkMaxDegree.exists_cross_edge
    (activeLink c v) (activeLink_connected h (mem_interiorSites.mp hvI)) S haS hoS
  have hxQ : x.val ∈ Q := (Finset.mem_filter.mp hxS).2
  have hyQ : y.val ∉ Q := by simpa [S] using hyS
  obtain ⟨_, f, hvf, hxf, hyf⟩ := (activeLink_adj_iff x y).mp hxy
  let x' : Neighbor c Q v := ⟨x.val, x.property, hxQ⟩
  let T : Finset (VoronoiFace c) :=
    Finset.univ.filter (fun g => v ∈ g.val ∧ x.val ∈ g.val)
  have hfnot : f ∉ pairFaces c Q v x.val := by
    intro hh
    exact hyQ ((mem_pairFaces.mp hh).1 hyf)
  have hsub : insert f (pairFaces c Q v x.val) ⊆ T := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvf, hxf⟩
    · have hh := mem_pairFaces.mp hg
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh.2⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hfnot] at hc
  have hT : T.card = 2 := interior_pair_faces_card h (mem_interiorSites.mp hvI) x.property
  rw [hT] at hc
  have hp := original_restricted_degree_pos_via_filling h root hroot hfillPatch hcard hv x'
  have hd := restricted_degree_pairFaces h Q v x'
  refine ⟨x', ?_⟩
  change (restrictedLink c Q v).degree x' = 1
  change 0 < (restrictedLink c Q v).degree x' at hp
  change (restrictedLink c Q v).degree x' = (pairFaces c Q v x.val).card at hd
  omega

end
end DiskCovering.N30.Lower.Classification.TwoFanSatellite
