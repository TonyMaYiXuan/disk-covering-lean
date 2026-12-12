module

public import DiskCovering.N28.Lower.B16.DeepCount
public import DiskCovering.N28.Lower.Classification.ActualCompetitor
public import DiskCovering.N28.Lower.Classification.AttachmentBudget
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique

@[expose] public section

namespace DiskCovering.N28.Lower.B15.Flat
open Geometry.Basic (unitDisk_iff)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier
open Geometry.CentralPatch.CentralPatchEuler Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree B16.DeepCount
open scoped BigOperators Classical

noncomputable section

/-- If all thirteen original interior sites have degree at least six, the
edge budget fills the block and forces a prohibited complete deep subgraph. -/
theorem exclude {c : Fin 28 → Point} {r : ℝ} (A : ActualCompetitor c r)
    (hp : PrivateWitnesses c r) (h15 : A.diagram.cycle.count = 15)
    (hd : ∀ z ∉ unitBoundaryCells c, 6 ≤ (neighbors c z).card) : False := by
  obtain ⟨F⟩ := A.central le_rfl hp
  let C := A.diagram.cycle
  have h := boundary_card_add_interior_card c
  rw [← C.count_eq_boundary_card, h15] at h
  have hI : (interiorSites c).card = 13 := by omega
  have heuler := voronoi_dual_euler c (fun i => (unitDisk_iff _).mpr (by
    nlinarith only [A.normalized.radial_wall i, sq_nonneg r])) A.normalized.no_four_cocircular
  have hfaces := A.face_count
  have he : (voronoiEdges c).card = 66 := by omega
  have hc : 3 ≤ C.count := by change 3 ≤ A.diagram.cycle.count; omega
  have hsum := degree_budget C hc
  rw [he, h15] at hsum
  have h6 := Finset.sum_le_sum (s := interiorSites c) (fun z hz => hd z (mem_interiorSites.mp hz))
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hI] at h6
  have hcut := F.interior_edge_bound
  have hpatch := Geometry.CentralPatch.CentralPatchEuler.edge_count A.normalized F.root F.rootDeep F.deep
    (by have := F.ten; omega) F.rim
  have hpart := Finset.card_sdiff_add_card_eq_card (originalBlock_subset F.root)
  change F.outside.card + (originalBlock F.root).card = (interiorSites c).card at hpart
  rw [hI] at hpart
  have hten := F.ten
  have h8 := F.eight
  have houtside : F.outside.card = 0 := by
    by_contra hne
    have hc : F.outside.card = 1 ∨ F.outside.card = 2 ∨ F.outside.card = 3 := by omega
    rcases hc with hh | hh | hh <;>
      rw [hh] at hcut <;> norm_num [Nat.choose] at hcut <;> omega
  have hsize : (originalBlock F.root).card = 13 := by omega
  have hK : F.rim.size = 8 ∨ F.rim.size = 9 := by
    rw [houtside] at hcut
    norm_num [Nat.choose] at hcut
    omega
  have hdeep := count_patch F
  have hdegree (z) (hz : z ∈ deepSites c) := hd z (mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1)
  have ht := Finset.card_le_card (Finset.filter_subset (fun e => (e ∩ deepSites c).Nonempty) (nonrim F))
  change (touching F).card ≤ (nonrim F).card at ht
  have hsumDeep := incidence_bound F hdegree
  have hrim := count_nonrim F
  have hD4 : 4 ≤ (deepSites c).card := by omega
  have hdouble : double F = (deepSites c).powersetCard 2 := by
    apply Finset.eq_of_subset_of_card_le (double_sub F)
    rw [Finset.card_powersetCard]
    rcases hK with hk | hk
    · have h5 : (deepSites c).card = 5 := by omega
      rw [h5]
      norm_num [Nat.choose]
      omega
    · have h4 : (deepSites c).card = 4 := by omega
      rw [h4]
      norm_num [Nat.choose]
      omega
  let ids : Fin 4 ↪ Fin (deepSites c).card := Fin.castLEEmb hD4
  let deep : Fin (deepSites c).card ≃ ↥(deepSites c) := (deepSites c).equivFin.symm
  let v : Fin 4 ↪ Fin 28 := ids.trans (deep.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩)
  apply Geometry.UnitDiskVoronoi.VoronoiNoFourClique.no_four_clique A.normalized hp v
  intro i j hij
  have hm : ({v i, v j} : Finset (Fin 28)) ∈ double F := by
    rw [hdouble]
    exact Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨(deep (ids i)).property,
      Finset.singleton_subset_iff.mpr (deep (ids j)).property⟩, Finset.card_pair (v.injective.ne hij)⟩
  have hnonrim := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
  exact (pair_mem_voronoiEdges_iff c _ _).mp
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hnonrim).1).1

end
end DiskCovering.N28.Lower.B15.Flat
