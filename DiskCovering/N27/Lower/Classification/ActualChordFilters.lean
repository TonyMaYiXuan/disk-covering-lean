module

public import DiskCovering.N27.Lower.Classification.CentralBlockIncidence
public import DiskCovering.N27.Lower.Classification.CliqueFaces

@[expose] public section

/-! A necessary subnet used by the original `possible_chords` filter.
An actual non-rim central edge already has two ORIGINAL block faces.
Consequently no owner can be adjacent to both endpoints: its three-clique
would supply a third original face. No outer triangulation or annulus
enumeration is assumed by this argument. -/
namespace DiskCovering.N27.Classification.ActualCompetitor

open UnitDiskVoronoi CentralPatchBoundary CentralPatchIncidence
open CentralBlockLabels TwoLayerBoundaryCount
open scoped Classical
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

/-- Two block faces saturate the actual pair incidence. Every third label
of a true three-clique on this pair therefore lies in the same block. -/
theorem clique_third_mem_block_of_two_faces {a b o : Fin C.siteCount}
    (hab : VoronoiAdjacent C.centers a b)
    (hbo : VoronoiAdjacent C.centers b o)
    (hoa : VoronoiAdjacent C.centers o a)
    (hfaces : (pairFaces C.centers C.block a b).card = 2) : o ∈ C.block := by
  by_contra ho
  let f := C.cliqueFace hab hbo hoa
  have hf : f.val = {a,b,o} := C.cliqueFace_labels hab hbo hoa
  have hfnot : f ∉ pairFaces C.centers C.block a b := by
    intro hm
    exact ho ((mem_pairFaces.mp hm).1 (by rw [hf]; simp))
  have hsub : insert f (pairFaces C.centers C.block a b) ⊆
      pairFaces C.centers Finset.univ a b := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · apply mem_pairFaces.mpr
      exact ⟨Finset.subset_univ _, by rw [hf]; simp, by rw [hf]; simp⟩
    · obtain ⟨_,ha,hb⟩ := mem_pairFaces.mp hg
      exact mem_pairFaces.mpr ⟨Finset.subset_univ _,ha,hb⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hfnot,hfaces] at hc
  have hb : (pairFaces C.centers Finset.univ a b).card ≤ 2 :=
    C.pair_card_le_two Finset.univ hab.1
  omega

/-- This is phrased on the unchanged central enumeration, not on a
necessary subnet whose degrees or incidences might have decreased. -/
theorem nonrim_common_neighbor_mem_block (D : Data C.centers C.block)
    (hdeep : CentralBarrier.deepSites C.centers ⊆ C.block)
    {i j : Fin (D.size+C.blockDeep.card)} {o : Fin C.siteCount}
    (hij : j ∈ blockNeighbors C D i)
    (hrim : ¬ ((site C D i,site C D j) ∈ rim C.centers C.block ∨
      (site C D j,site C D i) ∈ rim C.centers C.block))
    (hjo : VoronoiAdjacent C.centers (site C D j) o)
    (hoi : VoronoiAdjacent C.centers o (site C D i)) : o ∈ C.block := by
  have hcycle : ¬ ∃ s : Fin D.size,
      (i = s.castAdd C.blockDeep.card ∧
        j = (finRotate D.size s).castAdd C.blockDeep.card) ∨
      (j = s.castAdd C.blockDeep.card ∧
        i = (finRotate D.size s).castAdd C.blockDeep.card) :=
    fun h => hrim ((rim_iff_shell_cycle C D i j).mpr h)
  have hc := common_neighbor_card C D hdeep hij
  rw [ite_eq_right hcycle,common_neighbor_card_eq_pairFaces C D hij] at hc
  exact C.clique_third_mem_block_of_two_faces ((mem_blockNeighbors C D).mp hij) hjo hoi hc

/-- A nonconsecutive actual shell chord cannot have a shared actual
owner. This justifies the shared-owner rejection in all four original
parent generators, with closed Voronoi adjacencies throughout. -/
theorem shell_chord_no_shared_owner (D : Data C.centers C.block)
    (hdeep : CentralBarrier.deepSites C.centers ⊆ C.block)
    (a b : Fin D.size) (hab : VoronoiAdjacent C.centers (D.vertex a) (D.vertex b))
    (habnext : b ≠ finRotate D.size a) (hbanext : a ≠ finRotate D.size b)
    {o : Fin C.siteCount} (ho : o ∈ C.owners)
    (hao : VoronoiAdjacent C.centers (D.vertex a) o)
    (hbo : VoronoiAdjacent C.centers (D.vertex b) o) : False := by
  have hrim : ¬ ((D.vertex a,D.vertex b) ∈ rim C.centers C.block ∨
      (D.vertex b,D.vertex a) ∈ rim C.centers C.block) := by
    rw [D.rim_pair_iff_cycle]
    rintro ⟨s,⟨ha,hb⟩ | ⟨hb,ha⟩⟩
    · have ha' := D.vertex.injective ha
      have hb' := D.vertex.injective hb
      exact habnext (by simpa only [ha'] using hb')
    · have hb' := D.vertex.injective hb
      have ha' := D.vertex.injective ha
      exact hbanext (by simpa only [hb'] using ha')
  have hij : b.castAdd C.blockDeep.card ∈ blockNeighbors C D (a.castAdd C.blockDeep.card) :=
    (mem_blockNeighbors C D).mpr (by simpa only [site_shell] using hab)
  have hoB := C.nonrim_common_neighbor_mem_block D hdeep hij
    (by simpa only [site_shell] using hrim)
    (by simpa only [site_shell] using hbo)
    (by simpa only [site_shell] using hao.symm)
  exact (mem_interiorSites.mp (C.block_subset_nonowners hoB)) ho




end
end DiskCovering.N27.Classification.ActualCompetitor
