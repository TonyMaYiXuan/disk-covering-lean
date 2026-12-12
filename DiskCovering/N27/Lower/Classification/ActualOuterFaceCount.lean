module

public import DiskCovering.N27.Lower.Classification.ActualSectorDisjoint
public import DiskCovering.N27.Lower.Classification.Bundle01

@[expose] public section

/-! Count the ACTUAL selected face families and close the original-face
table. The only central-card input is supplied separately by the four
already classified original central catalogs. All sector disjointness,
zero widths, OII distinctions and outer cardinalities are proved here. -/
namespace DiskCovering.N27.Lower.Classification.ActualOuterFaceCount

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.N27.Lower.Classification.SupportRunOrder DiskCovering.N27.Lower.Classification.ActualShellOuterLink DiskCovering.N27.Lower.Classification.ActualSectorFilling DiskCovering.N27.Lower.Classification.ActualSectorFaceData
open DiskCovering.N27.Lower.Classification.ActualSectorIncidence DiskCovering.N27.Lower.Classification.ActualSectorDisjoint DiskCovering.N27.Lower.Classification.ActualOuterData
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R) (D : Data C.centers C.block)
local instance : NeZero D.size := ⟨by have := D.size_ge_three; omega⟩
variable (L : ActualSupportLift C D)

theorem sector_face_subset
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block)
    (j : Fin D.size) {f : C.Face} (hf : f ∈ sectorFaces C D L j) :
    f.val ⊆ carrier C D L j := by
  by_cases hw : 0 < width C D L j
  · rw [sectorFaces,ite_eq_left hw] at hf
    exact filled_face_subset_carrier C D L j hp ha hdeep f (Finset.mem_filter.mp hf).2
  · simp only [sectorFaces,ite_eq_right hw,Finset.notMem_empty] at hf

theorem sector_faces_card
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block)
    (j : Fin D.size) : (sectorFaces C D L j).card = width C D L j := by
  by_cases hw : 0 < width C D L j
  · let A : Finset ↥(triangles C D L j) := Finset.univ.filter
      (fun t => t.val ∈ selected C D L j)
    have hA : A.image Subtype.val = selected C D L j := by
      ext t
      constructor
      · intro ht
        obtain ⟨t',ht',rfl⟩ := Finset.mem_image.mp ht
        exact (Finset.mem_filter.mp ht').2
      · intro ht
        let t' : ↥(triangles C D L j) := ⟨t,selected_subset C D L j ht⟩
        exact Finset.mem_image.mpr ⟨t',Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩,rfl⟩
    have hcard : A.card = (selected C D L j).card := by
      rw [←hA,Finset.card_image_of_injective _ Subtype.val_injective]
    have hn := DiskCovering.N27.Lower.Classification.ActualSectorLabels.count_bounds C D L j hp hw
    have hcat := (actual_catalan_and_all_oi C D L j hp ha hdeep hw).1
    have hc := DiskCovering.N27.Lower.Classification.OuterFanGrammar.catalog_card hn.1 hn.2 (selected C D L j) hcat
    have hselected : (selected C D L j).card = width C D L j := by
      change (selected C D L j).card+2=1+(width C D L j+1) at hc
      omega
    rw [sector_faces_eq_selected_image C D L hp ha hdeep j hw,
      Finset.card_image_of_injective _ (face_injective C D L j)]
    exact hcard.trans hselected
  · have hw0 : width C D L j = 0 := by omega
    rw [sectorFaces,ite_eq_right hw,Finset.card_empty]
    exact hw0.symm

theorem carriers_inter_subset (j k : Fin D.size) (hjk : j ≠ k) :
    carrier C D L j ∩ carrier C D L k ⊆ ownerArc C D L j ∩ ownerArc C D L k := by
  intro v hv
  have hvj := (Finset.mem_inter.mp hv).1
  have hvk := (Finset.mem_inter.mp hv).2
  rcases Finset.mem_insert.mp hvj with rfl | hvj
  · have he := (block_mem_carrier_iff C D L k
      (Finset.mem_inter.mp (D.vertex_mem j)).1).mp hvk
    exact False.elim (hjk (D.vertex.injective he))
  · rcases Finset.mem_insert.mp hvk with rfl | hvk
    · have hn := mem_interiorSites.mp (C.block_subset_nonowners
        (Finset.mem_inter.mp (D.vertex_mem k)).1)
      exact False.elim (hn (ownerArc_owners C D L j hvj))
    · exact Finset.mem_inter.mpr ⟨hvj,hvk⟩

theorem sectors_disjoint
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block)
    (j k : Fin D.size) (hjk : j ≠ k) :
    Disjoint (sectorFaces C D L j) (sectorFaces C D L k) := by
  apply Finset.disjoint_left.mpr
  intro f hj hk
  have hsub : f.val ⊆ ownerArc C D L j ∩ ownerArc C D L k := by
    intro v hv
    exact carriers_inter_subset C D L j k hjk (Finset.mem_inter.mpr
      ⟨sector_face_subset C D L hp ha hdeep j hj hv,
        sector_face_subset C D L hp ha hdeep k hk hv⟩)
  have hc := (Finset.card_le_card hsub).trans (owner_arc_inter_card C D L hp j k hjk)
  rw [f.card] at hc
  omega

theorem central_sector_disjoint
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block)
    (j : Fin D.size) : Disjoint (centralFaces C) (sectorFaces C D L j) := by
  apply Finset.disjoint_left.mpr
  intro f hc hs
  have hblock := (Finset.mem_filter.mp hc).2
  have hcarrier := sector_face_subset C D L hp ha hdeep j hs
  have hsub : f.val ⊆ {D.vertex j} := by
    intro v hv
    exact Finset.mem_singleton.mpr
      ((block_mem_carrier_iff C D L j (hblock hv)).mp (hcarrier hv))
  have hh := Finset.card_le_card hsub
  rw [f.card,Finset.card_singleton] at hh
  omega

theorem central_oii_disjoint : Disjoint (centralFaces C) (oiiFaces C D) := by
  apply Finset.disjoint_left.mpr
  intro f hc ho
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ho
  exact D.outside_not_subset C.block_subset_nonowners i (Finset.mem_filter.mp hc).2

theorem oii_sector_disjoint
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block)
    (j : Fin D.size) : Disjoint (oiiFaces C D) (sectorFaces C D L j) := by
  apply Finset.disjoint_left.mpr
  intro f ho hs
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ho
  exact outside_face_not_in_carrier C D L j i (sector_face_subset C D L hp ha hdeep j hs)

theorem shell_next_next_ne (i : Fin D.size) :
    finRotate D.size (finRotate D.size i) ≠ i := by
  intro he
  have hv := congrArg Fin.val he
  simp only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at hv
  have hn := D.size_ge_three
  have hi := i.isLt
  by_cases hfirst : i.val+1 < D.size
  · rw [Nat.mod_eq_of_lt hfirst] at hv
    by_cases hsecond : i.val+2 < D.size
    · rw [Nat.mod_eq_of_lt (by omega : i.val+1+1 < D.size)] at hv
      omega
    · have hh : i.val+1+1 = D.size := by omega
      rw [hh,Nat.mod_self] at hv
      omega
  · have hh : i.val+1 = D.size := by omega
    rw [hh,Nat.mod_self,Nat.zero_add,Nat.mod_eq_of_lt (by omega : 1 < D.size)] at hv
    omega

theorem outsideFace_injective : Function.Injective D.outsideFace := by
  intro i j he
  have interior_label (v : Fin D.size) (k : Fin D.size)
      (hv : D.vertex v ∈ (D.outsideFace k).val) : v=k ∨ v=finRotate D.size k := by
    rw [D.outside_vertices] at hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with hv | hv | hv
    · exact Or.inl (D.vertex.injective hv)
    · exact Or.inr (D.vertex.injective hv)
    · have hn := mem_interiorSites.mp (C.block_subset_nonowners
        (Finset.mem_inter.mp (D.vertex_mem v)).1)
      exact False.elim (hn (hv.symm ▸ D.support_outer k))
  have hi : i=j ∨ i=finRotate D.size j := interior_label i j (by
    rw [←he,D.outside_vertices]
    simp)
  have hn : finRotate D.size i=j ∨ finRotate D.size i=finRotate D.size j :=
    interior_label (finRotate D.size i) j (by rw [←he,D.outside_vertices]; simp)
  rcases hi with hi | hi
  · exact hi
  rcases hn with hn | hn
  · exact False.elim (shell_next_next_ne C D j ((congrArg (finRotate D.size) hi).symm.trans hn))
  · exact (finRotate D.size).injective hn

theorem oii_faces_card : (oiiFaces C D).card = D.size := by
  rw [oiiFaces,Finset.card_image_of_injective _ (outsideFace_injective C D)]
  simp

theorem all_sector_faces_card
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block) :
    (Finset.univ.biUnion (sectorFaces C D L)).card = C.ownerCycle.count := by
  have hd : (↑(Finset.univ : Finset (Fin D.size)) : Set (Fin D.size)).PairwiseDisjoint
      (sectorFaces C D L) := by
    intro i _ j _ hij
    exact sectors_disjoint C D L hp ha hdeep i j hij
  rw [Finset.card_biUnion hd]
  simp_rw [sector_faces_card C D L hp ha hdeep]
  have he := Equiv.sum_comp (finRotate D.size).symm L.increment
  change (∑ j : Fin D.size,L.increment ((finRotate D.size).symm j)) = _
  rw [he]
  exact L.increment_sum

theorem outer_faces_card
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block) :
    (outerFaces C D L).card = D.size+C.ownerCycle.count := by
  have hd : Disjoint (oiiFaces C D) (Finset.univ.biUnion (sectorFaces C D L)) := by
    apply Finset.disjoint_left.mpr
    intro f ho hs
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hs
    exact (Finset.disjoint_left.mp (oii_sector_disjoint C D L hp ha hdeep j)) ho hj
  rw [outerFaces,Finset.card_union_of_disjoint hd,oii_faces_card,
    all_sector_faces_card C D L hp ha hdeep]

theorem central_outer_disjoint
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block) :
    Disjoint (centralFaces C) (outerFaces C D L) := by
  apply Finset.disjoint_left.mpr
  intro f hc ho
  rcases Finset.mem_union.mp ho with ho | ho
  · exact (Finset.disjoint_left.mp (central_oii_disjoint C D)) hc ho
  · obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp ho
    exact (Finset.disjoint_left.mp (central_sector_disjoint C D L hp ha hdeep j)) hc hj

theorem all_faces_card
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block)
    (hcentral : (centralFaces C).card = D.size+2*C.blockDeep.card-2) :
    (allFaces C D L).card = C.ownerCycle.count+2*D.size+2*C.blockDeep.card-2 := by
  rw [allFaces,Finset.card_union_of_disjoint (central_outer_disjoint C D L hp ha hdeep),
    hcentral,outer_faces_card C D L hp ha hdeep]
  have hs := D.size_ge_three
  omega

/-- Completing the actual central count closes every original face,
including pure OOO faces. This is stronger than retaining a necessary
subgraph and is the exact guard for the original missing-three-clique
filter. It uses the sharp original face bound, not a Jordan assumption. -/
theorem all_faces_eq_univ
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block)
    (hcentral : (centralFaces C).card = D.size+2*C.blockDeep.card-2) :
    allFaces C D L = Finset.univ := by
  apply DiskCovering.N27.Lower.Classification.ActualFaceBound.eq_univ_of_card_bound
  rw [all_faces_card C D L hp ha hdeep hcentral]
  have hsize := DiskCovering.N27.Lower.Classification.ActualPhaseNetwork.size_eq_siteCount C D ha
  have hs := D.size_ge_three
  omega

theorem original_three_clique_retained
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block)
    (hcentral : (centralFaces C).card = D.size+2*C.blockDeep.card-2)
    {a b c : Fin C.siteCount}
    (hab : Adj C D L a b) (hbc : Adj C D L b c) (hca : Adj C D L c a) :
    ∃ f ∈ allFaces C D L, f.val = {a,b,c} := by
  obtain ⟨f,hf⟩ := C.clique_has_actual_face (adj_real C D L hab)
    (adj_real C D L hbc) (adj_real C D L hca)
  exact ⟨f,by rw [all_faces_eq_univ C D L hp ha hdeep hcentral]; exact Finset.mem_univ _,hf⟩









end
end DiskCovering.N27.Lower.Classification.ActualOuterFaceCount
