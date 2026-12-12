module

public import DiskCovering.N23.Lower.Classification.LocalEarRimIncidence

@[expose] public section

/-! Exact original-face partition for two normal and two patch faces
on a seven-vertex rim: the two partners have respectively two and one
rim edges, and the remaining nonroot face has two. The remaining face
is exactly the inside face of the unique unselected rim edge. This
constructs the short/long distinction from the actual geometry.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

theorem gap_inside_not_root (hz : ShellNeighbors D S)
    (e : Fin D.centralBoundary.size) (he : e∉selectedRimEdges D S hz) :
    S.site∉(D.centralBoundary.insideFace e).val := by
  intro hroot
  have hnot := (rim_edge_unselected_iff D S hz e).mp he
  have hne : ¬VoronoiAdjacent D.center S.site (D.centralBoundary.vertex e) :=
    (Finset.mem_filter.mp hnot.1).2
  obtain ⟨_,_,ha,_,_,_⟩ := directed_edge_owners D.normalizedCover
    (D.centralBoundary.insideFace e) (D.centralBoundary.inside_edge e)
  exact hne ⟨S.ne_rim e,(D.centralBoundary.insideFace e).witness,
    D.witness_nearest _ hroot,D.witness_nearest _ ha⟩

def gapNonRootFace (hz : ShellNeighbors D S)
    (e : Fin D.centralBoundary.size) (he : e∉selectedRimEdges D S hz) : NonRootFace D S :=
  ⟨D.centralBoundary.insideFace e,
    (D.mem_centralFaces _).mpr (D.centralBoundary.inside_subset e),
    gap_inside_not_root D S hz e he⟩

theorem partner_nonneighbor_is_ear (f : PatchFace D S) {x : Fin D.m}
    (hx : x∈(partner D S f).val.val)
    (hn : ¬VoronoiAdjacent D.center S.site x) : x=earVertex D S f := by
  rw [partner_vertices D S f] at hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with h | h | h
  · exact (hn (h.symm ▸ endpoint_neighbor D S f.val 0)).elim
  · exact (hn (h.symm ▸ endpoint_neighbor D S f.val 1)).elim
  · exact h

theorem gapNonRootFace_ne_partner (hz : ShellNeighbors D S)
    (e : Fin D.centralBoundary.size) (he : e∉selectedRimEdges D S hz)
    (f : PatchFace D S) : gapNonRootFace D S hz e he≠partner D S f := by
  intro hf
  have hface : D.centralBoundary.insideFace e=(partner D S f).val :=
    congrArg Subtype.val hf
  have hnot := (rim_edge_unselected_iff D S hz e).mp he
  obtain ⟨_,_,ha,hb,hab,_⟩ := directed_edge_owners D.normalizedCover
    (D.centralBoundary.insideFace e) (D.centralBoundary.inside_edge e)
  rw [hface] at ha hb
  have h₀ := partner_nonneighbor_is_ear D S f ha (Finset.mem_filter.mp hnot.1).2
  have h₁ := partner_nonneighbor_is_ear D S f hb (Finset.mem_filter.mp hnot.2).2
  exact hab (h₀.trans h₁.symm)

/-- The one nonroot face outside the two partner images is the
inside face of the missing original rim edge.
-/
theorem gapNonRootFace_complement (hz : ShellNeighbors D S)
    (hd : D.centralDeep.card=1) (hs : D.centralShell.card=7)
    (hn : Fintype.card (NormalFace D S)=2)
    (hp : Fintype.card (PatchFace D S)=2)
    (e : Fin D.centralBoundary.size) (he : e∉selectedRimEdges D S hz) :
    (Finset.univ\Finset.univ.image (partner D S))={gapNonRootFace D S hz e he} := by
  have hcard : (Finset.univ\Finset.univ.image (partner D S)).card=1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
      two_normal_two_patch_nonroot_card D S hd hs hn hp,
      Finset.card_image_of_injective _ (partner_injective D S),Finset.card_univ,hp]
  have hmem : gapNonRootFace D S hz e he∈Finset.univ\Finset.univ.image (partner D S) := by
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro h
    obtain ⟨f,_,hf⟩ := Finset.mem_image.mp h
    exact gapNonRootFace_ne_partner D S hz e he f hf.symm
  obtain ⟨g,hg⟩ := Finset.card_eq_one.mp hcard
  rw [hg,Finset.mem_singleton] at hmem
  simpa only [hmem] using hg

theorem nonroot_rim_sum_partners (hz : ShellNeighbors D S)
    (hd : D.centralDeep.card=1) (hs : D.centralShell.card=7)
    (hn : Fintype.card (NormalFace D S)=2)
    (hp : Fintype.card (PatchFace D S)=2)
    (e : Fin D.centralBoundary.size) (he : e∉selectedRimEdges D S hz) :
    (∑ f : PatchFace D S,(rimFaceEdges D (partner D S f).val).card)+
      (rimFaceEdges D (gapNonRootFace D S hz e he).val).card=5 := by
  let A : Finset (NonRootFace D S) := Finset.univ.image (partner D S)
  let g := gapNonRootFace D S hz e he
  have hnot : g∉A := by
    intro h
    obtain ⟨f,_,hf⟩ := Finset.mem_image.mp h
    exact gapNonRootFace_ne_partner D S hz e he f hf.symm
  have hcomp : (Finset.univ\A)={g} := gapNonRootFace_complement D S hz hd hs hn hp e he
  have hu := Finset.sdiff_union_of_subset (Finset.subset_univ A)
  rw [hcomp] at hu
  have hdis : Disjoint ({g} : Finset (NonRootFace D S)) A := by
    simp only [Finset.disjoint_singleton_left]
    exact hnot
  have htotal := nonroot_rim_incidence_sum D S hs hn
  rw [←hu,Finset.sum_union hdis,Finset.sum_singleton] at htotal
  have himage : (∑ f∈A,(rimFaceEdges D f.val).card)=
      ∑ f : PatchFace D S,(rimFaceEdges D (partner D S f).val).card := by
    change (∑ f∈Finset.univ.image (partner D S),(rimFaceEdges D f.val).card)=_
    rw [Finset.sum_image]
    exact fun _ _ _ _ h=>(partner_injective D S) h
  rw [himage] at htotal
  exact (Nat.add_comm _ _).trans htotal

theorem short_patch_exists_of_two_two (hz : ShellNeighbors D S)
    (hd : D.centralDeep.card=1) (hs : D.centralShell.card=7)
    (hn : Fintype.card (NormalFace D S)=2)
    (hp : Fintype.card (PatchFace D S)=2) :
    ∃ f : PatchFace D S,ShortPatch D S hz f := by
  have hc : Fintype.card (Charge D S)=6 := by rw [charge_card D S,hn,hp]
  obtain ⟨e,he,_,_⟩ := six_charge_rim_gap D S hz hs hc
  have hnot : e∉selectedRimEdges D S hz := by
    have hm : e∈Finset.univ\selectedRimEdges D S hz := by rw [he];simp
    exact (Finset.mem_sdiff.mp hm).2
  by_contra hall
  have hbound (f : PatchFace D S) : (rimFaceEdges D (partner D S f).val).card≤1 := by
    have hle := rimFaceEdges_card_le_two D (partner D S f).val
    have hne : (rimFaceEdges D (partner D S f).val).card≠2 :=
      fun h=>hall ⟨f,(shortPatch_iff_partner_two_rim D S hz hd f).mpr h⟩
    omega
  have hsum := Finset.sum_le_sum (s:=(Finset.univ : Finset (PatchFace D S)))
    (fun f _=>hbound f)
  simp only [Finset.sum_const,Finset.card_univ,hp,smul_eq_mul,mul_one] at hsum
  have hother := rimFaceEdges_card_le_two D (gapNonRootFace D S hz e hnot).val
  have htotal := nonroot_rim_sum_partners D S hz hd hs hn hp e hnot
  omega

theorem short_patch_ear_isolated (hz : ShellNeighbors D S)
    (hd : D.centralDeep.card=1) (f : PatchFace D S) (hf : ShortPatch D S hz f) :
    earIndex D S hd f∈nonneighborRimIndices D S ∧
      earIndex D S hd f∈selectedRimEdges D S hz ∧
      (finRotate D.centralBoundary.size).symm (earIndex D S hd f)∈selectedRimEdges D S hz := by
  have hu (i : Fin D.centralBoundary.size)
      (hi : i∈({portEdge D S hz f.val 0,portEdge D S hz f.val 1} :
        Finset (Fin D.centralBoundary.size))) : i∈selectedRimEdges D S hz := by
    rcases (show i=portEdge D S hz f.val 0 ∨ i=portEdge D S hz f.val 1 by simpa using hi)
      with rfl | rfl
    · exact portEdge_mem_selectedRimEdges D S hz (f.val,0)
    · exact portEdge_mem_selectedRimEdges D S hz (f.val,1)
  have he := short_patch_port_edges D S hz hd f hf
  refine ⟨?_,hu _ (by rw [he];simp),hu _ (by rw [he];simp)⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  rw [earIndex_eq D S hd f]
  exact earVertex_not_neighbor D S f

theorem short_partner_avoids_gap (hz : ShellNeighbors D S)
    (hd : D.centralDeep.card=1) (e : Fin D.centralBoundary.size)
    (he : e∉selectedRimEdges D S hz)
    (f : PatchFace D S) (hf : ShortPatch D S hz f) :
    D.centralBoundary.vertex e∉(partner D S f).val.val ∧
      D.centralBoundary.vertex (finRotate D.centralBoundary.size e)∉(partner D S f).val.val := by
  have hNN := (rim_edge_unselected_iff D S hz e).mp he
  obtain ⟨_,hused,hprev⟩ := short_patch_ear_isolated D S hz hd f hf
  constructor
  · intro hm
    have hv := partner_nonneighbor_is_ear D S f hm (Finset.mem_filter.mp hNN.1).2
    have hi : e=earIndex D S hd f := D.centralBoundary.vertex.injective
      (hv.trans (earIndex_eq D S hd f).symm)
    exact he (hi.symm ▸ hused)
  · intro hm
    have hv := partner_nonneighbor_is_ear D S f hm (Finset.mem_filter.mp hNN.2).2
    have hi : finRotate D.centralBoundary.size e=earIndex D S hd f :=
      D.centralBoundary.vertex.injective (hv.trans (earIndex_eq D S hd f).symm)
    have hh : (finRotate D.centralBoundary.size).symm (earIndex D S hd f)=e := by
      rw [←hi,Equiv.symm_apply_apply]
    exact he (hh ▸ hprev)

/-- Two short partners would require two different isolated
nonneighbors, while the missing edge already uses two of the three
actual nonneighbor labels. The argument is about edge incidences only.
-/
theorem short_patch_unique_of_two_two (hz : ShellNeighbors D S)
    (hd : D.centralDeep.card=1) (hs : D.centralShell.card=7)
    (hn : Fintype.card (NormalFace D S)=2)
    (hp : Fintype.card (PatchFace D S)=2)
    (f g : PatchFace D S) (hf : ShortPatch D S hz f) (hg : ShortPatch D S hz g) : f=g := by
  obtain ⟨e,t,he,_,_,hNN,_,_⟩ := six_charge_nonneighbor_split D S hz hs hn hp
  have hgap : e∉selectedRimEdges D S hz := by
    have hm : e∈Finset.univ\selectedRimEdges D S hz := by rw [he];simp
    exact (Finset.mem_sdiff.mp hm).2
  have hidx (f : PatchFace D S) (hf : ShortPatch D S hz f) : earIndex D S hd f=t := by
    obtain ⟨hmem,hu,hp⟩ := short_patch_ear_isolated D S hz hd f hf
    rw [hNN] at hmem
    simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact (hgap (h ▸ hu)).elim
    · have hh : (finRotate D.centralBoundary.size).symm (earIndex D S hd f)=e := by
        rw [h,Equiv.symm_apply_apply]
      exact (hgap (hh ▸ hp)).elim
    · exact h
  have hfi := (partner_two_rim_inside D S hd f
    ((shortPatch_iff_partner_two_rim D S hz hd f).mp hf)).2
  have hgi := (partner_two_rim_inside D S hd g
    ((shortPatch_iff_partner_two_rim D S hz hd g).mp hg)).2
  rw [hidx f hf] at hfi
  rw [hidx g hg] at hgi
  apply partner_injective D S
  exact Subtype.ext (hfi.symm.trans hgi)

structure PatchRegionPartition (hz : ShellNeighbors D S) where
  gap : Fin D.centralBoundary.size
  gap_complement : (Finset.univ\selectedRimEdges D S hz)={gap}
  short : PatchFace D S
  long : PatchFace D S
  distinct : short≠long
  patches : (Finset.univ : Finset (PatchFace D S))={short,long}
  short_is_short : ShortPatch D S hz short
  long_rim_count : (rimFaceEdges D (partner D S long).val).card=1
  extra : NonRootFace D S
  extra_face : extra.val=D.centralBoundary.insideFace gap
  extra_ne_partner : ∀ f : PatchFace D S,extra≠partner D S f
  extra_rim_count : (rimFaceEdges D extra.val).card=2
  nonroot_faces : (Finset.univ : Finset (NonRootFace D S))=
    {partner D S short,partner D S long,extra}

theorem patchRegionPartition_exists (hz : ShellNeighbors D S)
    (hd : D.centralDeep.card=1) (hs : D.centralShell.card=7)
    (hn : Fintype.card (NormalFace D S)=2)
    (hp : Fintype.card (PatchFace D S)=2) : Nonempty (PatchRegionPartition D S hz) := by
  have hc : Fintype.card (Charge D S)=6 := by rw [charge_card D S,hn,hp]
  obtain ⟨e,he,_,_⟩ := six_charge_rim_gap D S hz hs hc
  have hnot : e∉selectedRimEdges D S hz := by
    have hm : e∈Finset.univ\selectedRimEdges D S hz := by rw [he];simp
    exact (Finset.mem_sdiff.mp hm).2
  let g := gapNonRootFace D S hz e hnot
  obtain ⟨f,hf⟩ := short_patch_exists_of_two_two D S hz hd hs hn hp
  have hcard : ((Finset.univ : Finset (PatchFace D S)).erase f).card=1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ f),Finset.card_univ,hp]
  obtain ⟨l,hl⟩ := Finset.card_eq_one.mp hcard
  have hlmem : l∈(Finset.univ : Finset (PatchFace D S)).erase f := by rw [hl];simp
  have hlf : l≠f := (Finset.mem_erase.mp hlmem).1
  have hpatches : (Finset.univ : Finset (PatchFace D S))={f,l} := by
    ext k
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    by_cases h : k=f
    · exact Or.inl h
    · have hm : k∈(Finset.univ : Finset (PatchFace D S)).erase f :=
        Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩
      rw [hl,Finset.mem_singleton] at hm
      exact Or.inr hm
  have hnon : ¬ShortPatch D S hz l := fun hh=>
    hlf (short_patch_unique_of_two_two D S hz hd hs hn hp l f hh hf)
  have hlong : (rimFaceEdges D (partner D S l).val).card≤1 := by
    have hle := rimFaceEdges_card_le_two D (partner D S l).val
    have hneq : (rimFaceEdges D (partner D S l).val).card≠2 :=
      fun h=>hnon ((shortPatch_iff_partner_two_rim D S hz hd l).mpr h)
    omega
  have hshort := (shortPatch_iff_partner_two_rim D S hz hd f).mp hf
  have hsum : (∑ k : PatchFace D S,(rimFaceEdges D (partner D S k).val).card)+
      (rimFaceEdges D g.val).card=5 := nonroot_rim_sum_partners D S hz hd hs hn hp e hnot
  rw [hpatches,Finset.sum_pair hlf.symm,hshort] at hsum
  have hextra := rimFaceEdges_card_le_two D g.val
  have hlong' : (rimFaceEdges D (partner D S l).val).card=1 := by omega
  have hextra' : (rimFaceEdges D g.val).card=2 := by omega
  have hcomp := gapNonRootFace_complement D S hz hd hs hn hp e hnot
  have hu := Finset.sdiff_union_of_subset
    (Finset.subset_univ (Finset.univ.image (partner D S)))
  rw [hcomp,hpatches] at hu
  have hfaces : (Finset.univ : Finset (NonRootFace D S))=
      {partner D S f,partner D S l,g} := by
    change ({g} : Finset (NonRootFace D S))∪({f,l} : Finset (PatchFace D S)).image
      (partner D S)=Finset.univ at hu
    rw [←hu,Finset.image_insert,Finset.image_singleton,Finset.singleton_union,
      Finset.insert_comm g (partner D S f),Finset.pair_comm g (partner D S l)]
  exact ⟨⟨e,he,f,l,hlf.symm,hpatches,hf,hlong',g,rfl,
    fun k=>gapNonRootFace_ne_partner D S hz e hnot k,hextra',hfaces⟩⟩

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
