module

public import DiskCovering.N23.Lower.Classification.R1EarTriangles

@[expose] public section

/-! Equality in the actual charge count, without fixing the shell size.
The original R1 partner and earVertex objects are retained. Euler and
finite-cardinality arguments now consume #Charge = #centralShell, so
the same original-face bijections apply to the seven-shell B15 residue.
No new abstract ear model, no-patch premise, or catalogue is introduced.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

private theorem full_charge_face_adjacent (f : D.Face) {a b : Fin D.m} (hab : a≠b)
    (ha : a∈f.val) (hb : b∈f.val) : VoronoiAdjacent D.center a b :=
  ⟨hab,f.witness,D.witness_nearest f ha,D.witness_nearest f hb⟩

private theorem full_charge_injective_of_surjective_same_card {α β : Type*} [Fintype α] [Fintype β]
    (f : α→β) (hcard : Fintype.card α=Fintype.card β) (hsur : Function.Surjective f) :
    Function.Injective f := by
  intro a b hab
  by_contra hne
  have himage : (Finset.univ.erase b).image f=Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro y
    obtain ⟨x,hx⟩ := hsur y
    by_cases hxb : x=b
    · exact Finset.mem_image.mpr
        ⟨a,Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩,hab.trans (hxb ▸ hx)⟩
    · exact Finset.mem_image.mpr ⟨x,Finset.mem_erase.mpr ⟨hxb,Finset.mem_univ _⟩,hx⟩
  have hc := Finset.card_image_le (s:=Finset.univ.erase b) (f:=f)
  rw [himage,Finset.card_univ,Finset.card_erase_of_mem (Finset.mem_univ b),Finset.card_univ] at hc
  exact Nat.not_le_of_lt (Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨b⟩) zero_lt_one) (hcard ▸ hc)

theorem full_charge_nonroot_card (hz : D.centralDeep.card=1)
    (hfull : Fintype.card (Charge D S)=D.centralShell.card) :
    Fintype.card (NonRootFace D S)=Fintype.card (PatchFace D S) := by
  have hcentral := D.central_face_count'
  have hblock := D.centralBlock_card
  have hsplit := centralSplit_card D S
  have hstar := Fintype.card_congr (faceSplit D S)
  simp only [Fintype.card_sum] at hstar
  have hcharge := charge_card D S
  omega

theorem full_charge_partner_bijective (hz : D.centralDeep.card=1)
    (hfull : Fintype.card (Charge D S)=D.centralShell.card) : Function.Bijective (partner D S) := by
  refine ⟨partner_injective D S,?_⟩
  have himage : (Finset.univ.image (partner D S) : Finset (NonRootFace D S))=Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injective _ (partner_injective D S)]
    simpa only [Finset.card_univ] using (full_charge_nonroot_card D S hz hfull).le
  intro f
  have hm : f∈Finset.univ.image (partner D S) := by rw [himage]; exact Finset.mem_univ _
  obtain ⟨g,_,he⟩ := Finset.mem_image.mp hm
  exact ⟨g,he⟩

theorem full_charge_nonneighbor_card (hz : D.centralDeep.card=1)
    (hfull : Fintype.card (Charge D S)=D.centralShell.card) :
    Fintype.card (NonNeighbor D S)=Fintype.card (PatchFace D S) := by
  have hsplit := Fintype.card_congr (shellSplit D S (single_deep_shell_neighbors D S hz))
  simp only [Fintype.card_sum,Fintype.card_coe] at hsplit
  rw [spoke_card D S] at hsplit
  have hstar := Fintype.card_congr (faceSplit D S)
  simp only [Fintype.card_sum] at hstar
  have hcharge := charge_card D S
  omega

theorem full_charge_earVertex_surjective (hz : D.centralDeep.card=1)
    (hfull : Fintype.card (Charge D S)=D.centralShell.card) : Function.Surjective (earVertexMap D S hz) := by
  intro x
  have hx0 : x.val ∈ Finset.image D.centralBoundary.vertex Finset.univ := by
    rw [D.centralBoundary.vertex_image]
    exact x.property.1
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx0
  let g := D.centralBoundary.insideFace i
  obtain ⟨_,_,ha,_,_,_⟩ := directed_edge_owners D.normalizedCover g
    (D.centralBoundary.inside_edge i)
  have hx : x.val∈g.val := by
    rw [← hi]
    exact ha
  have hSx : S.site≠x.val := by
    intro he
    exact S.not_shell (he.symm ▸ (Finset.mem_inter.mp x.property.1).2)
  have hroot : S.site∉g.val := by
    intro hr
    exact x.property.2 (full_charge_face_adjacent D g hSx hr hx)
  let G : NonRootFace D S :=
    ⟨g,(D.mem_centralFaces g).mpr (D.centralBoundary.inside_subset i),hroot⟩
  obtain ⟨f,hf⟩ := (full_charge_partner_bijective D S hz hfull).2 G
  have hm : x.val∈(partner D S f).val.val := by rw [hf]; exact hx
  rw [partner_vertices D S f] at hm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  have he : x.val=earVertex D S f := by
    rcases hm with h0 | h1 | h2
    · exact (x.property.2 (h0.symm ▸ endpoint_neighbor D S f.val 0)).elim
    · exact (x.property.2 (h1.symm ▸ endpoint_neighbor D S f.val 1)).elim
    · exact h2
  exact ⟨f,Subtype.ext he.symm⟩

theorem full_charge_earVertex_bijective (hz : D.centralDeep.card=1)
    (hfull : Fintype.card (Charge D S)=D.centralShell.card) : Function.Bijective (earVertexMap D S hz) := by
  have hsur := full_charge_earVertex_surjective D S hz hfull
  exact ⟨full_charge_injective_of_surjective_same_card (earVertexMap D S hz)
    (full_charge_nonneighbor_card D S hz hfull).symm hsur,hsur⟩

theorem full_charge_ear_face_unique (hz : D.centralDeep.card=1)
    (hfull : Fintype.card (Charge D S)=D.centralShell.card) (f : PatchFace D S) (g : D.Face)
    (hg : g∈D.centralFaces) (hx : earVertex D S f∈g.val) : g=(partner D S f).val := by
  have hSx : S.site≠earVertex D S f := by
    intro he
    exact S.not_shell (he.symm ▸ (Finset.mem_inter.mp (earVertex_shell D S hz f)).2)
  have hroot : S.site∉g.val := by
    intro hr
    exact earVertex_not_neighbor D S f (full_charge_face_adjacent D g hSx hr hx)
  obtain ⟨k,hk⟩ := (full_charge_partner_bijective D S hz hfull).2 ⟨g,hg,hroot⟩
  have hm : earVertex D S f∈(partner D S k).val.val := by rw [hk]; exact hx
  rw [partner_vertices D S k] at hm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  have he : earVertex D S f=earVertex D S k := by
    rcases hm with h0 | h1 | h2
    · exact (earVertex_not_neighbor D S f (h0.symm ▸ endpoint_neighbor D S k.val 0)).elim
    · exact (earVertex_not_neighbor D S f (h1.symm ▸ endpoint_neighbor D S k.val 1)).elim
    · exact h2
  have hf : f=k := (full_charge_earVertex_bijective D S hz hfull).1 (Subtype.ext he)
  subst k
  exact (congrArg Subtype.val hk).symm

theorem full_charge_ear_neighbors (hz : D.centralDeep.card=1)
    (hfull : Fintype.card (Charge D S)=D.centralShell.card) (f : PatchFace D S) {y : Fin D.m}
    (hy : y∈D.centralBlock) :
    VoronoiAdjacent D.center (earVertex D S f) y ↔ y=other f.val 0 ∨ y=other f.val 1 := by
  constructor
  · intro hxy
    obtain ⟨g,hxg,hyg,hgQ⟩ := DiskCovering.Geometry.CentralPatch.CentralPatchLink.original_edge_has_face
      D.normalizedCover D.centralRoot D.centralRoot_not_shell D.all_deep_in_centralBlock
      D.three_le_originalBlock
      (Finset.mem_inter.mp (earVertex_shell D S hz f)).1 hy hxy
    have he := full_charge_ear_face_unique D S hz hfull f g ((D.mem_centralFaces g).mpr hgQ) hxg
    rw [he,partner_vertices D S f] at hyg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hyg
    rcases hyg with h0 | h1 | h2
    · exact Or.inl h0
    · exact Or.inr h1
    · exact (hxy.1 h2.symm).elim
  · rintro (rfl | rfl)
    · exact full_charge_face_adjacent D (partner D S f).val (earVertex_spec D S f).2.1.symm
        (earVertex_spec D S f).1 (partner_left D S f)
    · exact full_charge_face_adjacent D (partner D S f).val (earVertex_spec D S f).2.2.symm
        (earVertex_spec D S f).1 (partner_right D S f)

theorem full_charge_nonneighbors_independent (hz : D.centralDeep.card=1)
    (hfull : Fintype.card (Charge D S)=D.centralShell.card) (x y : NonNeighbor D S) :
    ¬VoronoiAdjacent D.center x.val y.val := by
  obtain ⟨f,rfl⟩ := (full_charge_earVertex_bijective D S hz hfull).2 x
  intro hxy
  have hyQ := (Finset.mem_inter.mp y.property.1).1
  rcases (full_charge_ear_neighbors D S hz hfull f hyQ).mp hxy with he | he
  · exact y.property.2 (he.symm ▸ endpoint_neighbor D S f.val 0)
  · exact y.property.2 (he.symm ▸ endpoint_neighbor D S f.val 1)

theorem full_charge_ear_endpoints_rim (hz : D.centralDeep.card=1)
    (hfull : Fintype.card (Charge D S)=D.centralShell.card) (f : PatchFace D S) :
    ({other f.val 0,other f.val 1} : Finset (Fin D.m))=
      {D.centralBoundary.vertex ((finRotate D.centralBoundary.size).symm (earIndex D S hz f)),
       D.centralBoundary.vertex (finRotate D.centralBoundary.size (earIndex D S hz f))} := by
  let i := earIndex D S hz f
  let p := (finRotate D.centralBoundary.size).symm i
  let n := finRotate D.centralBoundary.size i
  have hp : finRotate D.centralBoundary.size p=i := (finRotate D.centralBoundary.size).apply_symm_apply i
  have hpn : D.centralBoundary.vertex p≠D.centralBoundary.vertex n := by
    intro he
    have he' : p=n := D.centralBoundary.vertex.injective he
    have hh : finRotate D.centralBoundary.size (finRotate D.centralBoundary.size i)=i := by
      change finRotate D.centralBoundary.size n=i
      rw [←he',hp]
    exact DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_twice_ne D.centralBoundary.size_ge_three i hh
  have hadjp : VoronoiAdjacent D.center (earVertex D S f) (D.centralBoundary.vertex p) := by
    have h := voronoiDualGraph_symmetric D.center (D.centralRim_adjacent p)
    rw [hp,earIndex_eq] at h
    exact h
  have hadjn : VoronoiAdjacent D.center (earVertex D S f) (D.centralBoundary.vertex n) := by
    have h := D.centralRim_adjacent i
    rw [earIndex_eq] at h
    exact h
  have hsub : ({D.centralBoundary.vertex p,D.centralBoundary.vertex n} : Finset (Fin D.m))⊆
      {other f.val 0,other f.val 1} := by
    intro x hx
    rcases (show x=D.centralBoundary.vertex p ∨ x=D.centralBoundary.vertex n by simpa using hx) with rfl | rfl
    · simpa using (full_charge_ear_neighbors D S hz hfull f (Finset.mem_inter.mp (D.centralBoundary.vertex_mem p)).1).mp hadjp
    · simpa using (full_charge_ear_neighbors D S hz hfull f (Finset.mem_inter.mp (D.centralBoundary.vertex_mem n)).1).mp hadjn
  exact (Finset.eq_of_subset_of_card_le hsub (by simp [hpn])).symm

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
