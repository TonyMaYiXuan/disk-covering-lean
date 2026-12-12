module

public import DiskCovering.N23.Lower.Classification.R1StarReduction
public import DiskCovering.Geometry.CentralPatch.CentralPatchIncidence
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique

@[expose] public section

/-! Equality in the eight-charge count has a geometric meaning. Every
nonrim edge opposite the single deep label has exactly one other actual
central face. No four-clique makes these other faces distinct. Euler's
identity then accounts for every central face, and a second exact count
accounts for every shallow vertex not adjacent to the deep label. Thus
each patch consists of one original shallow ear, without a catalogue of
triangulations or an assumption about a regular boundary ring. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

abbrev NonRootFace := {f : D.Face // f∈D.centralFaces ∧ S.site∉f.val}
abbrev NonNeighbor := {v : Fin D.m // v∈D.centralShell ∧ ¬VoronoiAdjacent D.center S.site v}

theorem root_face_central (f : Face D S) : f.val∈D.centralFaces := by
  apply (D.mem_centralFaces f.val).mpr
  exact DiskCovering.Geometry.CentralPatch.CentralPatchLink.deep_face_subset D.normalizedCover D.centralRoot
    (Finset.mem_sdiff.mp S.central_deep).1 (Finset.mem_sdiff.mp S.central_deep).2
    f.val f.property

private theorem face_adjacent (f : D.Face) {a b : Fin D.m} (hab : a≠b)
    (ha : a∈f.val) (hb : b∈f.val) : VoronoiAdjacent D.center a b :=
  ⟨hab,f.witness,D.witness_nearest f ha,D.witness_nearest f hb⟩

/-- The opposite edge of a patch face is an actual interior edge of the
central patch; being an actual rim edge would make the face normal. -/
theorem patch_opposite_not_rim (f : PatchFace D S) :
    ¬((other f.val 0,other f.val 1)∈DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim D.center D.centralBlock ∨
      (other f.val 1,other f.val 0)∈DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim D.center D.centralBlock) := by
  intro h
  obtain ⟨i,hi | hi⟩ := (DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.Data.rim_pair_iff_cycle
    D.centralBoundary (other f.val 0) (other f.val 1)).mp h
  · have he := D.centralRim_face_unique i f.val.val
      ((D.mem_centralFaces _).mp (root_face_central D S f.val))
      (by rw [←hi.1]; exact other_mem f.val 0)
      (by rw [←hi.2]; exact other_mem f.val 1)
    exact f.property ⟨i,he.symm⟩
  · have he := D.centralRim_face_unique i f.val.val
      ((D.mem_centralFaces _).mp (root_face_central D S f.val))
      (by rw [←hi.1]; exact other_mem f.val 1)
      (by rw [←hi.2]; exact other_mem f.val 0)
    exact f.property ⟨i,he.symm⟩

theorem patch_opposite_pair_card (f : PatchFace D S) :
    (DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.pairFaces D.center D.centralBlock
      (other f.val 0) (other f.val 1)).card=2 := by
  rw [DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.pair_card D.normalizedCover (other_distinct f.val)
    ⟨f.val.val,DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.mem_pairFaces.mpr
      ⟨(D.mem_centralFaces _).mp (root_face_central D S f.val),
        other_mem f.val 0,other_mem f.val 1⟩⟩,
    ite_eq_right (patch_opposite_not_rim D S f)]

theorem partner_exists (f : PatchFace D S) :
    ∃ g : NonRootFace D S, other f.val 0∈g.val.val ∧ other f.val 1∈g.val.val := by
  let P := DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.pairFaces D.center D.centralBlock
    (other f.val 0) (other f.val 1)
  have hf : f.val.val∈P := DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.mem_pairFaces.mpr
    ⟨(D.mem_centralFaces _).mp (root_face_central D S f.val),
      other_mem f.val 0,other_mem f.val 1⟩
  have hc : (P.erase f.val.val).card=1 := by
    rw [Finset.card_erase_of_mem hf]
    change (DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.pairFaces D.center D.centralBlock
      (other f.val 0) (other f.val 1)).card-1=1
    rw [patch_opposite_pair_card D S f]
  obtain ⟨g,hg⟩ := Finset.card_pos.mp (by omega : 0<(P.erase f.val.val).card)
  have hne := (Finset.mem_erase.mp hg).1
  have hpair := DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.mem_pairFaces.mp (Finset.mem_erase.mp hg).2
  have hroot : S.site∉g.val := by
    intro hs
    apply hne
    apply Subtype.ext
    rw [g.eq_three_members (other_ne f.val 0).symm (other_ne f.val 1).symm
      (other_distinct f.val) hs hpair.2.1 hpair.2.2,face_eq f.val]
  exact ⟨⟨g,(D.mem_centralFaces g).mpr hpair.1,hroot⟩,hpair.2⟩

def partner (f : PatchFace D S) : NonRootFace D S :=
  Classical.choose (partner_exists D S f)

theorem partner_left (f : PatchFace D S) : other f.val 0∈(partner D S f).val.val :=
  (Classical.choose_spec (partner_exists D S f)).1

theorem partner_right (f : PatchFace D S) : other f.val 1∈(partner D S f).val.val :=
  (Classical.choose_spec (partner_exists D S f)).2

/-- A third neighbor of the root on this actual opposite face would give
a four-clique, so the two physical endpoints are the only root neighbors. -/
theorem partner_root_neighbors (f : PatchFace D S) {x : Fin D.m}
    (hx : x∈(partner D S f).val.val) (hroot : VoronoiAdjacent D.center S.site x) :
    x=other f.val 0 ∨ x=other f.val 1 := by
  by_cases h0 : x=other f.val 0
  · exact Or.inl h0
  by_cases h1 : x=other f.val 1
  · exact Or.inr h1
  exact (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique.not_four_adjacent D.normalizedCover D.prepared.private_points
    (endpoint_neighbor D S f.val 0) (endpoint_neighbor D S f.val 1) hroot
    (face_adjacent D (partner D S f).val (other_distinct f.val)
      (partner_left D S f) (partner_right D S f))
    (face_adjacent D (partner D S f).val (Ne.symm h0) (partner_left D S f) hx)
    (face_adjacent D (partner D S f).val (Ne.symm h1) (partner_right D S f) hx)).elim

theorem partner_injective : Function.Injective (partner D S) := by
  intro f g he
  have hsub : ({other g.val 0,other g.val 1} : Finset (Fin D.m))⊆
      {other f.val 0,other f.val 1} := by
    intro x hx
    rcases (show x=other g.val 0 ∨ x=other g.val 1 by simpa using hx) with rfl | rfl
    · simpa only [Finset.mem_insert,Finset.mem_singleton] using
        partner_root_neighbors D S f (he ▸ partner_left D S g) (endpoint_neighbor D S g.val 0)
    · simpa only [Finset.mem_insert,Finset.mem_singleton] using
        partner_root_neighbors D S f (he ▸ partner_right D S g) (endpoint_neighbor D S g.val 1)
  have hp : ({other g.val 0,other g.val 1} : Finset (Fin D.m))=
      {other f.val 0,other f.val 1} :=
    Finset.eq_of_subset_of_card_le hsub (by simp)
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  rw [face_eq,face_eq]
  exact congrArg (fun s=>insert S.site s) hp.symm

def centralSplit : Face D S ⊕ NonRootFace D S ≃ {f : D.Face // f∈D.centralFaces} where
  toFun := Sum.elim
    (fun f => ⟨f.val,root_face_central D S f⟩)
    (fun f => ⟨f.val,f.property.1⟩)
  invFun f := if h : S.site∈f.val.val then .inl ⟨f.val,h⟩
    else .inr ⟨f.val,f.property,h⟩
  left_inv f := by
    cases f with
    | inl f => dsimp only [Sum.elim]; rw [dite_eq_left f.property]
    | inr f => dsimp only [Sum.elim]; rw [dite_eq_right f.property.2]
  right_inv f := by
    dsimp only
    split_ifs <;> rfl

theorem centralSplit_card : Fintype.card (Face D S)+Fintype.card (NonRootFace D S)=
    D.centralFaces.card := by
  simpa only [Fintype.card_sum,Fintype.card_coe] using Fintype.card_congr (centralSplit D S)

theorem r1_nonroot_card (hs : D.centralShell.card=8) (hz : D.centralDeep.card=1)
    (hfull : Fintype.card (Charge D S)=8) :
    Fintype.card (NonRootFace D S)=Fintype.card (PatchFace D S) := by
  have hcentral := D.central_face_count'
  have hblock := D.centralBlock_card
  have hsplit := centralSplit_card D S
  have hstar := Fintype.card_congr (faceSplit D S)
  simp only [Fintype.card_sum] at hstar
  have hcharge := charge_card D S
  omega

theorem r1_partner_bijective (hs : D.centralShell.card=8) (hz : D.centralDeep.card=1)
    (hfull : Fintype.card (Charge D S)=8) : Function.Bijective (partner D S) := by
  refine ⟨partner_injective D S,?_⟩
  have himage : (Finset.univ.image (partner D S) : Finset (NonRootFace D S))=Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injective _ (partner_injective D S)]
    simpa only [Finset.card_univ] using (r1_nonroot_card D S hs hz hfull).le
  intro f
  have hm : f∈Finset.univ.image (partner D S) := by rw [himage]; exact Finset.mem_univ _
  obtain ⟨g,_,he⟩ := Finset.mem_image.mp hm
  exact ⟨g,he⟩

def r1PartnerEquiv (hs : D.centralShell.card=8) (hz : D.centralDeep.card=1)
    (hfull : Fintype.card (Charge D S)=8) : PatchFace D S ≃ NonRootFace D S :=
  Equiv.ofBijective (partner D S) (r1_partner_bijective D S hs hz hfull)

theorem nonRootFace_shell (hz : D.centralDeep.card=1) (g : NonRootFace D S)
    {x : Fin D.m} (hx : x∈g.val.val) : x∈D.centralShell := by
  have hQ := (D.mem_centralFaces g.val).mp g.property.1 hx
  refine Finset.mem_inter.mpr ⟨hQ,?_⟩
  by_contra hnot
  have hdeep : x∈D.centralDeep := Finset.mem_sdiff.mpr ⟨hQ,hnot⟩
  have he : x=S.site := Finset.card_le_one.mp (by omega : D.centralDeep.card≤1)
    x hdeep S.site S.central_deep
  exact g.property.2 (he ▸ hx)

theorem face_third_exists (g : D.Face) {a b : Fin D.m}
    (ha : a∈g.val) (hb : b∈g.val) : ∃ x∈g.val,a≠x ∧ b≠x := by
  let _ := hb
  let f : IncidentFace D.center a := ⟨g,ha⟩
  by_cases he : b=other f 0
  · refine ⟨other f 1,other_mem f 1,(other_ne f 1).symm,?_⟩
    rw [he]
    exact other_distinct f
  · exact ⟨other f 0,other_mem f 0,(other_ne f 0).symm,he⟩

def earVertex (f : PatchFace D S) : Fin D.m := Classical.choose
  (face_third_exists D (partner D S f).val (partner_left D S f) (partner_right D S f))

theorem earVertex_spec (f : PatchFace D S) :
    earVertex D S f∈(partner D S f).val.val ∧
      other f.val 0≠earVertex D S f ∧ other f.val 1≠earVertex D S f :=
  Classical.choose_spec
    (face_third_exists D (partner D S f).val (partner_left D S f) (partner_right D S f))

theorem partner_vertices (f : PatchFace D S) :
    (partner D S f).val.val={other f.val 0,other f.val 1,earVertex D S f} :=
  (partner D S f).val.eq_three_members (other_distinct f.val)
    (earVertex_spec D S f).2.1 (earVertex_spec D S f).2.2
    (partner_left D S f) (partner_right D S f) (earVertex_spec D S f).1

theorem earVertex_not_neighbor (f : PatchFace D S) :
    ¬VoronoiAdjacent D.center S.site (earVertex D S f) := by
  intro ha
  rcases partner_root_neighbors D S f (earVertex_spec D S f).1 ha with he | he
  · exact (earVertex_spec D S f).2.1 he.symm
  · exact (earVertex_spec D S f).2.2 he.symm

theorem earVertex_shell (hz : D.centralDeep.card=1) (f : PatchFace D S) :
    earVertex D S f∈D.centralShell :=
  nonRootFace_shell D S hz (partner D S f) (earVertex_spec D S f).1

def earVertexMap (hz : D.centralDeep.card=1) (f : PatchFace D S) : NonNeighbor D S :=
  ⟨earVertex D S f,earVertex_shell D S hz f,earVertex_not_neighbor D S f⟩

def shellSplit (hz : ShellNeighbors D S) : Spoke D S ⊕ NonNeighbor D S ≃
    {v : Fin D.m // v∈D.centralShell} where
  toFun := Sum.elim (fun v => ⟨v.val,hz v.val v.property⟩) (fun v => ⟨v.val,v.property.1⟩)
  invFun v := if h : VoronoiAdjacent D.center S.site v.val then .inl ⟨v.val,h⟩
    else .inr ⟨v.val,v.property,h⟩
  left_inv v := by
    cases v with
    | inl v => dsimp only [Sum.elim]; rw [dite_eq_left v.property]
    | inr v => dsimp only [Sum.elim]; rw [dite_eq_right v.property.2]
  right_inv v := by
    dsimp only
    split_ifs <;> rfl

theorem spoke_card : Fintype.card (Spoke D S)=Fintype.card (Face D S) := by
  let e : Spoke D S ≃ {v : Fin D.m // v∈neighbors D.center S.site} :=
    { toFun := fun v => ⟨v.val,mem_neighbors.mpr v.property⟩
      invFun := fun v => ⟨v.val,mem_neighbors.mp v.property⟩
      left_inv := by intro v; rfl
      right_inv := by intro v; rfl }
  have hc := Fintype.card_congr e
  rw [Fintype.card_coe] at hc
  exact hc.trans (incident_card_eq_neighbor_card D.normalizedCover
    (mem_interiorSites.mp S.interior)).symm

theorem r1_nonneighbor_card (hs : D.centralShell.card=8) (hz : D.centralDeep.card=1)
    (hfull : Fintype.card (Charge D S)=8) :
    Fintype.card (NonNeighbor D S)=Fintype.card (PatchFace D S) := by
  have hsplit := Fintype.card_congr (shellSplit D S (single_deep_shell_neighbors D S hz))
  simp only [Fintype.card_sum,Fintype.card_coe] at hsplit
  rw [spoke_card D S] at hsplit
  have hstar := Fintype.card_congr (faceSplit D S)
  simp only [Fintype.card_sum] at hstar
  have hcharge := charge_card D S
  omega

theorem r1_earVertex_surjective (hs : D.centralShell.card=8) (hz : D.centralDeep.card=1)
    (hfull : Fintype.card (Charge D S)=8) : Function.Surjective (earVertexMap D S hz) := by
  intro x
  have hxm : x.val∈Finset.univ.image D.centralBoundary.vertex := by
    rw [D.centralBoundary.vertex_image]
    exact x.property.1
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hxm
  let g := D.centralBoundary.insideFace i
  obtain ⟨_,_,ha,_,_,_⟩ := directed_edge_owners D.normalizedCover g
    (D.centralBoundary.inside_edge i)
  have hx : x.val∈g.val := hi ▸ ha
  have hSx : S.site≠x.val := by
    intro he
    exact S.not_shell (he.symm ▸ (Finset.mem_inter.mp x.property.1).2)
  have hroot : S.site∉g.val := by
    intro hr
    exact x.property.2 (face_adjacent D g hSx hr hx)
  let G : NonRootFace D S :=
    ⟨g,(D.mem_centralFaces g).mpr (D.centralBoundary.inside_subset i),hroot⟩
  obtain ⟨f,hf⟩ := (r1_partner_bijective D S hs hz hfull).2 G
  have hm : x.val∈(partner D S f).val.val := by rw [hf]; exact hx
  rw [partner_vertices D S f] at hm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  have he : x.val=earVertex D S f := by
    rcases hm with h0 | h1 | h2
    · exact (x.property.2 (h0.symm ▸ endpoint_neighbor D S f.val 0)).elim
    · exact (x.property.2 (h1.symm ▸ endpoint_neighbor D S f.val 1)).elim
    · exact h2
  exact ⟨f,Subtype.ext he.symm⟩

private theorem injective_of_surjective_same_card {α β : Type*} [Fintype α] [Fintype β]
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
  rw [himage,Finset.card_univ,Finset.card_erase_of_mem (Finset.mem_univ b),
    Finset.card_univ,←hcard] at hc
  exact absurd hc (not_le_of_gt (Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨b⟩) zero_lt_one))

theorem r1_earVertex_bijective (hs : D.centralShell.card=8) (hz : D.centralDeep.card=1)
    (hfull : Fintype.card (Charge D S)=8) : Function.Bijective (earVertexMap D S hz) := by
  have hsur := r1_earVertex_surjective D S hs hz hfull
  exact ⟨injective_of_surjective_same_card (earVertexMap D S hz)
    (r1_nonneighbor_card D S hs hz hfull).symm hsur,hsur⟩

def r1EarVertexEquiv (hs : D.centralShell.card=8) (hz : D.centralDeep.card=1)
    (hfull : Fintype.card (Charge D S)=8) : PatchFace D S ≃ NonNeighbor D S :=
  Equiv.ofBijective (earVertexMap D S hz) (r1_earVertex_bijective D S hs hz hfull)

/-- This is a statement about all original central faces containing the
ear label. It rules out an unrecorded triangulated region behind a P edge. -/
theorem r1_ear_face_unique (hs : D.centralShell.card=8) (hz : D.centralDeep.card=1)
    (hfull : Fintype.card (Charge D S)=8) (f : PatchFace D S) (g : D.Face)
    (hg : g∈D.centralFaces) (hx : earVertex D S f∈g.val) : g=(partner D S f).val := by
  have hSx : S.site≠earVertex D S f := by
    intro he
    exact S.not_shell (he.symm ▸ (Finset.mem_inter.mp (earVertex_shell D S hz f)).2)
  have hroot : S.site∉g.val := by
    intro hr
    exact earVertex_not_neighbor D S f (face_adjacent D g hSx hr hx)
  obtain ⟨k,hk⟩ := (r1_partner_bijective D S hs hz hfull).2 ⟨g,hg,hroot⟩
  have hm : earVertex D S f∈(partner D S k).val.val := by rw [hk]; exact hx
  rw [partner_vertices D S k] at hm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  have he : earVertex D S f=earVertex D S k := by
    rcases hm with h0 | h1 | h2
    · exact (earVertex_not_neighbor D S f (h0.symm ▸ endpoint_neighbor D S k.val 0)).elim
    · exact (earVertex_not_neighbor D S f (h1.symm ▸ endpoint_neighbor D S k.val 1)).elim
    · exact h2
  have hf : f=k := (r1_earVertex_bijective D S hs hz hfull).1 (Subtype.ext he)
  subst k
  exact (congrArg Subtype.val hk).symm

/-- Every actual central neighbor of an ear is one of the two original
P endpoints, and both endpoints are actual neighbors. -/
theorem r1_ear_neighbors (hs : D.centralShell.card=8) (hz : D.centralDeep.card=1)
    (hfull : Fintype.card (Charge D S)=8) (f : PatchFace D S) {y : Fin D.m}
    (hy : y∈D.centralBlock) :
    VoronoiAdjacent D.center (earVertex D S f) y ↔ y=other f.val 0 ∨ y=other f.val 1 := by
  constructor
  · intro hxy
    obtain ⟨g,hxg,hyg,hgQ⟩ := DiskCovering.Geometry.CentralPatch.CentralPatchLink.original_edge_has_face
      D.normalizedCover D.centralRoot D.centralRoot_not_shell D.all_deep_in_centralBlock
      D.three_le_originalBlock
      (Finset.mem_inter.mp (earVertex_shell D S hz f)).1 hy hxy
    have he := r1_ear_face_unique D S hs hz hfull f g ((D.mem_centralFaces g).mpr hgQ) hxg
    rw [he,partner_vertices D S f] at hyg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hyg
    rcases hyg with h0 | h1 | h2
    · exact Or.inl h0
    · exact Or.inr h1
    · exact (hxy.1 h2.symm).elim
  · rintro (rfl | rfl)
    · exact face_adjacent D (partner D S f).val (earVertex_spec D S f).2.1.symm
        (earVertex_spec D S f).1 (partner_left D S f)
    · exact face_adjacent D (partner D S f).val (earVertex_spec D S f).2.2.symm
        (earVertex_spec D S f).1 (partner_right D S f)

theorem r1_nonneighbors_independent (hs : D.centralShell.card=8) (hz : D.centralDeep.card=1)
    (hfull : Fintype.card (Charge D S)=8) (x y : NonNeighbor D S) :
    ¬VoronoiAdjacent D.center x.val y.val := by
  obtain ⟨f,rfl⟩ := (r1_earVertex_bijective D S hs hz hfull).2 x
  intro hxy
  have hyQ := (Finset.mem_inter.mp y.property.1).1
  rcases (r1_ear_neighbors D S hs hz hfull f hyQ).mp hxy with he | he
  · exact y.property.2 (he.symm ▸ endpoint_neighbor D S f.val 0)
  · exact y.property.2 (he.symm ▸ endpoint_neighbor D S f.val 1)

theorem earVertex_mem_image (hz : D.centralDeep.card=1) (f : PatchFace D S) :
    earVertex D S f∈Finset.univ.image D.centralBoundary.vertex := by
  rw [D.centralBoundary.vertex_image]
  exact earVertex_shell D S hz f

def earIndex (hz : D.centralDeep.card=1) (f : PatchFace D S) : Fin D.centralBoundary.size :=
  Classical.choose (Finset.mem_image.mp (earVertex_mem_image D S hz f))

theorem earIndex_eq (hz : D.centralDeep.card=1) (f : PatchFace D S) :
    D.centralBoundary.vertex (earIndex D S hz f)=earVertex D S f :=
  (Classical.choose_spec (Finset.mem_image.mp (earVertex_mem_image D S hz f))).2

/-- The two endpoints are exactly the previous and next vertices of the
actual central rim. This pins down the ear's place in the physical cycle. -/
theorem r1_ear_endpoints_rim (hs : D.centralShell.card=8) (hz : D.centralDeep.card=1)
    (hfull : Fintype.card (Charge D S)=8) (f : PatchFace D S) :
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
    · simpa using (r1_ear_neighbors D S hs hz hfull f (Finset.mem_inter.mp (D.centralBoundary.vertex_mem p)).1).mp hadjp
    · simpa using (r1_ear_neighbors D S hs hz hfull f (Finset.mem_inter.mp (D.centralBoundary.vertex_mem n)).1).mp hadjn
  exact (Finset.eq_of_subset_of_card_le hsub (by simp [hpn])).symm

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
