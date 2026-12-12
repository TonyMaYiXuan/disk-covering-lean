module

public import DiskCovering.N23.Lower.Classification.LocalEarTriangleCapacity
public import DiskCovering.N23.Lower.Classification.B15CapEndMate

@[expose] public section

/-! Six actual charges in a seven-edge central rim leave exactly one
unselected edge. Selection here means an original charge EDGE, not its
support owner. Every rim edge incident to a root neighbor is selected,
so the omitted edge joins two actual nonneighbors. There are exactly
three nonneighbors. No injectivity of all seven support owners is used.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

def selectedRimEdges (hz : ShellNeighbors D S) : Finset (Fin D.centralBoundary.size) :=
  Finset.univ.image (chargeEdge D S hz)

def nonneighborRimIndices : Finset (Fin D.centralBoundary.size) :=
  Finset.univ.filter (fun i=>¬VoronoiAdjacent D.center S.site (D.centralBoundary.vertex i))

theorem portEdge_mem_selectedRimEdges (hz : ShellNeighbors D S) (p : Port D S) :
    portEdge D S hz p.1 p.2∈selectedRimEdges D S hz := by
  by_cases hn : normal D S p.1
  · refine Finset.mem_image.mpr ⟨.inl ⟨p.1,hn⟩,Finset.mem_univ _,?_⟩
    change normalIndex D S p.1 hn=portEdge D S hz p.1 p.2
    exact (normal_portEdge D S hz p.1 hn p.2).symm
  · exact Finset.mem_image.mpr ⟨.inr (⟨p.1,hn⟩,p.2),Finset.mem_univ _,rfl⟩

theorem selectedRimEdges_card (hz : ShellNeighbors D S) :
    (selectedRimEdges D S hz).card=Fintype.card (Charge D S) := by
  rw [selectedRimEdges,Finset.card_image_of_injective _ (chargeEdge_injective D S hz)]
  simp only [Finset.card_univ]

private theorem port_edge_has_neighbor (hz : ShellNeighbors D S) (p : Port D S) :
    VoronoiAdjacent D.center S.site (D.centralBoundary.vertex (portEdge D S hz p.1 p.2)) ∨
      VoronoiAdjacent D.center S.site (D.centralBoundary.vertex
        (finRotate D.centralBoundary.size (portEdge D S hz p.1 p.2))) := by
  have h := endpoint_neighbor D S p.1 p.2
  rcases port_incident D S hz p.1 p.2 with he | he
  · exact Or.inl (he ▸ h)
  · exact Or.inr (he ▸ h)

/-- The reverse implication is produced from the two real root-spoke
faces at the chosen rim endpoint. Thus no planar matching is assumed.
-/
theorem mem_selectedRimEdges_iff (hz : ShellNeighbors D S)
    (i : Fin D.centralBoundary.size) :
    i∈selectedRimEdges D S hz ↔
      VoronoiAdjacent D.center S.site (D.centralBoundary.vertex i) ∨
      VoronoiAdjacent D.center S.site
        (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)) := by
  constructor
  · intro hi
    obtain ⟨c,_,he⟩ := Finset.mem_image.mp hi
    cases c with
    | inl f =>
      have h := port_edge_has_neighbor D S hz (f.val,0)
      rw [normal_portEdge D S hz f.val f.property 0] at h
      change normalIndex D S f.val f.property=i at he
      rwa [he] at h
    | inr p =>
      have h := port_edge_has_neighbor D S hz (p.1.val,p.2)
      change portEdge D S hz p.1.val p.2=i at he
      rwa [he] at h
  · rintro (hi | hi)
    · obtain ⟨p,q,_,_,_,_,_,hq⟩ := root_neighbor_rim_ports D S hz i hi
      exact hq ▸ portEdge_mem_selectedRimEdges D S hz q
    · obtain ⟨p,q,_,_,_,_,hp,_⟩ := root_neighbor_rim_ports D S hz
        (finRotate D.centralBoundary.size i) hi
      have hp' : portEdge D S hz p.1 p.2=i := by
        simpa only [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous,Equiv.symm_apply_apply] using hp
      exact hp' ▸ portEdge_mem_selectedRimEdges D S hz p

theorem rim_edge_unselected_iff (hz : ShellNeighbors D S)
    (i : Fin D.centralBoundary.size) :
    i∉selectedRimEdges D S hz ↔
      i∈nonneighborRimIndices D S ∧
      finRotate D.centralBoundary.size i∈nonneighborRimIndices D S := by
  rw [mem_selectedRimEdges_iff]
  simp only [nonneighborRimIndices,Finset.mem_filter,Finset.mem_univ,true_and,not_or]

/-- Exact complement in the original seven-edge rim. It is not an
assertion that the omitted edge has a new support owner.
-/
theorem six_charge_rim_gap (hz : ShellNeighbors D S)
    (hs : D.centralShell.card=7) (hc : Fintype.card (Charge D S)=6) :
    ∃ e : Fin D.centralBoundary.size,
      (Finset.univ\selectedRimEdges D S hz)={e} ∧
      e∈nonneighborRimIndices D S ∧
      finRotate D.centralBoundary.size e∈nonneighborRimIndices D S := by
  have hsize : D.centralBoundary.size=7 := D.centralBoundary_size.trans hs
  have hcard : (Finset.univ\selectedRimEdges D S hz).card=1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
      Fintype.card_fin,selectedRimEdges_card D S hz,hc]
    omega
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp hcard
  have hnot : e∉selectedRimEdges D S hz := by
    have hm : e∈Finset.univ\selectedRimEdges D S hz := by rw [he];simp
    exact (Finset.mem_sdiff.mp hm).2
  exact ⟨e,he,(rim_edge_unselected_iff D S hz e).mp hnot⟩

private def nonneighborIndexEquiv : {i : Fin D.centralBoundary.size //
    ¬VoronoiAdjacent D.center S.site (D.centralBoundary.vertex i)}≃NonNeighbor D S :=
  Equiv.ofBijective
    (fun i => ⟨D.centralBoundary.vertex i.val,D.centralBoundary.vertex_mem i.val,i.property⟩)
    (by
      constructor
      · intro i j h
        exact Subtype.ext (D.centralBoundary.vertex.injective (congrArg Subtype.val h))
      · intro x
        have hx : x.val∈Finset.univ.image D.centralBoundary.vertex := by
          rw [D.centralBoundary.vertex_image]
          exact x.property.1
        obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx
        have hn : ¬VoronoiAdjacent D.center S.site (D.centralBoundary.vertex i) := by
          rw [hi]
          exact x.property.2
        exact ⟨⟨i,hn⟩,Subtype.ext hi⟩)

theorem two_normal_two_patch_nonneighbor_card (hz : ShellNeighbors D S)
    (hs : D.centralShell.card=7)
    (hn : Fintype.card (NormalFace D S)=2)
    (hp : Fintype.card (PatchFace D S)=2) :
    (nonneighborRimIndices D S).card=3 := by
  have hsplit := Fintype.card_congr (shellSplit D S hz)
  simp only [Fintype.card_sum,Fintype.card_coe] at hsplit
  rw [spoke_card D S] at hsplit
  have hfaces := Fintype.card_congr (faceSplit D S)
  simp only [Fintype.card_sum,hn,hp] at hfaces
  have he := Fintype.card_congr (nonneighborIndexEquiv D S)
  rw [Fintype.card_subtype (fun i : Fin D.centralBoundary.size =>
    ¬VoronoiAdjacent D.center S.site (D.centralBoundary.vertex i))] at he
  change (nonneighborRimIndices D S).card=Fintype.card (NonNeighbor D S) at he
  omega

/-- The third nonneighbor is the only label left after the two ends
of the missing original edge. This is the exact two-point/one-point
rim-run split, with no catalogue of labelled cyclic words.
-/
theorem six_charge_nonneighbor_split (hz : ShellNeighbors D S)
    (hs : D.centralShell.card=7)
    (hn : Fintype.card (NormalFace D S)=2)
    (hp : Fintype.card (PatchFace D S)=2) :
    ∃ e t : Fin D.centralBoundary.size,
      (Finset.univ\selectedRimEdges D S hz)={e} ∧
      t≠e ∧ t≠finRotate D.centralBoundary.size e ∧
      nonneighborRimIndices D S={e,finRotate D.centralBoundary.size e,t} ∧
      ((finRotate D.centralBoundary.size).symm t)∈selectedRimEdges D S hz ∧
      t∈selectedRimEdges D S hz := by
  have hc : Fintype.card (Charge D S)=6 := by rw [charge_card D S,hn,hp]
  obtain ⟨e,he,hem,hen⟩ := six_charge_rim_gap D S hz hs hc
  have hne : e≠finRotate D.centralBoundary.size e :=
    (DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by have h:=D.centralBoundary.size_ge_three;omega) e).symm
  have hsub : ({e,finRotate D.centralBoundary.size e} : Finset (Fin D.centralBoundary.size))⊆
      nonneighborRimIndices D S := by
    intro i hi
    rcases (show i=e ∨ i=finRotate D.centralBoundary.size e by simpa using hi) with rfl | rfl
    · exact hem
    · exact hen
  have hcard : (nonneighborRimIndices D S\{e,finRotate D.centralBoundary.size e}).card=1 := by
    rw [Finset.card_sdiff_of_subset hsub,two_normal_two_patch_nonneighbor_card D S hz hs hn hp,
      Finset.card_pair hne]
  obtain ⟨t,ht⟩ := Finset.card_eq_one.mp hcard
  have htm : t∈nonneighborRimIndices D S\{e,finRotate D.centralBoundary.size e} := by
    rw [ht];simp
  have hte : t≠e := fun h=>(Finset.mem_sdiff.mp htm).2 (by simp [h])
  have htn : t≠finRotate D.centralBoundary.size e :=
    fun h=>(Finset.mem_sdiff.mp htm).2 (by simp [h])
  have hfull : nonneighborRimIndices D S={e,finRotate D.centralBoundary.size e,t} := by
    have hh := Finset.sdiff_union_of_subset hsub
    rw [ht] at hh
    rw [←hh,Finset.singleton_union,Finset.insert_comm t e,
      Finset.pair_comm t (finRotate D.centralBoundary.size e)]
  have hused (i : Fin D.centralBoundary.size) (hi : i≠e) :
      i∈selectedRimEdges D S hz := by
    by_contra h
    have hm : i∈Finset.univ\selectedRimEdges D S hz := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩
    rw [he,Finset.mem_singleton] at hm
    exact hi hm
  refine ⟨e,t,he,hte,htn,hfull,?_,hused t hte⟩
  apply hused
  intro hi
  have he' := congrArg (finRotate D.centralBoundary.size) hi
  rw [Equiv.apply_symm_apply] at he'
  exact htn he'

/-- There are three actual nonroot central faces in this star. Two
are the distinct original patch partners; the third is retained below.
-/
theorem two_normal_two_patch_nonroot_card (hd : D.centralDeep.card=1)
    (hs : D.centralShell.card=7)
    (hn : Fintype.card (NormalFace D S)=2)
    (hp : Fintype.card (PatchFace D S)=2) :
    Fintype.card (NonRootFace D S)=3 := by
  have hc := D.single_deep_face_count hd
  have hsize := D.centralBoundary_size
  have hsplit := centralSplit_card D S
  have hf := Fintype.card_congr (faceSplit D S)
  simp only [Fintype.card_sum] at hf
  omega

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
