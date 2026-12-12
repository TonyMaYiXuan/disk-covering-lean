module

public import DiskCovering.N27.Lower.Residual.MixedInnerOrder
public import DiskCovering.N27.Lower.Residual.OwnerChordGap
public import DiskCovering.Geometry.FiniteComplex.FiniteRingWordComplete

@[expose] public section

/-!
# The actual collar's owner projection has one cyclic direction

Only owners incident to an actual OI edge are retained in the ordered
outer projection.  Every real OO chord has an owner-only short-side
filling; its strict intermediate owners have no OI edge.  Its endpoints
are consequently consecutive in this ordered active-owner circle.
The same physical OO pair occurs in at most one mixed face.  The complete
mixed cycle is surjective on the active owners, so the common finite
ring-word theorem gives one direction around the whole outer circle.

This derives owner order from actual faces, rather than assuming the
planar order of a proposed annular diagram.
-/
namespace DiskCovering.N27.Lower.Residual.MixedIncidence
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi Classification.ActualFaceGeometry DiskCovering.N27.Lower.Geometry.FiniteDirectedCycles DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open DiskCovering.N27.Lower.Residual.OwnerArcFilling
open scoped Classical
noncomputable section
set_option maxHeartbeats 0
variable {R : ℝ} (C : ActualCompetitor R)

def outerIndex (e : Edge C) : Fin C.ownerCycle.count :=
  Classical.choose ((C.ownerCycle_exact e.val.1).mp e.property.1)

theorem outerIndex_spec (e : Edge C) : C.ownerCycle.owner (outerIndex C e)=e.val.1 :=
  Classical.choose_spec ((C.ownerCycle_exact e.val.1).mp e.property.1)

def active : Finset (Fin C.ownerCycle.count) := Finset.univ.image (outerIndex C)

def activeOrder : Fin (active C).card ↪o Fin C.ownerCycle.count :=
  (active C).orderEmbOfFin rfl

theorem activeOrder_image : Finset.univ.image (activeOrder C)=active C := by
  rw [activeOrder,Finset.image_orderEmbOfFin_univ]

theorem activeIndex_exists (e : Edge C) :
    ∃ j : Fin (active C).card,activeOrder C j=outerIndex C e := by
  have hm : outerIndex C e∈active C :=
    Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩
  rw [← activeOrder_image C] at hm
  obtain ⟨j,_hj,hj⟩ := Finset.mem_image.mp hm
  exact ⟨j,hj⟩

def activeIndex (e : Edge C) : Fin (active C).card :=
  Classical.choose (activeIndex_exists C e)

theorem activeIndex_spec (e : Edge C) : activeOrder C (activeIndex C e)=outerIndex C e :=
  Classical.choose_spec (activeIndex_exists C e)

theorem activeIndex_site (e : Edge C) :
    C.ownerCycle.owner (activeOrder C (activeIndex C e))=e.val.1 := by
  rw [activeIndex_spec,outerIndex_spec]

theorem active_edge (j : Fin (active C).card) :
    ∃ e : Edge C,e.val.1=C.ownerCycle.owner (activeOrder C j) := by
  have hm : activeOrder C j∈active C := (active C).orderEmbOfFin_mem rfl j
  obtain ⟨e,_he,he⟩ := Finset.mem_image.mp hm
  exact ⟨e,(outerIndex_spec C e).symm.trans (congrArg C.ownerCycle.owner he)⟩

theorem supporters_card_le_active : (DiskCovering.N27.Lower.Residual.OwnerArcFilling.supporters C).card≤(active C).card := by
  have hsub : DiskCovering.N27.Lower.Residual.OwnerArcFilling.supporters C⊆(active C).image C.ownerCycle.owner := by
    intro o ho
    obtain ⟨j,_hj,rfl⟩ := Finset.mem_image.mp ho
    let v := C.actualBoundary.vertex j
    have hv : v∉C.owners := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp
      (C.block_subset_nonowners (Finset.mem_inter.mp (C.actualBoundary.vertex_mem j)).1)
    let f := C.actualBoundary.outsideFace j
    have hoF : C.actualBoundary.support j∈f.val := by rw [C.actualBoundary.outside_vertices]; simp
    have hvF : v∈f.val := by rw [C.actualBoundary.outside_vertices]; simp [v]
    have hne : C.actualBoundary.support j≠v := fun h => hv (h ▸ C.actualBoundary.support_outer j)
    let e : Edge C := ⟨(C.actualBoundary.support j,v),C.actualBoundary.support_outer j,hv,
      C.face_adjacency f hoF hvF hne⟩
    exact Finset.mem_image.mpr ⟨outerIndex C e,
      Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩,outerIndex_spec C e⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ C.ownerCycle.owner_injective] at hc
  exact hc

/-- A physical OO edge connects consecutive members of the ordered
active-owner subset.  Missing original owners are exactly the harmless
strict interior labels of its short-side filling. -/
theorem active_neighbors_of_adj (hB : C.ownerCycle.count≤17)
    (ha : C.outsideBlock.card=0) (hcount : 6≤(DiskCovering.N27.Lower.Residual.OwnerArcFilling.supporters C).card)
    (i j : Fin (active C).card)
    (hadj : VoronoiAdjacent C.centers
      (C.ownerCycle.owner (activeOrder C i)) (C.ownerCycle.owner (activeOrder C j))) :
    finRotate (active C).card i=j ∨ finRotate (active C).card j=i := by
  have hij : i≠j := fun h => hadj.1 (congrArg (fun q => C.ownerCycle.owner (activeOrder C q)) h)
  obtain ⟨length,hpos,hdir⟩ := owner_chord_gap C hB ha hcount
    (activeOrder C i) (activeOrder C j) hadj
  have hl : length.val≤4 := by have := length.isLt; omega
  have hlt : length.val<C.ownerCycle.count := by
    have := C.ownerCycle_count_ge_fourteen
    omega
  have hB18 : C.ownerCycle.count≤18 := by omega
  have no_between (a b : Fin (active C).card)
      (he : DiskCovering.N27.Lower.Residual.OwnerArcData.point (activeOrder C a) length.val=activeOrder C b)
      (hu : InteriorUnused C (activeOrder C a) length.val) :
      ∀ k : Fin (active C).card,¬cyclicBetween (activeOrder C a) (activeOrder C b) (activeOrder C k) := by
    intro k hk
    have hk' : cyclicBetween (activeOrder C a)
        (DiskCovering.N27.Lower.Residual.OwnerArcData.point (activeOrder C a) length.val) (activeOrder C k) := by
      rw [he]
      exact hk
    obtain ⟨q,hq0,hql,hq⟩ :=
      (DiskCovering.N27.Lower.Residual.OwnerArcData.between_iff hB18 hl hpos hlt (activeOrder C a) (activeOrder C k)).mp hk'
    obtain ⟨e,heowner⟩ := active_edge C k
    have howner : C.ownerCycle.owner (DiskCovering.N27.Lower.Residual.OwnerArcData.point (activeOrder C a) q.val)=e.val.1 :=
      (congrArg C.ownerCycle.owner hq).trans heowner.symm
    apply hu q.val hq0 hql e.val.2 e.property.2.1
    rw [howner]
    exact e.property.2.2
  rcases hdir with ⟨he,hu⟩|⟨he,hu⟩
  · exact Or.inl (next_of_no_between (activeOrder C) i j hij (no_between i j he hu))
  · exact Or.inr (next_of_no_between (activeOrder C) j i hij.symm (no_between j i he hu))

variable (ha : C.outsideBlock.card=0)

def outerWord (i : Fin (actualMixedCycle C ha).length) : Fin (active C).card :=
  activeIndex C ((actualMixedCycle C ha).vertex i)

theorem outerWord_spec (i : Fin (actualMixedCycle C ha).length) :
    C.ownerCycle.owner (activeOrder C (outerWord C ha i))=
      ((actualMixedCycle C ha).vertex i).val.1 := activeIndex_site C _

theorem outerWord_surjective : Function.Surjective (outerWord C ha) := by
  intro j
  obtain ⟨e,he⟩ := active_edge C j
  obtain ⟨i,hi⟩ := (actualMixedCycle C ha).vertex_surjective e
  refine ⟨i,?_⟩
  apply (activeOrder C).injective
  apply C.ownerCycle.owner_injective
  rw [outerWord_spec,hi,he]

theorem outer_steps (hB : C.ownerCycle.count≤17)
    (hcount : 6≤(DiskCovering.N27.Lower.Residual.OwnerArcFilling.supporters C).card)
    (i : Fin (actualMixedCycle C ha).length) :
    outerWord C ha i=outerWord C ha (finRotate (actualMixedCycle C ha).length i) ∨
    outerWord C ha (finRotate (actualMixedCycle C ha).length i)=
      finRotate (active C).card (outerWord C ha i) ∨
    outerWord C ha i=finRotate (active C).card
      (outerWord C ha (finRotate (actualMixedCycle C ha).length i)) := by
  by_cases he : outerWord C ha i=outerWord C ha (finRotate (actualMixedCycle C ha).length i)
  · exact Or.inl he
  · let K := actualMixedCycle C ha
    let f := cycleFace C ha i
    have hm := (system C).transitionFace_incident K i
    have he₀ := (mem_incident C f (K.vertex i)).mp hm.1
    have he₁ := (mem_incident C f (K.vertex (finRotate K.length i))).mp hm.2
    have hinj : Function.Injective (fun j : Fin (active C).card =>
        C.ownerCycle.owner (activeOrder C j)) := C.ownerCycle.owner_injective.comp (activeOrder C).injective
    have hadj : VoronoiAdjacent C.centers
        (C.ownerCycle.owner (activeOrder C (outerWord C ha i)))
        (C.ownerCycle.owner (activeOrder C (outerWord C ha (finRotate K.length i)))) := by
      apply C.face_adjacency f.val ?_ ?_ (hinj.ne he)
      · rw [outerWord_spec]
        exact he₀.1
      · rw [outerWord_spec]
        exact he₁.1
    rcases active_neighbors_of_adj C hB ha hcount _ _ hadj with h|h
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h.symm)

theorem outer_steps_unique (hB : C.ownerCycle.count≤17)
    (hcount : 6≤(DiskCovering.N27.Lower.Residual.OwnerArcFilling.supporters C).card)
    (i j : Fin (actualMixedCycle C ha).length)
    (hi : outerWord C ha i≠outerWord C ha (finRotate (actualMixedCycle C ha).length i))
    (_hj : outerWord C ha j≠outerWord C ha (finRotate (actualMixedCycle C ha).length j))
    (he : s(outerWord C ha i,outerWord C ha (finRotate (actualMixedCycle C ha).length i))=
      s(outerWord C ha j,outerWord C ha (finRotate (actualMixedCycle C ha).length j))) : i=j := by
  let K := actualMixedCycle C ha
  let f := cycleFace C ha i
  let g := cycleFace C ha j
  let a := activeOrder C (outerWord C ha i)
  let b := activeOrder C (outerWord C ha (finRotate K.length i))
  have hmI := (system C).transitionFace_incident K i
  have hmJ := (system C).transitionFace_incident K j
  have hfa : C.ownerCycle.owner a∈f.val.val := by
    rw [outerWord_spec]
    exact ((mem_incident C f _).mp hmI.1).1
  have hfb : C.ownerCycle.owner b∈f.val.val := by
    rw [outerWord_spec]
    exact ((mem_incident C f _).mp hmI.2).1
  have hj₀ : C.ownerCycle.owner (activeOrder C (outerWord C ha j))∈g.val.val := by
    rw [outerWord_spec]
    exact ((mem_incident C g _).mp hmJ.1).1
  have hj₁ : C.ownerCycle.owner (activeOrder C (outerWord C ha (finRotate K.length j)))∈g.val.val := by
    rw [outerWord_spec]
    exact ((mem_incident C g _).mp hmJ.2).1
  have hga : C.ownerCycle.owner a∈g.val.val := by
    rcases Sym2.eq_iff.mp he with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
    · simpa only [a,h₀] using hj₀
    · simpa only [a,h₀] using hj₁
  have hgb : C.ownerCycle.owner b∈g.val.val := by
    rcases Sym2.eq_iff.mp he with ⟨_,h₁⟩|⟨_,h₁⟩
    · simpa only [b,K,h₁] using hj₁
    · simpa only [b,K,h₁] using hj₀
  have hab : a≠b := (activeOrder C).injective.ne hi
  have hadj := C.face_adjacency f.val hfa hfb (C.ownerCycle.owner_injective.ne hab)
  have hspan : Classification.ShortPaths.cyclicSpan a b≤4 := by
    have hadj' : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.centers).Adj
        (C.ownerCycle.owner a) (C.ownerCycle.owner b) := hadj
    have h := C.owner_one_edge_span (SimpleGraph.Walk.cons hadj' SimpleGraph.Walk.nil) (by simp)
    have hc := C.ownerCycle_count
    omega
  have hfg := mixed_owner_pair_unique C (by omega) ha hcount a b hab hspan f g hfa hfb hga hgb
  exact cycleFace_injective C ha hfg

/-- The complete actual owner projection follows one common direction.
This theorem retains all OII stationary transitions and every actual OOI
face; no source word or asserted annular order is an input. -/
theorem outer_orientation (hB : C.ownerCycle.count≤17)
    (hcount : 6≤(DiskCovering.N27.Lower.Residual.OwnerArcFilling.supporters C).card) :
    (∀ i,outerWord C ha i=outerWord C ha (finRotate (actualMixedCycle C ha).length i) ∨
      outerWord C ha (finRotate (actualMixedCycle C ha).length i)=
        finRotate (active C).card (outerWord C ha i)) ∨
    (∀ i,outerWord C ha i=outerWord C ha (finRotate (actualMixedCycle C ha).length i) ∨
      outerWord C ha i=finRotate (active C).card
        (outerWord C ha (finRotate (actualMixedCycle C ha).length i))) := by
  have hlarge : 3≤(active C).card := by
    have hc := supporters_card_le_active C
    omega
  exact cyclic_word_ring_orientation_surjective hlarge (outerWord C ha)
    (outerWord_surjective C ha) (outer_steps C ha hB hcount)
    (outer_steps_unique C ha hB hcount)


end
end DiskCovering.N27.Lower.Residual.MixedIncidence
