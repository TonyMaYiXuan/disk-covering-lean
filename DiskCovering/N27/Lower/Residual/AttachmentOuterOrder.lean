module

public import DiskCovering.N27.Lower.Residual.AttachmentInnerOrder
public import DiskCovering.N27.Lower.Residual.MixedOuterOrder

@[expose] public section

/-! The owner projection of the main mixed component with one outside
label.  A short owner-chord filling is zero on this whole component,
because all its OI coordinates vanish and one of its actual shell
supporters is outside the short arc.  Consequently no interior owner
of that arc occurs in this component, even if another component occupies
the short-side pocket.  The proof keeps these possible extra components
and does not infer global connectivity. -/
namespace DiskCovering.N27.Lower.Residual.AttachmentBoundary
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi Classification.ActualFaceGeometry DiskCovering.N27.Lower.Geometry.FiniteDirectedCycles DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open DiskCovering.N27.Lower.Residual.OwnerArcFilling DiskCovering.N27.Lower.Geometry.FiniteTriangleFan DiskCovering.Geometry.FiniteComplex.FiniteTriangleFan
open scoped Classical
noncomputable section
set_option maxHeartbeats 0
variable {R : ℝ} (C : ActualCompetitor R)

def outerIndex (e : Edge C) : Fin C.ownerCycle.count := DiskCovering.N27.Lower.Residual.MixedIncidence.outerIndex C e.val

theorem outerIndex_spec (e : Edge C) : C.ownerCycle.owner (outerIndex C e)=e.val.val.1 :=
  DiskCovering.N27.Lower.Residual.MixedIncidence.outerIndex_spec C e.val

def active : Finset (Fin C.ownerCycle.count) := Finset.univ.image (outerIndex C)
def activeOrder : Fin (active C).card ↪o Fin C.ownerCycle.count := (active C).orderEmbOfFin rfl

theorem activeOrder_image : Finset.univ.image (activeOrder C)=active C := by
  rw [activeOrder,Finset.image_orderEmbOfFin_univ]

theorem activeIndex_exists (e : Edge C) :
    ∃ j : Fin (active C).card,activeOrder C j=outerIndex C e := by
  have hm : outerIndex C e∈active C := Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩
  rw [← activeOrder_image C] at hm
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hm
  exact ⟨j,hj⟩

def activeIndex (e : Edge C) : Fin (active C).card := (activeIndex_exists C e).choose

theorem activeIndex_spec (e : Edge C) : activeOrder C (activeIndex C e)=outerIndex C e :=
  (activeIndex_exists C e).choose_spec

theorem activeIndex_site (e : Edge C) :
    C.ownerCycle.owner (activeOrder C (activeIndex C e))=e.val.val.1 := by
  rw [activeIndex_spec,outerIndex_spec]

theorem active_edge (j : Fin (active C).card) :
    ∃ e : Edge C,e.val.val.1=C.ownerCycle.owner (activeOrder C j) := by
  have hm : activeOrder C j∈active C := (active C).orderEmbOfFin_mem rfl j
  obtain ⟨e,_,he⟩ := Finset.mem_image.mp hm
  exact ⟨e,(outerIndex_spec C e).symm.trans (congrArg C.ownerCycle.owner he)⟩

theorem supporters_card_le_active (ha : C.outsideBlock.card=1) :
    (DiskCovering.N27.Lower.Residual.OwnerArcFilling.supporters C).card≤(active C).card := by
  have hsub : DiskCovering.N27.Lower.Residual.OwnerArcFilling.supporters C⊆(active C).image C.ownerCycle.owner := by
    intro o ho
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ho
    let v := C.actualBoundary.vertex j
    have hv : v∉C.owners := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp
      (C.block_subset_nonowners (Finset.mem_inter.mp (C.actualBoundary.vertex_mem j)).1)
    let f := C.actualBoundary.outsideFace j
    have hoF : C.actualBoundary.support j∈f.val := by rw [C.actualBoundary.outside_vertices];simp
    have hvF : v∈f.val := by rw [C.actualBoundary.outside_vertices];simp [v]
    have hne : C.actualBoundary.support j≠v := fun h => hv (h ▸ C.actualBoundary.support_outer j)
    let e : DiskCovering.N27.Lower.Residual.MixedIncidence.Edge C := ⟨(C.actualBoundary.support j,v),
      C.actualBoundary.support_outer j,hv,C.face_adjacency f hoF hvF hne⟩
    let E : Edge C := ⟨e,⟨boundaryFace C ha j,
      (DiskCovering.N27.Lower.Residual.MixedIncidence.mem_incident C _ e).mpr ⟨hoF,hvF⟩⟩⟩
    exact Finset.mem_image.mpr ⟨outerIndex C E,
      Finset.mem_image.mpr ⟨E,Finset.mem_univ _,rfl⟩,outerIndex_spec C E⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ C.ownerCycle.owner_injective] at hc
  exact hc

theorem coeff_constant_reachable (F : ActualFaceFilling C)
    (hzero : ∀ (e : ActualEdge C.centers) (v : Fin C.siteCount),
      v∉C.owners → v∈e.val → F.chain e=0)
    (f g : DiskCovering.N27.Lower.Residual.MixedIncidence.Face C)
    (hreach : (DiskCovering.N27.Lower.Residual.MixedIncidence.system C).graph.Reachable f g) :
    F.coeff f.val=F.coeff g.val := by
  have hstep {p q : DiskCovering.N27.Lower.Residual.MixedIncidence.Face C}
      (hpq : (DiskCovering.N27.Lower.Residual.MixedIncidence.system C).graph.Adj p q) : F.coeff p.val=F.coeff q.val := by
    obtain ⟨_,e,hep,heq⟩ := hpq
    have hp := (DiskCovering.N27.Lower.Residual.MixedIncidence.mem_incident C p e).mp hep
    have hq := (DiskCovering.N27.Lower.Residual.MixedIncidence.mem_incident C q e).mp heq
    let d := C.actualPairEdge e.val.1 e.val.2 e.property.2.2
    exact F.coeff_eq_of_shared_zero_edge d p.val q.val
      ((p.val.linkTriangle_edge _ _).mpr ⟨e.property.2.2.1,hp⟩)
      ((q.val.linkTriangle_edge _ _).mpr ⟨e.property.2.2.1,hq⟩)
      (hzero d e.val.2 e.property.2.1 (by simp [d,Classification.ActualCompetitor.actualPairEdge]))
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => rfl
  | cons hadj p ih => exact (hstep hadj).trans ih

/-- The short-side filling is zero on every face of the selected main
component.  It may have nonzero faces in other mixed components. -/
theorem component_coeff_zero (ha : C.outsideBlock.card=1)
    (start : Fin C.ownerCycle.count) (length : ℕ)
    (chord : (actualLinkSkeleton C.centers).Adj (site C start 0) (site C start length))
    (hcount : length+1<(supporters C).card) (f : Face C) :
    (filling C start length chord).coeff f.val.val=0 := by
  let F := filling C start length chord
  obtain ⟨escape,hout⟩ := escape_support C start length hcount
  let g := DiskCovering.N27.Lower.Residual.MixedIncidence.boundaryFace C escape
  have hg : F.coeff g.val=0 := by
    apply F.coeff_zero_at_owner (C.actualBoundary.support_outer escape)
      (fun e he => closedChain_zero_outside C start length chord e _ hout he) g.val
    change C.actualBoundary.support escape∈(C.actualBoundary.outsideFace escape).val
    rw [C.actualBoundary.outside_vertices]
    simp
  have hr : (DiskCovering.N27.Lower.Residual.MixedIncidence.system C).graph.Reachable f.val g :=
    f.property.symm.trans (all_boundary_reachable C ha escape)
  apply (coeff_constant_reachable C F ?_ f.val g hr).trans hg
  intro e v hv he
  exact closedChain_zero_outside C start length chord e v
    (fun hm => hv (vertices_owners C start length hm)) he

theorem arc_interior_inactive (ha : C.outsideBlock.card=1)
    (hB : C.ownerCycle.count≤18) (start : Fin C.ownerCycle.count)
    {length j : ℕ} (hl : length≤4) (hlower : 2≤length) (hlt : length<C.ownerCycle.count)
    (hj0 : 0<j) (hjl : j<length)
    (chord : (actualLinkSkeleton C.centers).Adj (site C start 0) (site C start length))
    (hcount : length+1<(supporters C).card) (e : Edge C) :
    e.val.val.1≠site C start j := by
  intro he
  obtain ⟨f,hf⟩ := e.property
  have hof := ((DiskCovering.N27.Lower.Residual.MixedIncidence.mem_incident C f.val e.val).mp hf).1
  rw [he] at hof
  have hone := interior_face_coeff_one C hB start hl hlower hlt hj0 hjl chord f.val.val hof
  have hzero := component_coeff_zero C ha start length chord hcount f
  exact zero_ne_one (hzero.symm.trans hone)

theorem mixed_unique_on_arc (ha : C.outsideBlock.card=1)
    (hB : C.ownerCycle.count≤18) (start : Fin C.ownerCycle.count)
    {length : ℕ} (hl : length≤4) (hlower : 0<length) (hlt : length<C.ownerCycle.count)
    (hcount : length+1<(supporters C).card) (f g : Face C)
    (hfa : site C start 0∈f.val.val.val) (hfb : site C start length∈f.val.val.val)
    (hga : site C start 0∈g.val.val.val) (hgb : site C start length∈g.val.val.val) : f=g := by
  have hinj := arc_site_injective C hB start hl hlt
  have hne : site C start 0≠site C start length := by
    intro h
    have he : (⟨0,by omega⟩ : Fin (length+1))=⟨length,by omega⟩ := hinj h
    have hv : (0 : ℕ)=length := congrArg Fin.val he
    omega
  by_cases hone : length=1
  · subst length
    have hf : s(C.ownerCycle.owner start,C.ownerCycle.owner (C.ownerCycle.next start))∈
        f.val.val.linkTriangle.edges := by
      apply (f.val.val.linkTriangle_edge _ _).mpr
      simpa only [site,index_zero,index_succ] using And.intro hne (And.intro hfa hfb)
    have hg : s(C.ownerCycle.owner start,C.ownerCycle.owner (C.ownerCycle.next start))∈
        g.val.val.linkTriangle.edges := by
      apply (g.val.val.linkTriangle_edge _ _).mpr
      simpa only [site,index_zero,index_succ] using And.intro hne (And.intro hga hgb)
    have hfu := (C.actualLink_boundary_face_unique start).choose_spec.2 f.val.val hf
    have hgu := (C.actualLink_boundary_face_unique start).choose_spec.2 g.val.val hg
    exact Subtype.ext (Subtype.ext (hfu.trans hgu.symm))
  · have htwo : 2≤length := by omega
    have chord := C.face_adjacency f.val.val hfa hfb hne
    obtain ⟨q,hq,hqa,hqb⟩ := selected_face_on_chord C hB start hl htwo hlt chord
    have hqf : f.val.val≠q := by
      intro h
      exact (Finset.mem_filter.mp hq).2
        (h ▸ component_coeff_zero C ha start length chord hcount f)
    have hqg : g.val.val≠q := by
      intro h
      exact (Finset.mem_filter.mp hq).2
        (h ▸ component_coeff_zero C ha start length chord hcount g)
    let e := C.actualPairEdge (site C start 0) (site C start length) chord
    have hp := C.actualEdge_faces_eq_pair e f.val.val q hqf
      ((f.val.val.linkTriangle_edge _ _).mpr ⟨hne,hfa,hfb⟩)
      ((q.linkTriangle_edge _ _).mpr ⟨hne,hqa,hqb⟩)
    have hgm : g.val.val∈({f.val.val,q} : Finset C.Face) := by
      rw [← hp]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (g.val.val.linkTriangle_edge _ _).mpr ⟨hne,hga,hgb⟩⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hgm
    rcases hgm with h|h
    · exact (Subtype.ext (Subtype.ext h)).symm
    · exact False.elim (hqg h)

theorem mixed_owner_pair_unique (ha : C.outsideBlock.card=1)
    (hB : C.ownerCycle.count≤18) (hcount : 6≤(supporters C).card)
    (u v : Fin C.ownerCycle.count) (huv : u≠v) (hspan : Classification.ShortPaths.cyclicSpan u v≤4)
    (f g : Face C)
    (hfu : C.ownerCycle.owner u∈f.val.val.val) (hfv : C.ownerCycle.owner v∈f.val.val.val)
    (hgu : C.ownerCycle.owner u∈g.val.val.val) (hgv : C.ownerCycle.owner v∈g.val.val.val) : f=g := by
  have hlower := C.ownerCycle_count_ge_fourteen
  obtain ⟨length,hpos,hcase⟩ := DiskCovering.N27.Lower.Residual.OwnerArcData.short_arc hB hlower u v huv hspan
  have hl : length.val≤4 := by have := length.isLt;omega
  have hlt : length.val<C.ownerCycle.count := by omega
  have hp : length.val+1<(supporters C).card := by omega
  rcases hcase with h|h
  · have hpt : site C u length.val=C.ownerCycle.owner v := by
      change C.ownerCycle.owner (DiskCovering.N27.Lower.Residual.OwnerArcData.point u length.val)=_; rw [h]
    apply mixed_unique_on_arc C ha hB u hl hpos hlt hp f g
    · exact hfu
    · rw [hpt]; exact hfv
    · exact hgu
    · rw [hpt]; exact hgv
  · have hpt : site C v length.val=C.ownerCycle.owner u := by
      change C.ownerCycle.owner (DiskCovering.N27.Lower.Residual.OwnerArcData.point v length.val)=_; rw [h]
    apply mixed_unique_on_arc C ha hB v hl hpos hlt hp f g
    · exact hfv
    · rw [hpt]; exact hfu
    · exact hgv
    · rw [hpt]; exact hgu

theorem active_neighbors_of_adj (ha : C.outsideBlock.card=1)
    (hB : C.ownerCycle.count≤17) (hcount : 6≤(supporters C).card)
    (i j : Fin (active C).card)
    (hadj : VoronoiAdjacent C.centers
      (C.ownerCycle.owner (activeOrder C i)) (C.ownerCycle.owner (activeOrder C j))) :
    finRotate (active C).card i=j ∨ finRotate (active C).card j=i := by
  have hij : i≠j := fun h => hadj.1 (congrArg (fun q => C.ownerCycle.owner (activeOrder C q)) h)
  have hab : activeOrder C i≠activeOrder C j := (activeOrder C).injective.ne hij
  have hspan : Classification.ShortPaths.cyclicSpan (activeOrder C i) (activeOrder C j)≤4 := by
    have hadj' : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.centers).Adj _ _ := hadj
    have h := C.owner_one_edge_span (SimpleGraph.Walk.cons hadj' SimpleGraph.Walk.nil) (by simp)
    have hc := C.ownerCycle_count
    omega
  have hB18 : C.ownerCycle.count≤18 := by omega
  have hlarge := C.ownerCycle_count_ge_fourteen
  obtain ⟨length,hpos,hdir⟩ := DiskCovering.N27.Lower.Residual.OwnerArcData.short_arc hB18 hlarge _ _ hab hspan
  have hl : length.val≤4 := by have := length.isLt;omega
  have hlt : length.val<C.ownerCycle.count := by omega
  have hp : length.val+1<(supporters C).card := by omega
  have no_between (a b : Fin (active C).card)
      (he : DiskCovering.N27.Lower.Residual.OwnerArcData.point (activeOrder C a) length.val=activeOrder C b)
      (hedge : VoronoiAdjacent C.centers
        (C.ownerCycle.owner (activeOrder C a)) (C.ownerCycle.owner (activeOrder C b))) :
      ∀ k : Fin (active C).card,¬cyclicBetween (activeOrder C a) (activeOrder C b) (activeOrder C k) := by
    intro k hk
    have hk' : cyclicBetween (activeOrder C a)
        (DiskCovering.N27.Lower.Residual.OwnerArcData.point (activeOrder C a) length.val) (activeOrder C k) := by rw [he];exact hk
    obtain ⟨q,hq0,hql,hq⟩ :=
      (DiskCovering.N27.Lower.Residual.OwnerArcData.between_iff hB18 hl hpos hlt (activeOrder C a) (activeOrder C k)).mp hk'
    obtain ⟨e,heowner⟩ := active_edge C k
    have hsite : site C (activeOrder C a) length.val=C.ownerCycle.owner (activeOrder C b) :=
      congrArg C.ownerCycle.owner he
    have chord : VoronoiAdjacent C.centers
        (site C (activeOrder C a) 0) (site C (activeOrder C a) length.val) := by
      rw [hsite]
      exact hedge
    apply arc_interior_inactive C ha hB18 (activeOrder C a) hl (by omega) hlt hq0 hql chord hp e
    exact heowner.trans (congrArg C.ownerCycle.owner hq).symm
  rcases hdir with he|he
  · exact Or.inl (next_of_no_between (activeOrder C) i j hij (no_between i j he hadj))
  · exact Or.inr (next_of_no_between (activeOrder C) j i hij.symm
      (no_between j i he (voronoiDualGraph_symmetric C.centers hadj)))

def outerWord (i : Fin (cycle C).length) : Fin (active C).card := activeIndex C ((cycle C).vertex i)

theorem outerWord_spec (i : Fin (cycle C).length) :
    C.ownerCycle.owner (activeOrder C (outerWord C i))=((cycle C).vertex i).val.val.1 :=
  activeIndex_site C _

theorem outerWord_surjective : Function.Surjective (outerWord C) := by
  intro j
  obtain ⟨e,he⟩ := active_edge C j
  obtain ⟨i,hi⟩ := (cycle C).vertex_surjective e
  refine ⟨i,?_⟩
  apply (activeOrder C).injective
  apply C.ownerCycle.owner_injective
  rw [outerWord_spec,hi,he]

theorem outer_steps (ha : C.outsideBlock.card=1)
    (hB : C.ownerCycle.count≤17) (hcount : 6≤(supporters C).card)
    (i : Fin (cycle C).length) :
    outerWord C i=outerWord C (finRotate (cycle C).length i) ∨
    outerWord C (finRotate (cycle C).length i)=finRotate (active C).card (outerWord C i) ∨
    outerWord C i=finRotate (active C).card (outerWord C (finRotate (cycle C).length i)) := by
  by_cases he : outerWord C i=outerWord C (finRotate (cycle C).length i)
  · exact Or.inl he
  · let K := cycle C
    let f := (cycleFace C i).val
    have hm := transition_incident C i
    have he₀ := (DiskCovering.N27.Lower.Residual.MixedIncidence.mem_incident C f (K.vertex i).val).mp hm.1
    have he₁ := (DiskCovering.N27.Lower.Residual.MixedIncidence.mem_incident C f (K.vertex (finRotate K.length i)).val).mp hm.2
    have hinj : Function.Injective (fun j : Fin (active C).card =>
        C.ownerCycle.owner (activeOrder C j)) := C.ownerCycle.owner_injective.comp (activeOrder C).injective
    have hadj : VoronoiAdjacent C.centers
        (C.ownerCycle.owner (activeOrder C (outerWord C i)))
        (C.ownerCycle.owner (activeOrder C (outerWord C (finRotate K.length i)))) := by
      apply C.face_adjacency f.val ?_ ?_ (hinj.ne he)
      · rw [outerWord_spec];exact he₀.1
      · rw [outerWord_spec];exact he₁.1
    rcases active_neighbors_of_adj C ha hB hcount _ _ hadj with h|h
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h.symm)

theorem outer_steps_unique (ha : C.outsideBlock.card=1)
    (hB : C.ownerCycle.count≤17) (hcount : 6≤(supporters C).card)
    (i j : Fin (cycle C).length)
    (hi : outerWord C i≠outerWord C (finRotate (cycle C).length i))
    (_hj : outerWord C j≠outerWord C (finRotate (cycle C).length j))
    (he : s(outerWord C i,outerWord C (finRotate (cycle C).length i))=
      s(outerWord C j,outerWord C (finRotate (cycle C).length j))) : i=j := by
  let K := cycle C
  let f := cycleFace C i
  let g := cycleFace C j
  let a := activeOrder C (outerWord C i)
  let b := activeOrder C (outerWord C (finRotate K.length i))
  have hmI := transition_incident C i
  have hmJ := transition_incident C j
  have hfa : C.ownerCycle.owner a∈f.val.val.val := by
    rw [outerWord_spec]
    exact ((DiskCovering.N27.Lower.Residual.MixedIncidence.mem_incident C f.val _).mp hmI.1).1
  have hfb : C.ownerCycle.owner b∈f.val.val.val := by
    rw [outerWord_spec]
    exact ((DiskCovering.N27.Lower.Residual.MixedIncidence.mem_incident C f.val _).mp hmI.2).1
  have hj₀ : C.ownerCycle.owner (activeOrder C (outerWord C j))∈g.val.val.val := by
    rw [outerWord_spec]
    exact ((DiskCovering.N27.Lower.Residual.MixedIncidence.mem_incident C g.val _).mp hmJ.1).1
  have hj₁ : C.ownerCycle.owner (activeOrder C (outerWord C (finRotate K.length j)))∈g.val.val.val := by
    rw [outerWord_spec]
    exact ((DiskCovering.N27.Lower.Residual.MixedIncidence.mem_incident C g.val _).mp hmJ.2).1
  have hga : C.ownerCycle.owner a∈g.val.val.val := by
    rcases Sym2.eq_iff.mp he with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
    · simpa only [a,h₀] using hj₀
    · simpa only [a,h₀] using hj₁
  have hgb : C.ownerCycle.owner b∈g.val.val.val := by
    rcases Sym2.eq_iff.mp he with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
    · simpa only [b,K,h₁] using hj₁
    · simpa only [b,K,h₁] using hj₀
  have hab : a≠b := (activeOrder C).injective.ne hi
  have hadj := C.face_adjacency f.val.val hfa hfb (C.ownerCycle.owner_injective.ne hab)
  have hspan : Classification.ShortPaths.cyclicSpan a b≤4 := by
    have hadj' : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.centers).Adj _ _ := hadj
    have h := C.owner_one_edge_span (SimpleGraph.Walk.cons hadj' SimpleGraph.Walk.nil) (by simp)
    have hc := C.ownerCycle_count
    omega
  exact cycleFace_injective C
    (mixed_owner_pair_unique C ha (by omega) hcount a b hab hspan f g hfa hfb hga hgb)

theorem outer_orientation (ha : C.outsideBlock.card=1)
    (hB : C.ownerCycle.count≤17) (hcount : 6≤(supporters C).card) :
    (∀ i,outerWord C i=outerWord C (finRotate (cycle C).length i) ∨
      outerWord C (finRotate (cycle C).length i)=finRotate (active C).card (outerWord C i)) ∨
    (∀ i,outerWord C i=outerWord C (finRotate (cycle C).length i) ∨
      outerWord C i=finRotate (active C).card (outerWord C (finRotate (cycle C).length i))) := by
  have hlarge : 3≤(active C).card := by have h := supporters_card_le_active C ha;omega
  exact cyclic_word_ring_orientation_surjective hlarge (outerWord C) (outerWord_surjective C)
    (outer_steps C ha hB hcount) (outer_steps_unique C ha hB hcount)


end
end DiskCovering.N27.Lower.Residual.AttachmentBoundary
