module

public import DiskCovering.N27.Lower.Residual.AttachmentBoundary
public import DiskCovering.N27.Lower.Residual.ActualFaceFilling

@[expose] public section

/-! When the unique outside label has a block neighbor, every original
mixed face lies in the main component.  A different component has empty
nonowner boundary; its face-membership indicator is therefore constant
around every nonowner's complete actual link.  A block face, or the
outside-to-block edge, contradicts that constancy. -/
namespace DiskCovering.N27.Residual.AttachmentBoundary

open Classification UnitDiskVoronoi ActualFaceGeometry FiniteLinkEuler
open VoronoiFaceOrientation FiniteBoundaryIntegral
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {R : ℝ} (C : ActualCompetitor R)

theorem component_face_has_owner (g : MixedIncidence.Face C) {f : C.Face}
    (hf : f∈MixedIncidence.componentFaces C g) : ∃ o∈f.val,o∈C.owners := by
  obtain ⟨F,hF,_⟩ := MixedIncidence.componentFace_mixed C g hf
  obtain ⟨o,ho⟩ := F.property.1
  exact ⟨o,hF ▸ (Finset.mem_inter.mp ho).1,(Finset.mem_inter.mp ho).2⟩

theorem blockFace_not_component (g : MixedIncidence.Face C) (f : C.Face)
    (hf : f∈C.blockFaces) : f∉MixedIncidence.componentFaces C g := by
  intro hg
  obtain ⟨o,ho,hoO⟩ := component_face_has_owner C g hg
  have hoB := (C.mem_blockFaces f).mp hf ho
  exact (TwoLayerBoundaryCount.mem_interiorSites.mp (C.block_subset_nonowners hoB)) hoO

theorem innerBoundary_empty_of_separate (ha : C.outsideBlock.card=1)
    (g : MixedIncidence.Face C)
    (hg : ¬(MixedIncidence.system C).graph.Reachable g (root C)) :
    MixedIncidence.innerBoundary C g=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨a,b⟩ he
  obtain ⟨j,rfl,rfl⟩ := innerBoundary_support C ha g he
  have hj := (MixedIncidence.innerBoundary_shell_edge_iff C g j).mp he
  exact hg (hj.trans (all_boundary_reachable C ha j).symm)

theorem component_pair_propagate (g : MixedIncidence.Face C)
    (hboundary : MixedIncidence.innerBoundary C g=∅)
    {v w : Fin C.siteCount} (hv : v∉C.owners) (hvw : v≠w)
    (f t : C.Face) (hf : f∈MixedIncidence.componentFaces C g)
    (hvf : v∈f.val) (hwf : w∈f.val) (hvt : v∈t.val) (hwt : w∈t.val) :
    t∈MixedIncidence.componentFaces C g := by
  by_cases hw : w∈C.owners
  · let F : MixedIncidence.Face C := ⟨f,⟨w,Finset.mem_inter.mpr ⟨hwf,hw⟩⟩,
        ⟨v,Finset.mem_sdiff.mpr ⟨hvf,hv⟩⟩⟩
    let T : MixedIncidence.Face C := ⟨t,⟨w,Finset.mem_inter.mpr ⟨hwt,hw⟩⟩,
        ⟨v,Finset.mem_sdiff.mpr ⟨hvt,hv⟩⟩⟩
    apply (MixedIncidence.mem_componentFaces C g T).mpr
    exact ((MixedIncidence.mem_componentFaces C g F).mp hf).trans
      (MixedIncidence.reachable_of_shared_pair C F T hw hv hwf hvf hwt hvt)
  · have reverse_present {a b : Fin C.siteCount}
        (ha : a∉C.owners) (hb : b∉C.owners)
        (hef : (a,b)∈directedEdges (positiveTriangle f)) :
        (b,a)∈allEdges (MixedIncidence.componentFaces C g)
          (fun q => directedEdges (positiveTriangle q)) := by
      by_contra hn
      have hm : (a,b)∈MixedIncidence.innerBoundary C g :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨f,hf,hef⟩,hn⟩,ha,hb⟩
      rw [hboundary] at hm
      exact Finset.notMem_empty _ hm
    have hfdir := (directed_or_swap_iff (VoronoiInteriorLink.siteGraph C.centers)
      (positiveTriangle f) (positiveTriangle_valid C.prepared.normalizedCover f) v w).mpr
      ⟨hvw,by simpa only [positiveTriangle_vertices] using hvf,
        by simpa only [positiveTriangle_vertices] using hwf⟩
    have htdir := (directed_or_swap_iff (VoronoiInteriorLink.siteGraph C.centers)
      (positiveTriangle t) (positiveTriangle_valid C.prepared.normalizedCover t) v w).mpr
      ⟨hvw,by simpa only [positiveTriangle_vertices] using hvt,
        by simpa only [positiveTriangle_vertices] using hwt⟩
    rcases hfdir with hfdir|hfdir
    · rcases htdir with htdir|htdir
      · have htf := directed_edge_unique C.prepared.normalizedCover t f _ htdir hfdir
        exact htf.symm ▸ hf
      · obtain ⟨q,hq,hqe⟩ := Finset.mem_biUnion.mp (reverse_present hv hw hfdir)
        have htq := directed_edge_unique C.prepared.normalizedCover t q _ htdir hqe
        exact htq.symm ▸ hq
    · rcases htdir with htdir|htdir
      · obtain ⟨q,hq,hqe⟩ := Finset.mem_biUnion.mp (reverse_present hw hv hfdir)
        have htq := directed_edge_unique C.prepared.normalizedCover t q _ htdir hqe
        exact htq.symm ▸ hq
      · have htf := directed_edge_unique C.prepared.normalizedCover t f _ htdir hfdir
        exact htf.symm ▸ hf

theorem component_all_faces_at_nonowner (g : MixedIncidence.Face C)
    (hboundary : MixedIncidence.innerBoundary C g=∅)
    {v : Fin C.siteCount} (hv : v∉C.owners)
    (f t : C.Face) (hf : f∈MixedIncidence.componentFaces C g)
    (hvf : v∈f.val) (hvt : v∈t.val) : t∈MixedIncidence.componentFaces C g := by
  let c : C.Face → ZMod 2 := fun q => if q∈MixedIncidence.componentFaces C g then 1 else 0
  let F : ActualFaceFilling C := {
    chain := ∑ q,c q • actualEdgeFaceBoundary q
    coeff := c
    filling := rfl }
  have he := F.coeff_constant_at_of_pair_rule v (by
    intro w hvw p q hvp hwp hvq hwq
    have hiff : p∈MixedIncidence.componentFaces C g ↔ q∈MixedIncidence.componentFaces C g := by
      constructor
      · intro hp
        exact component_pair_propagate C g hboundary hv hvw p q hp hvp hwp hvq hwq
      · intro hq
        exact component_pair_propagate C g hboundary hv hvw q p hq hvq hwq hvp hwp
    change (if p∈MixedIncidence.componentFaces C g then (1 : ZMod 2) else 0)=
      if q∈MixedIncidence.componentFaces C g then 1 else 0
    simp only [hiff]) f t hvf hvt
  by_contra ht
  change c f=c t at he
  simp only [c,ite_eq_left hf,ite_eq_right ht] at he
  exact one_ne_zero he

theorem separate_has_no_block_vertex (ha : C.outsideBlock.card=1)
    (g : MixedIncidence.Face C)
    (hg : ¬(MixedIncidence.system C).graph.Reachable g (root C))
    (f : C.Face) (hf : f∈MixedIncidence.componentFaces C g)
    {v : Fin C.siteCount} (hvf : v∈f.val) : v∉C.block := by
  intro hv
  obtain ⟨t,ht,hvt⟩ := C.block_vertex_has_face v hv
  have hvO := TwoLayerBoundaryCount.mem_interiorSites.mp (C.block_subset_nonowners hv)
  exact blockFace_not_component C g t ht
    (component_all_faces_at_nonowner C g (innerBoundary_empty_of_separate C ha g hg)
      hvO f t hf hvf hvt)

/-- One actual outside-to-block edge is enough to connect all original
mixed faces.  The B15 complete local star supplies this edge. -/
theorem system_connected_of_attachment_neighbor (ha : C.outsideBlock.card=1)
    (hattach : ∃ v∈C.block,VoronoiAdjacent C.centers (outside C ha) v) :
    (MixedIncidence.system C).graph.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨root C,?_⟩
  intro g
  by_contra hnot
  have hg : ¬(MixedIncidence.system C).graph.Reachable g (root C) := fun h => hnot h.symm
  have hgf : g.val∈MixedIncidence.componentFaces C g :=
    (MixedIncidence.mem_componentFaces C g g).mpr SimpleGraph.Reachable.rfl
  obtain ⟨v,hv⟩ := g.property.2
  have hvf := (Finset.mem_sdiff.mp hv).1
  have hvI := (Finset.mem_sdiff.mp hv).2
  rcases nonowner_cases C ha hvI with hvB|hvX
  · exact separate_has_no_block_vertex C ha g hg g.val hgf hvf hvB
  · obtain ⟨s,hs,hXs⟩ := hattach
    obtain ⟨t,hXt,hst⟩ := C.actualLink_edge_has_face _ _ hXs
    simp only [Classification.ActualFaceGeometry.Face.linkTriangle_vertices] at hXt hst
    have ht := component_all_faces_at_nonowner C g (innerBoundary_empty_of_separate C ha g hg)
      (outside_nonowner C ha) g.val t hgf (hvX ▸ hvf) hXt
    exact separate_has_no_block_vertex C ha g hg t ht hst hs

end
end DiskCovering.N27.Residual.AttachmentBoundary
