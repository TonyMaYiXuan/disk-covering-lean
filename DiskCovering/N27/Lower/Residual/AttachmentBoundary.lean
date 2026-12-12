module

public import DiskCovering.N27.Lower.Residual.MixedCycle
public import DiskCovering.N27.Lower.Geometry.Bundle00

@[expose] public section

/-! The complete mixed component surrounding the autonomous block with
one outside nonowner.  Its computed nonowner boundary is the original
shell cycle.  A possible attachment edge cannot survive in that boundary:
the outside label has at most one block neighbor, while the boundary is
balanced and contains no opposite pair.  No connectedness of the whole
nonowner graph, or of all mixed faces, is assumed. -/
namespace DiskCovering.N27.Lower.Residual.AttachmentBoundary
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi Classification.ActualFaceGeometry DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralPatchIncidence
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.N27.Lower.Geometry.FiniteDirectedCycles DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open DiskCovering.N27.Lower.Residual.MixedIncidence
open scoped Classical
noncomputable section
set_option maxHeartbeats 0
variable {R : ℝ} (C : ActualCompetitor R)

def outside (ha : C.outsideBlock.card=1) : Fin C.siteCount :=
  (Finset.card_eq_one.mp ha).choose

theorem outside_set (ha : C.outsideBlock.card=1) :
    C.outsideBlock={outside C ha} := (Finset.card_eq_one.mp ha).choose_spec

theorem outside_mem (ha : C.outsideBlock.card=1) : outside C ha∈C.outsideBlock := by
  rw [outside_set C ha]
  exact Finset.mem_singleton_self _

theorem outside_nonowner (ha : C.outsideBlock.card=1) : outside C ha∉C.owners :=
  mem_interiorSites.mp (Finset.mem_sdiff.mp (outside_mem C ha)).1

theorem outside_not_block (ha : C.outsideBlock.card=1) : outside C ha∉C.block :=
  (Finset.mem_sdiff.mp (outside_mem C ha)).2

theorem nonowner_cases (ha : C.outsideBlock.card=1)
    {v : Fin C.siteCount} (hv : v∉C.owners) : v∈C.block ∨ v=outside C ha := by
  by_cases hB : v∈C.block
  · exact Or.inl hB
  · right
    have hm : v∈C.outsideBlock := Finset.mem_sdiff.mpr ⟨mem_interiorSites.mpr hv,hB⟩
    rw [outside_set C ha,Finset.mem_singleton] at hm
    exact hm

/-- This local OII identity only needs its two actual block endpoints;
outside vertices elsewhere in the cover are irrelevant. -/
theorem mixed_pair_is_rim_of_block (f : C.Face) {a b o : Fin C.siteCount}
    (hab : a≠b) (haf : a∈f.val) (hbf : b∈f.val) (hof : o∈f.val)
    (haB : a∈C.block) (hbB : b∈C.block) (ho : o∈C.owners) :
    (a,b)∈DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim C.centers C.block ∨
      (b,a)∈DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim C.centers C.block := by
  have hadj := C.face_adjacency f haf hbf hab
  obtain ⟨g,hgB,hag,hbg⟩ := C.blockEdge_has_blockFace haB hbB hadj
  let S := pairFaces C.centers C.block a b
  let T := pairFaces C.centers Finset.univ a b
  have hgS : g∈S := mem_pairFaces.mpr ⟨(C.mem_blockFaces g).mp hgB,hag,hbg⟩
  have hfnot : f∉S := by
    intro hf
    exact C.owner_face_not_blockFaces f ho hof
      ((C.mem_blockFaces f).mpr (mem_pairFaces.mp hf).1)
  have hsub : insert f S⊆T := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|hq
    · exact mem_pairFaces.mpr ⟨Finset.subset_univ _,haf,hbf⟩
    · have h := mem_pairFaces.mp hq
      exact mem_pairFaces.mpr ⟨Finset.subset_univ _,h.2⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hfnot] at hcard
  have hle : T.card≤2 := pair_card_le_two C.prepared.normalizedCover Finset.univ hab
  have hpos : 0<S.card := Finset.card_pos.mpr ⟨g,hgS⟩
  have hc : S.card=1 := by omega
  exact rim_of_pair_card_one C.prepared.normalizedCover hab hc

theorem two_block_are_boundary (f : C.Face) {a b o : Fin C.siteCount}
    (hab : a≠b) (haf : a∈f.val) (hbf : b∈f.val) (hof : o∈f.val)
    (haB : a∈C.block) (hbB : b∈C.block) (ho : o∈C.owners) :
    ∃ i : Fin C.actualBoundary.size, f=C.actualBoundary.outsideFace i ∧
      ((a=C.actualBoundary.vertex i ∧
        b=C.actualBoundary.vertex (finRotate C.actualBoundary.size i)) ∨
       (b=C.actualBoundary.vertex i ∧
        a=C.actualBoundary.vertex (finRotate C.actualBoundary.size i))) := by
  obtain ⟨i,h⟩ := (C.actualBoundary.rim_pair_iff_cycle a b).mp
    (mixed_pair_is_rim_of_block C f hab haf hbf hof haB hbB ho)
  refine ⟨i,?_,h⟩
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact face_eq_outside C i f ho hof haf hbf
  · exact face_eq_outside C i f ho hof hbf haf

theorem componentBoundary_no_reverse (root : DiskCovering.N27.Lower.Residual.MixedIncidence.Face C)
    {a b : Fin C.siteCount} (he : (a,b)∈componentBoundary C root) :
    (b,a)∉componentBoundary C root := by
  intro hr
  exact (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hr).1

theorem innerBoundary_adjacent (root : DiskCovering.N27.Lower.Residual.MixedIncidence.Face C)
    {a b : Fin C.siteCount} (he : (a,b)∈innerBoundary C root) :
    VoronoiAdjacent C.centers a b := by
  have hb := (Finset.mem_filter.mp he).1
  obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hb).1
  obtain ⟨_,_,haf,hbf,hab,_⟩ := directed_edge_owners C.prepared.normalizedCover f hef
  exact C.face_adjacency f haf hbf hab

theorem outside_boundary_no_outgoing (ha : C.outsideBlock.card=1)
    (root : DiskCovering.N27.Lower.Residual.MixedIncidence.Face C) (b : Fin C.siteCount) :
    (outside C ha,b)∉innerBoundary C root := by
  intro he
  have hbI := (Finset.mem_filter.mp he).2.2
  have hab := innerBoundary_adjacent C root he
  have hbB : b∈C.block := by
    rcases nonowner_cases C ha hbI with h|h
    · exact h
    · exact False.elim (hab.1 h.symm)
  have ho : (outgoing (innerBoundary C root) (outside C ha)).Nonempty :=
    ⟨_,Finset.mem_filter.mpr ⟨he,rfl⟩⟩
  have hi : (incoming (innerBoundary C root) (outside C ha)).Nonempty := by
    apply Finset.card_pos.mp
    rw [← innerBoundary_balanced C root (outside C ha)]
    exact Finset.card_pos.mpr ho
  obtain ⟨⟨v,w⟩,hvw⟩ := hi
  have hw : w=outside C ha := (Finset.mem_filter.mp hvw).2
  have hve : (v,outside C ha)∈innerBoundary C root := by
    simpa only [hw] using (Finset.mem_filter.mp hvw).1
  have hvI := (Finset.mem_filter.mp hve).2.1
  have hva := innerBoundary_adjacent C root hve
  have hvB : v∈C.block := by
    rcases nonowner_cases C ha hvI with h|h
    · exact h
    · exact False.elim (hva.1 h)
  have hvb : v=b := C.outside_neighbor_unique hvB hbB
    (mem_interiorSites.mpr (outside_nonowner C ha)) (outside_not_block C ha)
    (voronoiDualGraph_symmetric C.centers hva) hab
  have hreverse : (b,outside C ha)∈componentBoundary C root := by
    simpa only [hvb] using (Finset.mem_filter.mp hve).1
  exact componentBoundary_no_reverse C root (Finset.mem_filter.mp he).1 hreverse

theorem outside_boundary_no_incoming (ha : C.outsideBlock.card=1)
    (root : DiskCovering.N27.Lower.Residual.MixedIncidence.Face C) (a : Fin C.siteCount) :
    (a,outside C ha)∉innerBoundary C root := by
  intro he
  have hi : (incoming (innerBoundary C root) (outside C ha)).Nonempty :=
    ⟨_,Finset.mem_filter.mpr ⟨he,rfl⟩⟩
  have ho : (outgoing (innerBoundary C root) (outside C ha)).Nonempty := by
    apply Finset.card_pos.mp
    rw [innerBoundary_balanced C root (outside C ha)]
    exact Finset.card_pos.mpr hi
  obtain ⟨⟨v,w⟩,hvw⟩ := ho
  have hv : v=outside C ha := (Finset.mem_filter.mp hvw).2
  exact outside_boundary_no_outgoing C ha root w
    (by simpa only [hv] using (Finset.mem_filter.mp hvw).1)

theorem innerBoundary_block (ha : C.outsideBlock.card=1)
    (root : DiskCovering.N27.Lower.Residual.MixedIncidence.Face C) {a b : Fin C.siteCount}
    (he : (a,b)∈innerBoundary C root) : a∈C.block ∧ b∈C.block := by
  have hI := (Finset.mem_filter.mp he).2
  constructor
  · rcases nonowner_cases C ha hI.1 with h|h
    · exact h
    · exact False.elim (outside_boundary_no_outgoing C ha root b (h ▸ he))
  · rcases nonowner_cases C ha hI.2 with h|h
    · exact h
    · exact False.elim (outside_boundary_no_incoming C ha root a (h ▸ he))

theorem innerBoundary_support (ha : C.outsideBlock.card=1)
    (root : DiskCovering.N27.Lower.Residual.MixedIncidence.Face C) {a b : Fin C.siteCount}
    (he : (a,b)∈innerBoundary C root) :
    ∃ i : Fin C.actualBoundary.size,
      a=C.actualBoundary.vertex (finRotate C.actualBoundary.size i) ∧
      b=C.actualBoundary.vertex i := by
  have hh := Finset.mem_filter.mp he
  obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hh.1).1
  obtain ⟨F,hF,_⟩ := componentFace_mixed C root hf
  obtain ⟨o,ho⟩ := F.property.1
  have hof : o∈f.val := hF ▸ (Finset.mem_inter.mp ho).1
  obtain ⟨_,_,haf,hbf,hab,_⟩ := directed_edge_owners C.prepared.normalizedCover f hef
  have hblock := innerBoundary_block C ha root he
  obtain ⟨i,hfi,hi⟩ := two_block_are_boundary C f hab haf hbf hof
    hblock.1 hblock.2 (Finset.mem_inter.mp ho).2
  rcases hi with ⟨ha,hb⟩|⟨hb,ha⟩
  · have hreverse := C.actualBoundary.outside_edge i
    rw [hfi,ha,hb] at hef
    exact False.elim (positive_no_reverse C.prepared.normalizedCover _ hreverse hef)
  · exact ⟨i,ha,hb⟩

def base : Fin C.actualBoundary.size := ⟨0,by have := C.actualBoundary.size_ge_three;omega⟩
def root : DiskCovering.N27.Lower.Residual.MixedIncidence.Face C := boundaryFace C (base C)

/-- Every actual OII shell face lies in the one selected original mixed
component.  Other components, if present, remain separate objects. -/
theorem all_boundary_reachable (ha : C.outsideBlock.card=1)
    (i : Fin C.actualBoundary.size) :
    (system C).graph.Reachable (root C) (boundaryFace C i) := by
  have hne : (innerBoundary C (root C)).Nonempty :=
    ⟨_,(innerBoundary_shell_edge_iff C (root C) (base C)).mpr SimpleGraph.Reachable.rfl⟩
  have hfull := backward_subcycle_complete
    (by have := C.actualBoundary.size_ge_three;omega)
    C.actualBoundary.vertex C.actualBoundary.vertex.injective (innerBoundary C (root C))
    (innerBoundary_balanced C (root C))
    (fun a b he => innerBoundary_support C ha (root C) he) hne
  exact (innerBoundary_shell_edge_iff C (root C) i).mp (hfull i)

abbrev Face := (DiskCovering.N27.Lower.Geometry.FiniteTwoIncidence.System.ComponentFace (system C)) (root C)
abbrev Edge := (DiskCovering.N27.Lower.Geometry.FiniteTwoIncidence.System.ComponentEdge (system C)) (root C)
def system := (DiskCovering.N27.Lower.Geometry.FiniteTwoIncidence.System.componentSystem (DiskCovering.N27.Lower.Residual.MixedIncidence.system C)) (root C)
def cycle := (DiskCovering.N27.Lower.Geometry.FiniteTwoIncidence.System.componentCycle (DiskCovering.N27.Lower.Residual.MixedIncidence.system C)) (root C)
def cycleFace := (DiskCovering.N27.Lower.Geometry.FiniteTwoIncidence.System.componentFaceEquiv (DiskCovering.N27.Lower.Residual.MixedIncidence.system C)) (root C)

theorem cycleFace_injective : Function.Injective (cycleFace C) := (cycleFace C).injective
theorem cycleFace_surjective : Function.Surjective (cycleFace C) := (cycleFace C).surjective

def boundaryFace (ha : C.outsideBlock.card=1) (i : Fin C.actualBoundary.size) : Face C :=
  ⟨DiskCovering.N27.Lower.Residual.MixedIncidence.boundaryFace C i,all_boundary_reachable C ha i⟩

theorem boundaryFace_injective (ha : C.outsideBlock.card=1) :
    Function.Injective (boundaryFace C ha) := by
  intro i j h
  exact DiskCovering.N27.Lower.Residual.MixedIncidence.boundaryFace_injective C (congrArg Subtype.val h)

theorem transition_incident (i : Fin (cycle C).length) :
    ((cycle C).vertex i).val∈DiskCovering.N27.Lower.Residual.MixedIncidence.incident C (cycleFace C i).val ∧
      ((cycle C).vertex (finRotate (cycle C).length i)).val∈
        DiskCovering.N27.Lower.Residual.MixedIncidence.incident C (cycleFace C i).val := by
  have h := (system C).transitionFace_incident (cycle C) i
  exact ⟨((DiskCovering.N27.Lower.Geometry.FiniteTwoIncidence.System.mem_componentIncident (DiskCovering.N27.Lower.Residual.MixedIncidence.system C)) (root C) _ _).mp h.1,
    ((DiskCovering.N27.Lower.Geometry.FiniteTwoIncidence.System.mem_componentIncident (DiskCovering.N27.Lower.Residual.MixedIncidence.system C)) (root C) _ _).mp h.2⟩

end
end DiskCovering.N27.Lower.Residual.AttachmentBoundary
