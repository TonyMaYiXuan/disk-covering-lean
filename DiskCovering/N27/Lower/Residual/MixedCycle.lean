module

public import DiskCovering.N27.Lower.Residual.MixedComponents
public import DiskCovering.Geometry.FiniteComplex.FiniteBoundaryBalanced
public import DiskCovering.Geometry.FiniteComplex.FiniteCycleOrientation

@[expose] public section

/-!
# One complete actual mixed collar when there are no attachments

The original mixed-face components are not identified by a drawing. For
one component, every owner/nonowner edge is paired inside that component,
so its computed directed boundary has no mixed edge. Its nonowner part is
balanced and is a subset of the reversed actual shell cycle. A nonempty
balanced subset of this directed simple cycle is the entire cycle. Every
mixed component meets the shell, hence all mixed faces lie in one component.
All faces, physical edges and the final closing transition are retained.
-/
namespace DiskCovering.N27.Lower.Residual.MixedIncidence
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi Classification.ActualFaceGeometry DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralPatchIncidence
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.N27.Lower.Geometry.FiniteDirectedCycles DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open scoped Classical BigOperators
noncomputable section

/-- A nonempty balanced subset of one directed ring contains every edge.
The statement is written with reversed arrows to match an outside collar. -/
theorem backward_subcycle_complete {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} (_hn : 0<n) (vertex : Fin n → V) (hinj : Function.Injective vertex)
    (E : Finset (V×V)) (hbal : Balanced E)
    (hsupport : ∀ a b,(a,b)∈E → ∃ i,
      a=vertex (finRotate n i) ∧ b=vertex i)
    (hne : E.Nonempty) : ∀ i,(vertex (finRotate n i),vertex i)∈E := by
  have step (i : Fin n) (hi : (vertex (finRotate n i),vertex i)∈E) :
      (vertex (finRotate n (finRotate n i)),
        vertex (finRotate n i))∈E := by
    have ho : (outgoing E (vertex (finRotate n i))).Nonempty :=
      ⟨_,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
    have hi' : (incoming E (vertex (finRotate n i))).Nonempty := by
      apply Finset.card_pos.mp
      rw [← hbal]
      exact Finset.card_pos.mpr ho
    obtain ⟨⟨a,b⟩,hab⟩ := hi'
    have hb : b=vertex (finRotate n i) := (Finset.mem_filter.mp hab).2
    obtain ⟨j,haj,hbj⟩ := hsupport a b (Finset.mem_filter.mp hab).1
    have hj : j=finRotate n i := hinj (hbj.symm.trans hb)
    simpa only [hj,haj,hb] using (Finset.mem_filter.mp hab).1
  obtain ⟨⟨a,b⟩,hab⟩ := hne
  obtain ⟨j,rfl,rfl⟩ := hsupport a b hab
  have iterate (k : ℕ) :
      (vertex (finRotate n ((finRotate n)^[k] j)),
        vertex ((finRotate n)^[k] j))∈E := by
    induction k with
    | zero => exact hab
    | succ k ih => simpa only [Function.iterate_succ_apply'] using step _ ih
  intro i
  let k := n-j.val+i.val
  have he : (finRotate n)^[k] j=i := by
    apply Fin.ext
    rw [finRotate_iterate_val]
    have hsum : j.val+k=n+i.val := by dsimp [k]; omega
    rw [hsum,Nat.add_mod]
    simp [Nat.mod_eq_of_lt i.isLt]
  simpa only [he] using iterate k

variable {R : ℝ} (C : ActualCompetitor R)

def componentFaces (root : Face C) : Finset C.Face :=
  (Finset.univ.filter fun f : Face C => (system C).graph.Reachable root f).image Subtype.val

@[simp] theorem mem_componentFaces (root f : Face C) :
    f.val∈componentFaces C root ↔ (system C).graph.Reachable root f := by
  constructor
  · intro hf
    obtain ⟨g,hg,hgf⟩ := Finset.mem_image.mp hf
    have he : g=f := Subtype.ext hgf
    simpa only [he] using (Finset.mem_filter.mp hg).2
  · intro hf
    exact Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩,rfl⟩

theorem componentFace_mixed (root : Face C) {f : C.Face}
    (hf : f∈componentFaces C root) :
    ∃ g : Face C,g.val=f ∧ (system C).graph.Reachable root g := by
  obtain ⟨g,hg,hgf⟩ := Finset.mem_image.mp hf
  exact ⟨g,hgf,(Finset.mem_filter.mp hg).2⟩

def componentBoundary (root : Face C) : Finset (Fin C.siteCount×Fin C.siteCount) :=
  boundaryEdges (componentFaces C root) (fun f => directedEdges (positiveTriangle f))

theorem componentBoundary_balanced (root : Face C) : Balanced (componentBoundary C root) :=
  boundaryEdges_balanced (componentFaces C root) (fun f => directedEdges (positiveTriangle f))
    (fun f _ => DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.positive_edges_balanced C.prepared.normalizedCover f)
    (fun f _ g _ e hf hg => directed_edge_unique C.prepared.normalizedCover f g e hf hg)

/-- Every genuine mixed edge cancels inside its own mixed component. -/
theorem componentBoundary_same_side (root : Face C) {a b : Fin C.siteCount}
    (he : (a,b)∈componentBoundary C root) : (a∈C.owners ↔ b∈C.owners) := by
  have hb := Finset.mem_filter.mp he
  obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp hb.1
  obtain ⟨_,_,haf,hbf,hab,_⟩ := directed_edge_owners C.prepared.normalizedCover f hef
  have cancel (o v : Fin C.siteCount) (ho : o∈C.owners) (hv : v∉C.owners)
      (hof : o∈f.val) (hvf : v∈f.val)
      (order : (a=o ∧ b=v) ∨ (a=v ∧ b=o)) : False := by
    let F : Face C := ⟨f,⟨o,Finset.mem_inter.mpr ⟨hof,ho⟩⟩,
      ⟨v,Finset.mem_sdiff.mpr ⟨hvf,hv⟩⟩⟩
    have hF : (system C).graph.Reachable root F := (mem_componentFaces C root F).mp hf
    have hov : o≠v := fun he => hv (he ▸ ho)
    let e : Edge C := ⟨(o,v),ho,hv,C.face_adjacency f hof hvf hov⟩
    let ei : {e : Edge C // e∈(system C).incident F} :=
      ⟨e,(mem_incident C F e).mpr ⟨hof,hvf⟩⟩
    let G := (system C).other F ei
    have hG := (system C).other_spec F ei
    have hm := (mem_incident C G e).mp hG.2
    have hg : G.val∈componentFaces C root := (mem_componentFaces C root G).mpr
      (hF.trans (reachable_of_shared_pair C F G ho hv hof hvf hm.1 hm.2))
    have hgaf : a∈G.val.val ∧ b∈G.val.val := by
      rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hm
      · exact hm.symm
    have hor := (directed_or_swap_iff (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.centers)
      (positiveTriangle G.val) (positiveTriangle_valid C.prepared.normalizedCover G.val) a b).mpr
      ⟨hab,by simpa only [positiveTriangle_vertices] using hgaf.1,
        by simpa only [positiveTriangle_vertices] using hgaf.2⟩
    rcases hor with hor|hor
    · have hgf : G.val=f := directed_edge_unique C.prepared.normalizedCover G.val f (a,b) hor hef
      exact hG.1 (Subtype.ext hgf)
    · exact hb.2 (Finset.mem_biUnion.mpr ⟨G.val,hg,hor⟩)
  constructor
  · intro ha
    by_contra hb'
    exact cancel a b ha hb' haf hbf (Or.inl ⟨rfl,rfl⟩)
  · intro hb'
    by_contra ha
    exact cancel b a hb' ha hbf haf (Or.inr ⟨rfl,rfl⟩)

def innerBoundary (root : Face C) : Finset (Fin C.siteCount×Fin C.siteCount) :=
  (componentBoundary C root).filter fun e => e.1∉C.owners ∧ e.2∉C.owners

theorem innerBoundary_balanced (root : Face C) : Balanced (innerBoundary C root) := by
  intro v
  by_cases hv : v∈C.owners
  · have ho : outgoing (innerBoundary C root) v=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      have h := Finset.mem_filter.mp he
      have hi := (Finset.mem_filter.mp h.1).2
      exact hi.1 (h.2.symm ▸ hv)
    have hi : incoming (innerBoundary C root) v=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      have h := Finset.mem_filter.mp he
      have hi := (Finset.mem_filter.mp h.1).2
      exact hi.2 (h.2.symm ▸ hv)
    rw [ho,hi]
  · have ho : outgoing (innerBoundary C root) v=outgoing (componentBoundary C root) v := by
      ext e
      constructor
      · intro he
        have h := Finset.mem_filter.mp he
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h.1).1,h.2⟩
      · intro he
        have h := Finset.mem_filter.mp he
        have hn₁ : e.1∉C.owners := fun hh => hv (h.2 ▸ hh)
        have hn₂ : e.2∉C.owners := fun hh => hn₁ ((componentBoundary_same_side C root h.1).mpr hh)
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h.1,hn₁,hn₂⟩,h.2⟩
    have hi : incoming (innerBoundary C root) v=incoming (componentBoundary C root) v := by
      ext e
      constructor
      · intro he
        have h := Finset.mem_filter.mp he
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h.1).1,h.2⟩
      · intro he
        have h := Finset.mem_filter.mp he
        have hn₂ : e.2∉C.owners := fun hh => hv (h.2 ▸ hh)
        have hn₁ : e.1∉C.owners := fun hh => hn₂ ((componentBoundary_same_side C root h.1).mp hh)
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h.1,hn₁,hn₂⟩,h.2⟩
    rw [ho,hi]
    exact componentBoundary_balanced C root v

theorem innerBoundary_shell_edge_iff (root : Face C) (i : Fin C.actualBoundary.size) :
    (C.actualBoundary.vertex (finRotate C.actualBoundary.size i),
      C.actualBoundary.vertex i)∈innerBoundary C root ↔
      (system C).graph.Reachable root (boundaryFace C i) := by
  let D := C.actualBoundary
  have hn (j : Fin D.size) : D.vertex j∉C.owners := mem_interiorSites.mp
    (C.block_subset_nonowners (Finset.mem_inter.mp (D.vertex_mem j)).1)
  constructor
  · intro he
    have hb := (Finset.mem_filter.mp he).1
    obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hb).1
    have hfi : f=D.outsideFace i := directed_edge_unique C.prepared.normalizedCover f
      (D.outsideFace i) _ hef (D.outside_edge i)
    exact (mem_componentFaces C root (boundaryFace C i)).mp (by
      change C.actualBoundary.outsideFace i ∈ componentFaces C root
      rw [← hfi]
      exact hf)
  · intro hi
    have hf : D.outsideFace i∈componentFaces C root :=
      (mem_componentFaces C root (boundaryFace C i)).mpr hi
    refine Finset.mem_filter.mpr ⟨?_,hn _,hn _⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_biUnion.mpr ⟨D.outsideFace i,hf,D.outside_edge i⟩,?_⟩
    intro hrev
    obtain ⟨g,hg,hge⟩ := Finset.mem_biUnion.mp hrev
    have he : g=D.insideFace i := directed_edge_unique C.prepared.normalizedCover g
      (D.insideFace i) _ hge (D.inside_edge i)
    obtain ⟨G,hG,_⟩ := componentFace_mixed C root hg
    obtain ⟨o,ho⟩ := G.property.1
    have hof : o∈g.val := hG ▸ (Finset.mem_inter.mp ho).1
    have hoB : o∈C.block := by rw [he] at hof; exact D.inside_subset i hof
    exact (mem_interiorSites.mp (C.block_subset_nonowners hoB)) (Finset.mem_inter.mp ho).2

theorem innerBoundary_support (ha : C.outsideBlock.card=0) (root : Face C)
    {a b : Fin C.siteCount} (he : (a,b)∈innerBoundary C root) :
    ∃ i : Fin C.actualBoundary.size,
      a=C.actualBoundary.vertex (finRotate C.actualBoundary.size i) ∧
      b=C.actualBoundary.vertex i := by
  have hh := Finset.mem_filter.mp he
  obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hh.1).1
  obtain ⟨F,hF,_⟩ := componentFace_mixed C root hf
  obtain ⟨o,ho⟩ := F.property.1
  have hof : o∈f.val := hF ▸ (Finset.mem_inter.mp ho).1
  have howner : o∈C.owners := (Finset.mem_inter.mp ho).2
  obtain ⟨_,_,haf,hbf,hab,_⟩ := directed_edge_owners C.prepared.normalizedCover f hef
  obtain ⟨i,hfi,hi⟩ := two_nonowners_are_boundary C ha f hab haf hbf hof hh.2.1 hh.2.2 howner
  rcases hi with ⟨ha,hb⟩|⟨hb,ha⟩
  · have hreverse := C.actualBoundary.outside_edge i
    rw [hfi,ha,hb] at hef
    exact False.elim (positive_no_reverse C.prepared.normalizedCover _ hreverse hef)
  · exact ⟨i,ha,hb⟩

/-- The physical shell cycle belongs to every mixed component. -/
theorem all_boundary_reachable (ha : C.outsideBlock.card=0) (root : Face C)
    (i : Fin C.actualBoundary.size) :
    (system C).graph.Reachable root (boundaryFace C i) := by
  have hne : (innerBoundary C root).Nonempty := by
    obtain ⟨j,hj⟩ := every_component_meets_boundary C ha root
    exact ⟨_,(innerBoundary_shell_edge_iff C root j).mpr hj⟩
  have hfull := backward_subcycle_complete
    (by have := C.actualBoundary.size_ge_three; omega)
    C.actualBoundary.vertex C.actualBoundary.vertex.injective (innerBoundary C root)
    (innerBoundary_balanced C root) (fun a b he => innerBoundary_support C ha root he) hne
  exact (innerBoundary_shell_edge_iff C root i).mp (hfull i)

/-- Full actual connectivity, proved from the original faces and complete
shell, with no supplied annulus or source-hit hypothesis. -/
theorem system_connected (ha : C.outsideBlock.card=0) : (system C).graph.Connected := by
  let i : Fin C.actualBoundary.size := ⟨0,by have := C.actualBoundary.size_ge_three; omega⟩
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨boundaryFace C i,?_⟩
  intro g
  exact (all_boundary_reachable C ha g i).symm

def actualMixedCycle (ha : C.outsideBlock.card=0) :
    DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.Enumeration (system C).transpose.graph :=
  Classical.choice (complete_cycle C (system_connected C ha))

/-- Every original mixed face is exactly one transition, including the
closing transition of the complete mixed edge cycle. -/
def actualMixedFaceEquiv (ha : C.outsideBlock.card=0) :
    Fin (actualMixedCycle C ha).length ≃ Face C :=
  (system C).transitionEquiv (actualMixedCycle C ha)


end
end DiskCovering.N27.Lower.Residual.MixedIncidence
