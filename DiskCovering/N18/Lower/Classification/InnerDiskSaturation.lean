module

public import DiskCovering.N18.Lower.Classification.InnerDiskConnected

@[expose] public section

/-!
The filled supported circle is the entire inner disk.

The extra-edge argument is carried out on the original actual edge type.
For an additional II edge, join its endpoints in the filled skeleton.  The
resulting closed II chain has an actual III-only filling.  Projection onto
the selected disk edges preserves every III face boundary, but would turn
this cycle into a chain with two odd endpoints.  This replaces the exterior
pocket argument and does not use a second planar complex.
-/

namespace DiskCovering.N18.Lower.Classification.ActualDisk

open scoped BigOperators Classical
open Geometry.UnitDiskVoronoi DiskCovering.N18.Lower.Classification.InnerDiskChains
noncomputable section

variable {R : ℝ} (P : StrictInput R)

def retainedEdge (coeff : Face P → ZMod 2) (e : Edge P) : Prop :=
  ∃ f, coeff f≠0 ∧ incident P f e.val

theorem III_vertex_inner (f : Face P) (hf : III P f) (v : Vertex P) (hv : v∈f.val) :
    v∈P.innerSites := by
  have hn : v∉P.diagram.toPreparedCover.boundaryOwners :=
    fun hb => Finset.disjoint_left.mp hf hv hb
  simp [DiskCovering.N18.Lower.Classification.StrictInput.innerSites,hn]

theorem retained_edge_inner (coeff : Face P → ZMod 2)
    (hIII : ∀ f, coeff f≠0 → III P f)
    (e : Edge P) (he : retainedEdge P coeff e) :
    ∀ v, v∈e.val → v∈P.innerSites := by
  obtain ⟨f,hf,hfe⟩ := he
  rw [← edge_endpoints P e] at hfe
  have hm := ((pair_incident_iff P f _ _).1 hfe).2
  intro v hv
  rw [← edge_endpoints P e] at hv
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact III_vertex_inner P f (hIII f hf) _ hm.1
  · exact III_vertex_inner P f (hIII f hf) _ hm.2

theorem selectedGraph_le_retainedEdgeGraph (coeff : Face P → ZMod 2) :
    selectedGraph P coeff ≤ edgeGraph (retainedEdge P coeff) (src P) (dst P) := by
  rintro u v ⟨hne,f,hf,hu,hv⟩
  have hadj : (graph P).Adj u v :=
    (triangle P f).adj_of_mem_vertices (graph P) (triangle_valid P f) hne
      (by simpa only [vertices_eq] using hu) (by simpa only [vertices_eq] using hv)
  let e : Edge P := ⟨s(u,v), by simpa only [SimpleGraph.mem_edgeSet] using hadj⟩
  have he : retainedEdge P coeff e :=
    ⟨f,hf,(pair_incident_iff P f u v).2 ⟨hne,hu,hv⟩⟩
  refine ⟨hne,e,he,?_⟩
  exact Sym2.eq_iff.mp (edge_endpoints P e)

/-- An unselected III face cannot use a selected edge.  An edge carrying
different filling coefficients is a boundary edge of the selected filling,
and its actual BII supporting face is the second actual incident face. -/
theorem outside_III_has_no_retained_edge (coeff : Face P → ZMod 2)
    (c : Edge P → ZMod 2) (hfill : (∑ f, coeff f • faceBoundary P f)=c)
    (hIII : ∀ f, coeff f≠0 → III P f)
    (hsupport : ∀ e, c e≠0 → ∃ g : Face P, incident P g e.val ∧ ¬III P g)
    (f : Face P) (hf : III P f) (hfzero : coeff f=0)
    (e : Edge P) (hfe : incident P f e.val) : ¬retainedEdge P coeff e := by
  rintro ⟨g,hg,hge⟩
  have hfg : f≠g := by intro h; subst g; exact hg hfzero
  have hpair := incidentFaces_eq_pair (incident P) hfg hfe hge
    (incident_card_le_two P e.val)
  have hraw : rawBoundary P coeff e.val=coeff g := by
    rw [rawBoundary,boundary_pair (incident P) coeff hfg hpair,hfzero,zero_add]
  have hchain : c e=coeff g := by
    have h := congrFun (rawBoundary_eq_lift P coeff c hfill) e.val
    simpa only [hraw,liftChain,dite_eq_left e.property] using h.symm
  have hc : c e≠0 := by rw [hchain]; exact hg
  obtain ⟨q,hqe,hqIII⟩ := hsupport e hc
  have hqmem : q∈incidentFaces (incident P) e.val := by
    simp [incidentFaces,hqe]
  rw [hpair] at hqmem
  rcases Finset.mem_insert.mp hqmem with hq | hq
  · subst q
    exact hqIII hf
  · have hqg : q=g := Finset.mem_singleton.mp hq
    subst q
    exact hqIII (hIII g hg)

theorem project_III_face (coeff : Face P → ZMod 2)
    (c : Edge P → ZMod 2) (hfill : (∑ f, coeff f • faceBoundary P f)=c)
    (hIII : ∀ f, coeff f≠0 → III P f)
    (hsupport : ∀ e, c e≠0 → ∃ g : Face P, incident P g e.val ∧ ¬III P g)
    (f : Face P) (hf : III P f) :
    project (retainedEdge P coeff) (faceBoundary P f)=faceBoundary P f ∨
      project (retainedEdge P coeff) (faceBoundary P f)=0 := by
  by_cases hselected : coeff f≠0
  · left
    apply project_eq_self
    intro e he
    have hn : ¬incident P f e.val := fun hfe => he ⟨f,hselected,hfe⟩
    simp [faceBoundary,hn]
  · right
    have hfzero : coeff f=0 := not_ne_iff.mp hselected
    funext e
    by_cases hfe : incident P f e.val
    · have he := outside_III_has_no_retained_edge P coeff c hfill hIII hsupport f hf hfzero e hfe
      simp [project,he]
    · simp [project,faceBoundary,hfe]

/-- Every actual II edge belongs to the selected filled disk once every
inner site is already joined in that disk. -/
theorem all_II_edges_retained (coeff : Face P → ZMod 2)
    (c : Edge P → ZMod 2) (hfill : (∑ f, coeff f • faceBoundary P f)=c)
    (hII : IsIIChain P c)
    (hsupport : ∀ e, c e≠0 → ∃ g : Face P, incident P g e.val ∧ ¬III P g)
    (hconnected : ∀ u∈P.innerSites, ∀ v∈P.innerSites,
      (selectedGraph P coeff).Reachable u v) :
    ∀ e : Edge P, (∀ v, v∈e.val → v∈P.innerSites) → retainedEdge P coeff e := by
  have hIII := ii_filling_only_III P coeff c hfill hII
  intro e heinner
  by_contra he
  have hes : src P e∈P.innerSites := by
    apply heinner
    rw [← edge_endpoints P e]
    simp
  have het : dst P e∈P.innerSites := by
    apply heinner
    rw [← edge_endpoints P e]
    simp
  obtain ⟨p⟩ := (hconnected _ hes _ het).mono (selectedGraph_le_retainedEdgeGraph P coeff)
  obtain ⟨q,hq,hqboundary⟩ := walk_chain (retainedEdge P coeff) (src P) (dst P)
    (fun a => (edge_adj P a).ne) p
  let cycle := edgeUnit e+q
  have hcycle : (Geometry.FiniteComplex.FiniteCycleFilling.incidence (src P) (dst P)).mulVecLin cycle=0 := by
    change (Geometry.FiniteComplex.FiniteCycleFilling.incidence (src P) (dst P)).mulVecLin (edgeUnit e+q)=0
    rw [LinearMap.map_add,incidence_edgeUnit (src P) (dst P)
      (fun a => (edge_adj P a).ne),hqboundary]
    funext v
    exact f2_add_self _
  have hcycleII : IsIIChain P cycle := by
    intro a ha
    obtain ⟨v,hvouter,hva⟩ := ha
    have hvaInner : v∉P.innerSites := by
      simp [DiskCovering.N18.Lower.Classification.StrictInput.innerSites,hvouter]
    have hane : a≠e := by
      intro hae
      subst a
      exact hvaInner (heinner v hva)
    have hnotretained : ¬retainedEdge P coeff a := by
      intro hpart
      exact hvaInner (retained_edge_inner P coeff hIII a hpart v hva)
    simp [cycle,edgeUnit,hane,hq a hnotretained]
  obtain ⟨fill,⟨hfillcycle,hfillIII⟩,_⟩ := existsUnique_III_filling P cycle hcycle hcycleII
  have hprojection_closed :
      (Geometry.FiniteComplex.FiniteCycleFilling.incidence (src P) (dst P)).mulVecLin
        (project (retainedEdge P coeff) cycle)=0 := by
    rw [← hfillcycle,map_sum,map_sum]
    apply Finset.sum_eq_zero
    intro f _
    by_cases hf : fill f=0
    · simp [hf]
    · rw [LinearMap.map_smul,LinearMap.map_smul]
      rcases project_III_face P coeff c hfill hIII hsupport f (hfillIII f hf) with hp | hp
      · rw [hp,faceBoundary_closed,smul_zero]
      · rw [hp,LinearMap.map_zero,smul_zero]
  have hproject : project (retainedEdge P coeff) cycle=q := by
    dsimp [cycle]
    rw [LinearMap.map_add,project_unit_eq_zero _ he,project_eq_self _ q hq,zero_add]
  rw [hproject,hqboundary] at hprojection_closed
  have hcontr := congrFun hprojection_closed (src P e)
  simp [vertexUnit, (edge_adj P e).ne] at hcontr

/-- Every actual III face is one of the selected filling faces. -/
theorem all_III_faces_selected (coeff : Face P → ZMod 2)
    (c : Edge P → ZMod 2) (hfill : (∑ f, coeff f • faceBoundary P f)=c)
    (hII : IsIIChain P c)
    (hsupport : ∀ e, c e≠0 → ∃ g : Face P, incident P g e.val ∧ ¬III P g)
    (hconnected : ∀ u∈P.innerSites, ∀ v∈P.innerSites,
      (selectedGraph P coeff).Reachable u v) :
    ∀ f : Face P, III P f → coeff f≠0 := by
  intro f hf hfzero
  let a := f.labels 0
  let b := f.labels 1
  have hab : a≠b := f.labels.injective.ne (by decide)
  have hfa : a∈f.val := f.labels_mem 0
  have hfb : b∈f.val := f.labels_mem 1
  have hincident : incident P f s(a,b) := (pair_incident_iff P f a b).2 ⟨hab,hfa,hfb⟩
  let e : Edge P := ⟨s(a,b),incident_edge P f _ hincident⟩
  have heinner : ∀ v, v∈e.val → v∈P.innerSites := by
    intro v hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact III_vertex_inner P f hf a hfa
    · exact III_vertex_inner P f hf b hfb
  have hretained := all_II_edges_retained P coeff c hfill hII hsupport hconnected e heinner
  exact outside_III_has_no_retained_edge P coeff c hfill
    (ii_filling_only_III P coeff c hfill hII) hsupport f hf hfzero e hincident hretained

end
end DiskCovering.N18.Lower.Classification.ActualDisk
