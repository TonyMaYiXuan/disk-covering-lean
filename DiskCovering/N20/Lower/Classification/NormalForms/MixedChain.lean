module

public import DiskCovering.N20.Lower.Classification.NormalForms.MixedFaces
public import DiskCovering.N20.Lower.Classification.NormalForms.InnerEdgeClosure
public import DiskCovering.N20.Lower.Classification.SupportedCycle.ActualCoreState

@[expose] public section

/-! F₂ coefficients on all actual mixed faces.  Equality along BI adjacency
is converted to vanishing BI boundary.  The only possible nonzero boundary
at an inner label is then the actual supported core ring. -/

namespace DiskCovering.N20.Lower.Classification.NormalForms.MixedFaces
open Geometry.Basic (PreparedCover)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N20.Lower.Classification.SupportedCycle Geometry.FiniteComplex.FiniteLinkEuler Geometry.FiniteComplex.FiniteCycleFilling
open scoped BigOperators Classical
noncomputable section

def coefficient {m : ℕ} {centers : Fin m → Point} (label : Face centers → ZMod 2)
    (f : ActualFace centers) : ZMod 2 :=
  if h : Mixed f then label ⟨f,h⟩ else 0

def boundary {m : ℕ} {centers : Fin m → Point} (coeff : ActualFace centers → ZMod 2) :
    ActualEdge centers → ZMod 2 := ∑ f,coeff f • actualEdgeFaceBoundary f

theorem boundary_closed {N : ℕ} {r : ℝ} (C : PreparedCover N r)
    (coeff : ActualFace C.center → ZMod 2) :
    (incidence (@actualEdgeSrc C.m C.center) (@actualEdgeDst C.m C.center)).mulVecLin
      (boundary coeff)=0 := by
  unfold boundary
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro f _
  rw [map_smul,actualFaceBoundary_closed C.general_position.no_three,smul_zero]

theorem coefficient_inner_zero {m : ℕ} {centers : Fin m → Point}
    (label : Face centers → ZMod 2) (f : ActualFace centers)
    (hf : ∀ v ∈ f.val,v ∉ unitBoundaryCells centers) : coefficient label f=0 := by
  have hn : ¬ Mixed f := by
    rintro ⟨⟨v,hv,houter⟩,_⟩
    exact hf v hv houter
  simp [coefficient,hn]

theorem pair_boundary {N : ℕ} {r : ℝ} (C : PreparedCover N r)
    (coeff : ActualFace C.center → ZMod 2) (edge : ActualEdge C.center)
    (f g : ActualFace C.center) (hfg : f ≠ g)
    (hf : edge.val ∈ f.linkTriangle.edges) (hg : edge.val ∈ g.linkTriangle.edges) :
    boundary coeff edge=coeff f+coeff g := by
  let a := actualEdgeSrc edge
  let b := actualEdgeDst edge
  let S := Finset.univ.filter (fun h : ActualFace C.center => edge.val ∈ h.linkTriangle.edges)
  have hS : S.card ≤ 2 := by
    have he : edge.val=s(a,b) := (actualEdge_endpoints edge).symm
    change (Finset.univ.filter (fun f : ActualFace C.center => edge.val ∈ f.linkTriangle.edges)).card ≤ 2
    rw [he]
    refine (Geometry.UnitDiskVoronoi.actualLink_pair_faces_card C.center a b (actualEdge_ne edge)).le.trans ?_
    exact voronoiPairFaces_card_le_two C.center C.general_position.injective
      C.general_position.no_three C.general_position.no_four C.general_position.no_boundary_three
      (actualEdge_ne edge)
  have hfS : f ∈ S := by simp [S,hf]
  have hgS : g ∈ S := by simp [S,hg]
  have heq : ({f,g} : Finset (ActualFace C.center))=S :=
    Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hfS,Finset.singleton_subset_iff.mpr hgS⟩) (by simpa [hfg] using hS)
  simp only [boundary,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp only [actualEdgeFaceBoundary,mul_ite,mul_one,mul_zero]
  rw [←Finset.sum_filter]
  change (∑ h ∈ S,coeff h)=_
  rw [←heq]
  simp [hfg]

theorem boundary_bi_zero {R : ℝ} (D : Data R) (hRU : R ≤ radiusUpper)
    (label : Face D.prepared.center → ZMod 2)
    (hlabel : ∀ f g,(graph D.prepared.center).Adj f g → label f=label g)
    (edge : ActualEdge D.prepared.center) (he : BI D.prepared.center edge.val) :
    boundary (coefficient label) edge=0 := by
  let model := D.boundaryModel hRU
  obtain ⟨first,hfirst,hsecond⟩ := model.actualLink_edge_has_face
    D.prepared.general_position.no_three D.prepared.general_position.no_four
    D.prepared.general_position.no_boundary_three (actualEdgeSrc edge) (actualEdgeDst edge)
    (actualEdge_adj edge)
  rw [first.linkTriangle_vertices] at hfirst hsecond
  have hfirstEdge : edge.val ∈ first.linkTriangle.edges := by
    rw [←actualEdge_endpoints edge,first.linkTriangle_edge]
    exact ⟨actualEdge_ne edge,hfirst,hsecond⟩
  have hc := bi_actual_incidence_two model edge.val he first hfirstEdge
  obtain ⟨f,g,hfg,hset⟩ := Finset.card_eq_two.mp hc
  have hf : edge.val ∈ f.linkTriangle.edges := by
    have hh : f ∈ Finset.univ.filter
        (fun h : ActualFace D.prepared.center => edge.val ∈ h.linkTriangle.edges) := by
      rw [hset]
      simp
    exact (Finset.mem_filter.mp hh).2
  have hg : edge.val ∈ g.linkTriangle.edges := by
    have hh : g ∈ Finset.univ.filter
        (fun h : ActualFace D.prepared.center => edge.val ∈ h.linkTriangle.edges) := by
      rw [hset]
      simp
    exact (Finset.mem_filter.mp hh).2
  have hfm : Mixed f := mixed_of_bi_face edge.val he f hf
  have hgm : Mixed g := mixed_of_bi_face edge.val he g hg
  have hadj : (graph D.prepared.center).Adj ⟨f,hfm⟩ ⟨g,hgm⟩ :=
    ⟨(fun h => hfg (congrArg Subtype.val h)),edge.val,he,hf,hg⟩
  have hl := hlabel ⟨f,hfm⟩ ⟨g,hgm⟩ hadj
  rw [pair_boundary D.prepared.toPreparedCover _ edge f g hfg hf hg]
  simp only [coefficient,dite_eq_left hfm,dite_eq_left hgm]
  rw [hl]
  exact DiskCovering.N20.Lower.Classification.NormalForms.InnerEdgeClosure.add_self_two _

variable {R : ℝ} {D : Data R} (E : GuardedCycle D)

def guardFace (i : Fin E.k) : Face D.prepared.center := by
  refine ⟨E.face i,?_,?_⟩
  · exact ⟨D.cycle.owner (E.guard i),E.guard_mem i,(D.cycle.owner_range _).2 ⟨E.guard i,rfl⟩⟩
  · exact ⟨E.vertex i,E.left_mem i,(mem_interiorSites).mp (E.vertex_inner i)⟩

theorem guard_not_filling (hRU : R ≤ radiusUpper) (i : Fin E.k) : E.face i ∉ E.filling := by
  intro hf
  exact E.filling_all_inner hRU hf _ (E.guard_mem i)
    ((D.cycle.owner_range _).2 ⟨E.guard i,rfl⟩)

theorem core_face_on_ring (i : Fin E.k) :
    ∃ f ∈ E.filling,(E.chainEdge i).val ∈ f.linkTriangle.edges := by
  by_contra hn
  have hz : (∑ f ∈ E.filling,actualEdgeFaceBoundary f (E.chainEdge i))=0 := by
    apply Finset.sum_eq_zero
    intro f hf
    have he : (E.chainEdge i).val ∉ f.linkTriangle.edges := fun h => hn ⟨f,hf,h⟩
    simp [actualEdgeFaceBoundary,he]
  rw [E.filling_boundary_apply] at hz
  exact ((E.chain_nonzero_iff _).2 ⟨i,rfl⟩) hz

theorem boundary_on_ring (hRU : R ≤ radiusUpper)
    (label : Face D.prepared.center → ZMod 2) (i : Fin E.k) :
    boundary (coefficient label) (E.chainEdge i)=label (guardFace E i) := by
  obtain ⟨f,hf,he⟩ := core_face_on_ring E i
  have hfg : f ≠ E.face i := by
    intro h
    rw [h] at hf
    exact guard_not_filling E hRU i hf
  have hg : (E.chainEdge i).val ∈ (E.face i).linkTriangle.edges :=
    ((E.face i).linkTriangle_edge _ _).2 ⟨E.step_ne i,E.left_mem i,E.right_mem i⟩
  rw [pair_boundary D.prepared.toPreparedCover _ _ f (E.face i) hfg he hg,
    coefficient_inner_zero label f (E.filling_all_inner hRU hf),zero_add]
  exact dite_eq_left (guardFace E i).property

theorem actual_ii_in_filling (hRU : R ≤ radiusUpper)
    (hcomplete : ∀ f : ActualFace D.prepared.center,
      (∀ v ∈ f.val,v ∉ unitBoundaryCells D.prepared.center) → f ∈ E.filling)
    (edge : ActualEdge D.prepared.center)
    (ha : actualEdgeSrc edge ∉ unitBoundaryCells D.prepared.center)
    (hb : actualEdgeDst edge ∉ unitBoundaryCells D.prepared.center) :
    ∃ f ∈ E.filling,edge.val ∈ f.linkTriangle.edges :=
  DiskCovering.N20.Lower.Classification.NormalForms.InnerEdgeClosure.actual_inner_edge_in_complete_filling D hRU E.filling
    (fun _ hf => E.filling_all_inner hRU hf) hcomplete edge ha hb
    (E.filling_graph_connected hRU _ _ ((mem_interiorSites).mpr ha) ((mem_interiorSites).mpr hb))

/-- At an inner vertex, all non-ring boundary coefficients vanish. -/
theorem boundary_inner_off_ring_zero (hRU : R ≤ radiusUpper)
    (hcomplete : ∀ f : ActualFace D.prepared.center,
      (∀ v ∈ f.val,v ∉ unitBoundaryCells D.prepared.center) → f ∈ E.filling)
    (label : Face D.prepared.center → ZMod 2)
    (hlabel : ∀ f g,(graph D.prepared.center).Adj f g → label f=label g)
    (edge : ActualEdge D.prepared.center) (v : Fin D.prepared.m)
    (hv : v ∈ edge.val) (hinner : v ∉ unitBoundaryCells D.prepared.center)
    (hnot : ¬ ∃ i : Fin E.k,E.chainEdge i=edge) :
    boundary (coefficient label) edge=0 := by
  by_cases hbi : BI D.prepared.center edge.val
  · exact boundary_bi_zero D hRU label hlabel edge hbi
  have ha : actualEdgeSrc edge ∉ unitBoundaryCells D.prepared.center := by
    intro houter
    rcases (actualEdge_mem edge v).2 hv with h | h
    · exact hinner (h ▸ houter)
    · apply hbi
      refine ⟨actualEdgeSrc edge,actualEdgeDst edge,(actualEdge_endpoints edge).symm,houter,?_⟩
      change actualEdgeDst edge ∉ unitBoundaryCells D.prepared.center
      exact h ▸ hinner
  have hb : actualEdgeDst edge ∉ unitBoundaryCells D.prepared.center := by
    intro houter
    apply hbi
    refine ⟨actualEdgeDst edge,actualEdgeSrc edge,?_,houter,ha⟩
    rw [←actualEdge_endpoints edge]
    exact Sym2.eq_swap
  obtain ⟨f,hf,he⟩ := actual_ii_in_filling E hRU hcomplete edge ha hb
  have hall (g : ActualFace D.prepared.center) (hg : edge.val ∈ g.linkTriangle.edges) : g ∈ E.filling := by
    by_contra hgn
    have hfPair := (f.linkTriangle_edge _ _).1
      (by simpa [actualEdge_endpoints] using he : s(actualEdgeSrc edge,actualEdgeDst edge) ∈ f.linkTriangle.edges)
    have hgPair := (g.linkTriangle_edge _ _).1
      (by simpa [actualEdge_endpoints] using hg : s(actualEdgeSrc edge,actualEdgeDst edge) ∈ g.linkTriangle.edges)
    obtain ⟨i,hi⟩ := E.face_pair_on_ring_of_other_outside f g hf hgn
      (actualEdgeSrc edge) (actualEdgeDst edge) (actualEdge_ne edge)
      hfPair.2.1 hfPair.2.2 hgPair.2.1 hgPair.2.2
    apply hnot
    exact ⟨i,Subtype.ext (hi.symm.trans (actualEdge_endpoints edge))⟩
  simp only [boundary,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro g _
  by_cases hg : edge.val ∈ g.linkTriangle.edges
  · rw [coefficient_inner_zero label g (E.filling_all_inner hRU (hall g hg)),zero_mul]
  · simp [actualEdgeFaceBoundary,hg]

end
end DiskCovering.N20.Lower.Classification.NormalForms.MixedFaces
