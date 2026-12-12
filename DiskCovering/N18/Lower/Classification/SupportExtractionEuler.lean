module

public import DiskCovering.N18.Lower.Classification.SupportExtractionInner
public import DiskCovering.N18.Lower.Classification.SupportLedgerEuler

@[expose] public section

/-!
Euler and triangle counts on the actual II/III subcomplex.

The vertex, edge and face types below are literal subtypes of the original
prepared diagram. Extension by zero intertwines their incidence maps.
Consequently the already proved III-only filling theorem and the original
face-boundary independence descend to this subcomplex. Connectivity and the
boundary incidence counts are those of the same selected supported circle.
-/

namespace DiskCovering.N18.Lower.Classification.ActualDisk
open Geometry.Basic (length)

open scoped BigOperators Classical
open Geometry.UnitDiskVoronoi Geometry.FiniteComplex.FiniteDirectedCycles Geometry.FiniteComplex.FiniteCycleFilling DiskCovering.N18.Lower.Classification.InnerDiskChains

noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (P : StrictInput R)

def innerEdges : Finset (Edge P) := Finset.univ.filter (fun e =>
  src P e∈P.innerSites ∧ dst P e∈P.innerSites)

abbrev InnerChainVertex := ↥P.innerSites
abbrev InnerEdge := ↥(innerEdges P)
abbrev InnerFace := ↥(innerFaces P)

def innerSrc (e : InnerEdge P) : InnerChainVertex P :=
  ⟨src P e.val,(Finset.mem_filter.mp e.property).2.1⟩

def innerDst (e : InnerEdge P) : InnerChainVertex P :=
  ⟨dst P e.val,(Finset.mem_filter.mp e.property).2.2⟩

def innerFaceBoundary (f : InnerFace P) (e : InnerEdge P) : ZMod 2 :=
  faceBoundary P f.val e.val

theorem innerFace_III (f : InnerFace P) : III P f.val := (Finset.mem_filter.mp f.property).2

theorem innerSrc_ne_dst (e : InnerEdge P) : innerSrc P e≠innerDst P e := by
  intro h
  exact (edge_adj P e.val).ne (congrArg Subtype.val h)

theorem mem_innerEdges_iff_all (e : Edge P) :
    e∈innerEdges P ↔ ∀ v, v∈e.val → v∈P.innerSites := by
  constructor
  · intro he v hv
    obtain ⟨hs,ht⟩ := (Finset.mem_filter.mp he).2
    rw [← edge_endpoints P e] at hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact hs
    · exact ht
  · intro h
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
    · apply h
      rw [← edge_endpoints P e]
      simp
    · apply h
      rw [← edge_endpoints P e]
      simp

theorem III_incident_innerEdge (f : Face P) (hf : III P f) (e : Edge P)
    (hfe : incident P f e.val) : e∈innerEdges P := by
  rw [← edge_endpoints P e] at hfe
  obtain ⟨_,hs,ht⟩ := (pair_incident_iff P f _ _).1 hfe
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    III_vertex_inner P f hf _ hs,III_vertex_inner P f hf _ ht⟩

def extendOn {α M : Type*} [Zero M] (s : Finset α) (f : ↥s → M) (a : α) : M :=
  if ha : a∈s then f ⟨a,ha⟩ else 0

private theorem sum_subtype_of_zero {α M : Type*} [Fintype α] [AddCommMonoid M]
    (s : Finset α) (f : α → M) (hz : ∀ a∉s, f a=0) :
    (∑ a : ↥s, f a.val)=∑ a, f a := by
  classical
  calc
    _ = ∑ a∈s, f a := Finset.sum_attach s f
    _ = _ := Finset.sum_subset (Finset.subset_univ _) (fun a _ ha => hz a ha)

private theorem sum_extendOn {α M : Type*} [Fintype α] [AddCommMonoid M]
    (s : Finset α) (f : ↥s → M) :
    (∑ a, extendOn s f a)=∑ a : ↥s, f a := by
  classical
  calc
    _ = ∑ a : ↥s, extendOn s f a.val :=
      (sum_subtype_of_zero s (extendOn s f) (fun a ha => by simp [extendOn,ha])).symm
    _ = _ := Finset.sum_congr rfl (fun a _ => by simp [extendOn,a.property])

def extendInnerChain : (InnerEdge P → ZMod 2) →ₗ[ZMod 2] (Edge P → ZMod 2) where
  toFun := extendOn (innerEdges P)
  map_add' := by
    intro a b
    funext e
    by_cases he : e∈innerEdges P <;> simp [extendOn,he]
  map_smul' := by
    intro a b
    funext e
    by_cases he : e∈innerEdges P <;> simp [extendOn,he]

@[simp] theorem extendInnerChain_apply (c : InnerEdge P → ZMod 2) (e : InnerEdge P) :
    extendInnerChain P c e.val=c e := by
  simp [extendInnerChain,extendOn,e.property]

theorem extendInnerChain_injective : Function.Injective (extendInnerChain P) := by
  intro c d h
  funext e
  have he := congrFun h e.val
  simpa only [extendInnerChain_apply] using he

theorem extend_innerFaceBoundary (f : InnerFace P) :
    extendInnerChain P (innerFaceBoundary P f)=faceBoundary P f.val := by
  funext e
  by_cases he : e∈innerEdges P
  · simp [extendInnerChain,extendOn,he,innerFaceBoundary]
  · have hnot : ¬incident P f.val e.val :=
      fun hfe => he (III_incident_innerEdge P f.val (innerFace_III P f) e hfe)
    simp [extendInnerChain,extendOn,he,faceBoundary,hnot]

theorem innerFaceBoundary_independent : LinearIndependent (ZMod 2) (innerFaceBoundary P) := by
  have hfull : LinearIndependent (ZMod 2)
      (fun f : InnerFace P => faceBoundary P f.val) :=
    (faceBoundary_independent P).comp (fun f : InnerFace P => f.val)
      (fun _ _ h => Subtype.ext h)
  apply Fintype.linearIndependent_iff.mpr
  intro coeff hzero
  have h := congrArg (extendInnerChain P) hzero
  rw [map_sum,LinearMap.map_zero] at h
  simp_rw [LinearMap.map_smul,extend_innerFaceBoundary] at h
  exact (Fintype.linearIndependent_iff.mp hfull) coeff h

private theorem incidence_extension_sum (c : InnerEdge P → ZMod 2) (v : Vertex P) :
    ((incidence (src P) (dst P)).mulVecLin (extendInnerChain P c)) v=
      ∑ e : InnerEdge P, if v=src P e.val ∨ v=dst P e.val then c e else 0 := by
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]
  calc
    _ = ∑ e : Edge P, extendOn (innerEdges P)
        (fun a => (incidence (src P) (dst P) v a.val)*c a) e := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : e∈innerEdges P <;> simp [extendInnerChain,extendOn,he]
    _ = ∑ e : InnerEdge P, (incidence (src P) (dst P) v e.val)*c e := sum_extendOn _ _
    _ = _ := Finset.sum_congr rfl (fun e _ => by simp [incidence])

theorem incidence_extension_inner (c : InnerEdge P → ZMod 2) (v : InnerChainVertex P) :
    ((incidence (src P) (dst P)).mulVecLin (extendInnerChain P c)) v.val=
      ((incidence (innerSrc P) (innerDst P)).mulVecLin c) v := by
  rw [incidence_extension_sum]
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,incidence,ite_mul,one_mul,zero_mul]
  apply Finset.sum_congr rfl
  intro e _
  simp [innerSrc,innerDst,Subtype.ext_iff]

theorem incidence_extension_outside (c : InnerEdge P → ZMod 2) (v : Vertex P)
    (hv : v∉P.innerSites) :
    ((incidence (src P) (dst P)).mulVecLin (extendInnerChain P c)) v=0 := by
  rw [incidence_extension_sum]
  apply Finset.sum_eq_zero
  intro e _
  have hs : v≠src P e.val := by
    intro h
    apply hv
    rw [h]
    exact (innerSrc P e).property
  have ht : v≠dst P e.val := by
    intro h
    apply hv
    rw [h]
    exact (innerDst P e).property
  simp [hs,ht]

theorem extendInnerChain_closed (c : InnerEdge P → ZMod 2)
    (hc : (incidence (innerSrc P) (innerDst P)).mulVecLin c=0) :
    (incidence (src P) (dst P)).mulVecLin (extendInnerChain P c)=0 := by
  funext v
  by_cases hv : v∈P.innerSites
  · rw [incidence_extension_inner P c ⟨v,hv⟩]
    exact congrFun hc ⟨v,hv⟩
  · exact incidence_extension_outside P c v hv

theorem innerFaceBoundary_closed (f : InnerFace P) :
    (incidence (innerSrc P) (innerDst P)).mulVecLin (innerFaceBoundary P f)=0 := by
  funext v
  have h := incidence_extension_inner P (innerFaceBoundary P f) v
  rw [extend_innerFaceBoundary,faceBoundary_closed] at h
  simpa using h.symm

theorem extendInnerChain_II (c : InnerEdge P → ZMod 2) : IsIIChain P (extendInnerChain P c) := by
  intro e he
  by_cases hII : e∈innerEdges P
  · obtain ⟨v,hv,hve⟩ := he
    have hinner := (mem_innerEdges_iff_all P e).1 hII v hve
    exact False.elim ((Finset.mem_sdiff.mp hinner).2 hv)
  · simp [extendInnerChain,extendOn,hII]

/-- Every closed chain on the literal II edge subtype has coefficients on
the literal III face subtype. All zero coefficients are removed only after
the actual ambient filling theorem proves they are zero. -/
theorem inner_cycle_filling (c : InnerEdge P → ZMod 2)
    (hc : (incidence (innerSrc P) (innerDst P)).mulVecLin c=0) :
    ∃ coeff : InnerFace P → ZMod 2, (∑ f, coeff f • innerFaceBoundary P f)=c := by
  obtain ⟨a,⟨ha,hIII⟩,_⟩ := existsUnique_III_filling P (extendInnerChain P c)
    (extendInnerChain_closed P c hc) (extendInnerChain_II P c)
  refine ⟨fun f => a f.val,?_⟩
  apply extendInnerChain_injective P
  rw [map_sum]
  simp_rw [LinearMap.map_smul,extend_innerFaceBoundary]
  calc
    _ = ∑ f : Face P, a f • faceBoundary P f := by
      refine sum_subtype_of_zero (innerFaces P) (fun f => a f • faceBoundary P f) ?_
      intro f hf
      have hnot : ¬III P f := by simpa [innerFaces] using hf
      have hz : a f=0 := by
        by_contra hn
        exact hnot (hIII f hn)
      simp [hz]
    _ = _ := ha

namespace SupportedExtraction

variable (S : SupportedExtraction P)

theorem inner_labelConnected (S : SupportedExtraction P) : LabelConnected (innerSrc P) (innerDst P) := by
  intro label hedge u v
  let L : Vertex P → ZMod 2 := fun x => if hx : x∈P.innerSites then label ⟨x,hx⟩ else 0
  have hstep (a b : Vertex P) (hab : (selectedGraph P S.coeff).Adj a b) : L a=L b := by
    obtain ⟨hne,f,hf,hfa,hfb⟩ := hab
    have hIII := S.onlyIII f hf
    have ha : a∈P.innerSites := III_vertex_inner P f hIII a hfa
    have hb : b∈P.innerSites := III_vertex_inner P f hIII b hfb
    have hadj : (graph P).Adj a b :=
      (triangle P f).adj_of_mem_vertices (graph P) (triangle_valid P f) hne
        (by simpa only [vertices_eq] using hfa) (by simpa only [vertices_eq] using hfb)
    let e : Edge P := ⟨s(a,b), by simpa only [SimpleGraph.mem_edgeSet] using hadj⟩
    have he : e∈innerEdges P := by
      apply (mem_innerEdges_iff_all P e).2
      intro w hw
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact ha
      · exact hb
    let ei : InnerEdge P := ⟨e,he⟩
    have hends : L (src P e)=L (dst P e) := by
      have hs : src P e ∈ P.innerSites := (Finset.mem_filter.mp he).2.1
      have ht : dst P e ∈ P.innerSites := (Finset.mem_filter.mp he).2.2
      have hlabel := hedge ei
      change label ⟨src P e,hs⟩ = label ⟨dst P e,ht⟩ at hlabel
      simpa only [L, dite_eq_left hs, dite_eq_left ht] using hlabel
    rcases Sym2.eq_iff.mp (edge_endpoints P e) with ⟨hs,ht⟩ | ⟨hs,ht⟩
    · simpa only [hs,ht] using hends
    · simpa only [hs,ht] using hends.symm
  have hr := S.selected_connected P u.val u.property v.val v.property
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  have hreach : ∀ {x y : Vertex P},
      Relation.ReflTransGen (selectedGraph P S.coeff).Adj x y → L x=L y := by
    intro x y hxy
    induction hxy with
    | refl => rfl
    | tail _ hadj ih => exact ih.trans (hstep _ _ hadj)
  have heq : L u.val=L v.val := hreach hr
  simpa [L,u.property,v.property] using heq

def circleInnerEdge (i : Fin S.circle.length) : InnerEdge P :=
  ⟨S.circle.edge P i,(mem_innerEdges_iff_all P _).2 (by
    intro v hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact S.circle.vertices_inner P (S.circle.vertex_mem P i)
    · exact S.circle.vertices_inner P (S.circle.vertex_mem P (finRotate S.circle.length i)))⟩

def innerBoundarySet : Finset (InnerEdge P) := Finset.univ.image (S.circleInnerEdge P)

theorem circleInnerEdge_injective : Function.Injective (S.circleInnerEdge P) := by
  intro i j hij
  exact S.circle.edge_injective P (congrArg Subtype.val hij)

theorem innerBoundarySet_card : (S.innerBoundarySet P).card=S.circle.length := by
  simpa only [innerBoundarySet,Finset.card_univ,Fintype.card_fin] using
    Finset.card_image_of_injective Finset.univ (S.circleInnerEdge_injective P)

theorem mem_innerBoundarySet (e : InnerEdge P) :
    e∈S.innerBoundarySet P ↔ ∃ i : Fin S.circle.length,
      e.val.val=s(S.circle.vertex i,S.circle.vertex (finRotate S.circle.length i)) := by
  constructor
  · intro he
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
    exact ⟨i,(congrArg (fun a : InnerEdge P => a.val.val) hi).symm⟩
  · rintro ⟨i,hi⟩
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,Subtype.ext (Subtype.ext hi.symm)⟩

theorem inner_incidence_count (e : InnerEdge P) :
    (Finset.univ.filter (fun f : InnerFace P => incident P f.val e.val.val)).card=
      if e∈S.innerBoundarySet P then 1 else 2 := by
  let T : Finset (InnerFace P) := Finset.univ.filter (fun f => incident P f.val e.val.val)
  have himage : T.image Subtype.val=
      Finset.univ.filter (fun f : Face P => III P f ∧ incident P f e.val.val) := by
    ext f
    constructor
    · intro hf
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,innerFace_III P g,
        (Finset.mem_filter.mp hg).2⟩
    · intro hf
      obtain ⟨hIII,hinc⟩ := (Finset.mem_filter.mp hf).2
      let g : InnerFace P := ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hIII⟩⟩
      exact Finset.mem_image.mpr ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hinc⟩,rfl⟩
  have hc := Finset.card_image_of_injective T
    (show Function.Injective (Subtype.val : InnerFace P → Face P) from fun _ _ h => Subtype.ext h)
  rw [himage] at hc
  change T.card=_
  rw [← hc,S.inner_boundary_exact P e.val]
  have hII := (mem_innerEdges_iff_all P e.val).1 e.property
  rw [ite_eq_left hII]
  simp only [← S.mem_innerBoundarySet P e]

theorem inner_face_edge_count (f : InnerFace P) :
    (Finset.univ.filter (fun e : InnerEdge P => incident P f.val e.val.val)).card=3 := by
  let T : Finset (InnerEdge P) := Finset.univ.filter (fun e => incident P f.val e.val.val)
  have himage : T.image (fun e => e.val.val)=(triangle P f.val).edges := by
    ext e
    constructor
    · intro he
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
      exact (Finset.mem_filter.mp ha).2
    · intro he
      let a : Edge P := ⟨e,incident_edge P f.val e he⟩
      let ai : InnerEdge P := ⟨a,III_incident_innerEdge P f.val (innerFace_III P f) a he⟩
      exact Finset.mem_image.mpr ⟨ai,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,rfl⟩
  have hc := Finset.card_image_of_injective T
    (show Function.Injective (fun e : InnerEdge P => e.val.val) from
      fun _ _ h => Subtype.ext (Subtype.ext h))
  rw [himage] at hc
  have hv := triangle_valid P f.val
  have hab := hv.1.ne
  have hbc := hv.2.1.ne
  have hca := hv.2.2.ne
  have hthree : (triangle P f.val).edges.card=3 := by
    simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.edges,hab,hbc,hca,
      Ne.symm hab,Ne.symm hca]
  change T.card=3
  omega

theorem inner_euler (S : SupportedExtraction P) :
    P.innerSites.card+(innerFaces P).card=(innerEdges P).card+1 := by
  obtain ⟨v,hv,_⟩ := S.origin.actual_origin_site
  have : Nonempty (InnerChainVertex P) := ⟨⟨v,hv⟩⟩
  have h := DiskCovering.N18.Lower.Classification.InnerChainEuler.euler_of_cycle_filling (innerSrc P) (innerDst P)
    (innerSrc_ne_dst P) (S.inner_labelConnected P) (innerFaceBoundary P)
    (innerFaceBoundary_independent P) (innerFaceBoundary_closed P) (inner_cycle_filling P)
  simpa only [InnerChainVertex,InnerFace,InnerEdge,Fintype.card_coe] using h

/-- The actual III face count consumed by the small inner-disk census.
No faces or edges have been added, deleted or supplied independently. -/
theorem inner_face_count :
    (innerFaces P).card+S.circle.length+2=2*P.innerSites.card ∧
      (innerFaces P).card=2*P.innerSites.card-S.circle.length-2 := by
  have hinc := DiskCovering.N18.Lower.Classification.InnerChainEuler.triangular_incidence_count
    (fun f : InnerFace P => fun e : InnerEdge P => incident P f.val e.val.val)
    (S.innerBoundarySet P) (inner_face_edge_count P) (S.inner_incidence_count P)
  have hinc' : 3*(innerFaces P).card+S.circle.length=2*(innerEdges P).card := by
    simpa only [InnerFace,InnerEdge,Fintype.card_coe,S.innerBoundarySet_card P] using hinc
  exact ⟨DiskCovering.N18.Lower.Classification.InnerChainEuler.triangular_disk_equation (S.inner_euler P) hinc',
    DiskCovering.N18.Lower.Classification.InnerChainEuler.triangular_disk_faces (S.inner_euler P) hinc'⟩

end SupportedExtraction

end
end DiskCovering.N18.Lower.Classification.ActualDisk
