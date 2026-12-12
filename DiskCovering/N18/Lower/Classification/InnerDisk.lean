module

public import DiskCovering.N18.Lower.Classification.InnerDiskVertexChains
public import DiskCovering.N18.Lower.Classification.ActualDiskMaximum
public import DiskCovering.N18.Lower.Classification.SupportedCircle

@[expose] public section

/-!
Unique III filling and the actual maximum principle.

The only diagram argument is `P : StrictInput R`: all faces, links, outer
edges and empty-circle witnesses used in these proofs come from `P`.
Theorems about an individual chain take that chain as an argument; they do
not take an assumed straight disk or assumed normal form as an argument.
-/

namespace DiskCovering.N18.Lower.Classification.ActualDisk
open Geometry.Basic (dot)

open scoped BigOperators Classical
open Geometry.UnitDiskVoronoi
open DiskCovering.N18.Lower.Classification.InnerDiskChains

noncomputable section

variable {R : ℝ} (P : StrictInput R)

def rawBoundary (coeff : Face P → ZMod 2) : Sym2 (Vertex P) → ZMod 2 :=
  DiskCovering.N18.Lower.Classification.InnerDiskChains.boundary (incident P) coeff

def liftChain (c : Edge P → ZMod 2) : Sym2 (Vertex P) → ZMod 2 := fun e =>
  if he : e ∈ (graph P).edgeSet then c ⟨e,he⟩ else 0

def III (f : Face P) : Prop :=
  Disjoint f.val P.diagram.toPreparedCover.boundaryOwners

def IsIIChain (c : Edge P → ZMod 2) : Prop :=
  ∀ e, (∃ v ∈ P.diagram.toPreparedCover.boundaryOwners, v ∈ e.val) → c e = 0

def SupportedOn (c : Edge P → ZMod 2) (s : Finset (Vertex P)) : Prop :=
  ∀ e, c e ≠ 0 → ∀ v, v ∈ e.val → v ∈ s

theorem incident_edge (f : Face P) (e : Sym2 (Vertex P)) (he : incident P f e) :
    e ∈ (graph P).edgeSet :=
  ((triangle P f).valid_iff_edges_subset (graph P)).1 (triangle_valid P f) e he

theorem incident_card_le_two (e : Sym2 (Vertex P)) :
    (DiskCovering.N18.Lower.Classification.InnerDiskChains.incidentFaces (incident P) e).card ≤ 2 := by
  by_cases he : ∃ f, incident P f e
  · rcases incidence_one_or_two P e he with h | h
    · change (Finset.univ.filter (fun f : Face P => incident P f e)).card ≤ 2
      omega
    · change (Finset.univ.filter (fun f : Face P => incident P f e)).card ≤ 2
      omega
  · have hz : DiskCovering.N18.Lower.Classification.InnerDiskChains.incidentFaces (incident P) e = ∅ := by
      ext f
      simp only [DiskCovering.N18.Lower.Classification.InnerDiskChains.incidentFaces,Finset.mem_filter,
        Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
      exact fun hf => he ⟨f,hf⟩
    rw [hz,Finset.card_empty]
    omega

theorem rawBoundary_eq_lift (coeff : Face P → ZMod 2) (c : Edge P → ZMod 2)
    (hfill : (∑ f, coeff f • faceBoundary P f) = c) :
    rawBoundary P coeff = liftChain P c := by
  funext e
  by_cases he : e ∈ (graph P).edgeSet
  · have h := congrFun hfill ⟨e,he⟩
    simpa only [rawBoundary,DiskCovering.N18.Lower.Classification.InnerDiskChains.boundary,liftChain,dite_eq_left he,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul,faceBoundary,mul_ite,mul_one,mul_zero]
      using h
  · have hno : ∀ f : Face P, ¬incident P f e :=
      fun f hf => he (incident_edge P f e hf)
    simp [rawBoundary,DiskCovering.N18.Lower.Classification.InnerDiskChains.boundary,hno,liftChain,he]

theorem boundaryFace_incidentFaces (i : Fin P.boundary.count) :
    DiskCovering.N18.Lower.Classification.InnerDiskChains.incidentFaces (incident P)
        s(P.boundary.owner i,P.boundary.owner (next P i)) = {boundaryFace P i} := by
  ext f
  simp only [DiskCovering.N18.Lower.Classification.InnerDiskChains.incidentFaces,Finset.mem_filter,Finset.mem_univ,
    true_and,Finset.mem_singleton]
  constructor
  · exact boundaryFace_unique P i f
  · rintro rfl
    exact boundaryFace_incident P i

theorem rawBoundary_zero_on_outer (coeff : Face P → ZMod 2) (c : Edge P → ZMod 2)
    (hfill : (∑ f, coeff f • faceBoundary P f) = c) (hII : IsIIChain P c)
    (v : Vertex P) (hv : v ∈ P.diagram.toPreparedCover.boundaryOwners)
    (e : Sym2 (Vertex P)) (he : v ∈ e) : rawBoundary P coeff e = 0 := by
  rw [rawBoundary_eq_lift P coeff c hfill]
  by_cases hedge : e ∈ (graph P).edgeSet
  · simpa only [liftChain,dite_eq_left hedge] using hII ⟨e,hedge⟩ ⟨v,hv,he⟩
  · simp [liftChain,hedge]

/-- Every coefficient in the unique filling of a genuine II chain is an
III coefficient.  This uses the actual boundary faces and actual links. -/
theorem ii_filling_only_III (coeff : Face P → ZMod 2) (c : Edge P → ZMod 2)
    (hfill : (∑ f, coeff f • faceBoundary P f) = c) (hII : IsIIChain P c) :
    ∀ f, coeff f ≠ 0 → III P f := by
  intro f hf
  apply Finset.disjoint_left.mpr
  intro v hvf hvouter
  obtain ⟨i,rfl⟩ := (P.boundary.owner_range v).1 hvouter
  apply hf
  exact DiskCovering.N18.Lower.Classification.InnerDiskChains.coefficients_zero_on_outer_link
    (fun e : Sym2 (Vertex P) => P.boundary.owner i ∈ e) (incident P) coeff
    (incident_card_le_two P)
    (rawBoundary_zero_on_outer P coeff c hfill hII _
      ((P.boundary.owner_range _).2 ⟨i,rfl⟩))
    s(P.boundary.owner i,P.boundary.owner (next P i)) (boundaryFace P i)
    (by simp) (boundaryFace_incidentFaces P i)
    (outer_face_reachable P i f hvf)

/-- Existence and uniqueness of the III-only filling.  No face has been
discarded before the unique actual filling is chosen. -/
theorem existsUnique_III_filling (c : Edge P → ZMod 2)
    (hc : (Geometry.FiniteComplex.FiniteCycleFilling.incidence (src P) (dst P)).mulVecLin c=0)
    (hII : IsIIChain P c) :
    ∃! coeff : Face P → ZMod 2,
      (∑ f, coeff f • faceBoundary P f)=c ∧ (∀ f, coeff f≠0 → III P f) := by
  obtain ⟨coeff,hfill,hunique⟩ := existsUnique_cycle_filling P c hc
  refine ⟨coeff,⟨hfill,ii_filling_only_III P coeff c hfill hII⟩,?_⟩
  intro other hother
  exact hunique other hother.1

theorem rawBoundary_zero_away (coeff : Face P → ZMod 2) (c : Edge P → ZMod 2)
    (hfill : (∑ f, coeff f • faceBoundary P f)=c)
    (s : Finset (Vertex P)) (hs : SupportedOn P c s)
    (v : Vertex P) (hv : v ∉ s) (e : Sym2 (Vertex P)) (hve : v ∈ e) :
    rawBoundary P coeff e=0 := by
  rw [rawBoundary_eq_lift P coeff c hfill]
  by_cases he : e ∈ (graph P).edgeSet
  · have hz : c ⟨e,he⟩=0 := by
      by_contra hn
      exact hv (hs ⟨e,he⟩ hn v hve)
    simp only [liftChain,dite_eq_left he,hz]
  · simp only [liftChain,dite_eq_right he]

/-- A vertex outside the boundary chain has one filling coefficient on its
whole actual star. -/
theorem star_coefficient_away (coeff : Face P → ZMod 2) (c : Edge P → ZMod 2)
    (hfill : (∑ f, coeff f • faceBoundary P f)=c)
    (s : Finset (Vertex P)) (hs : SupportedOn P c s)
    (v : Vertex P) (hv : v ∉ s) (f g : Face P)
    (hf : v ∈ f.val) (hg : v ∈ g.val) : coeff f=coeff g := by
  exact DiskCovering.N18.Lower.Classification.InnerDiskChains.coefficients_equal_on_local_path
    (fun e : Sym2 (Vertex P) => v ∈ e) (incident P) coeff
    (incident_card_le_two P) (rawBoundary_zero_away P coeff c hfill s hs v hv)
    (localFaceReach P v f g hf hg)

theorem selected_nonboundary_vertex_inner (coeff : Face P → ZMod 2)
    (c : Edge P → ZMod 2) (hfill : (∑ f, coeff f • faceBoundary P f)=c)
    (s : Finset (Vertex P)) (hs : SupportedOn P c s)
    (v : Vertex P) (hv : v ∉ s)
    (hselected : v ∈ fillingVertices (fun f : Face P => f.val) coeff) :
    v ∉ P.diagram.toPreparedCover.boundaryOwners := by
  intro houter
  obtain ⟨i,rfl⟩ := (P.boundary.owner_range v).1 houter
  obtain ⟨f,hf,hvf⟩ := (mem_fillingVertices _ _ _).1 hselected
  apply hf
  exact coefficients_zero_on_outer_link
    (fun e : Sym2 (Vertex P) => P.boundary.owner i ∈ e) (incident P) coeff
    (incident_card_le_two P) (rawBoundary_zero_away P coeff c hfill s hs _ hv)
    s(P.boundary.owner i,P.boundary.owner (next P i)) (boundaryFace P i)
    (by simp) (boundaryFace_incidentFaces P i) (outer_face_reachable P i f hvf)

/-- Every vertex of a filled II cycle away from the cycle has no actual
outer neighbour.  This follows from its entire III star, without using a
geometric crossing assertion or an assumed location of the vertex. -/
theorem ii_filling_no_outer_neighbor (coeff : Face P → ZMod 2)
    (c : Edge P → ZMod 2) (hfill : (∑ f, coeff f • faceBoundary P f)=c)
    (hII : IsIIChain P c) (s : Finset (Vertex P)) (hs : SupportedOn P c s)
    (v : Vertex P) (hv : v ∉ s)
    (hselected : v ∈ fillingVertices (fun f : Face P => f.val) coeff) :
    ∀ a ∈ P.diagram.toPreparedCover.boundaryOwners, ¬(graph P).Adj v a := by
  obtain ⟨f,hf,hvf⟩ := (mem_fillingVertices _ _ _).1 hselected
  intro a ha hva
  obtain ⟨g,hvg,hag⟩ := edge_faces_nonempty P hva
  have hvg' : v ∈ g.val := by simpa only [vertices_eq] using hvg
  have hag' : a ∈ g.val := by simpa only [vertices_eq] using hag
  have hg : coeff g ≠ 0 := by
    rw [← star_coefficient_away P coeff c hfill s hs v hv f g hvf hvg']
    exact hf
  exact Finset.disjoint_left.mp (ii_filling_only_III P coeff c hfill hII g hg) hag' ha

/-- A real half-plane containing a cycle's vertices contains every vertex
in its actual F₂ filling.  The proof is the genuine Voronoi-neighbour
maximum principle, so no topological filling location is assumed. -/
theorem filling_in_positive_halfplane (coeff : Face P → ZMod 2)
    (c : Edge P → ZMod 2) (hfill : (∑ f, coeff f • faceBoundary P f)=c)
    (s : Finset (Vertex P)) (hs : SupportedOn P c s)
    (d : Point) (hd : d ≠ (0,0))
    (hpos : ∀ v ∈ s, 0 < dot d (P.diagram.center v)) :
    ∀ v ∈ fillingVertices (fun f : Face P => f.val) coeff,
      0 < dot d (P.diagram.center v) := by
  apply filling_halfplane_of_local_maximum
    (fun f : Face P => f.val) (fun v e => v ∈ e) (incident P) coeff s
    (graph P) (fun v => dot d (P.diagram.center v)) 0 (incident_card_le_two P)
    (rawBoundary_zero_away P coeff c hfill s hs) (localFaceReach P)
    (fun v w hvw => by
      obtain ⟨f,hv,hw⟩ := edge_faces_nonempty P hvw
      exact ⟨f,by simpa only [vertices_eq] using hv,
        by simpa only [vertices_eq] using hw⟩) ?_ hpos
  intro v hv hn
  have hinner := selected_nonboundary_vertex_inner P coeff c hfill s hs v hn hv
  let nd : Point := (-d.1,-d.2)
  have hnd : nd ≠ (0,0) := by
    intro h
    apply hd
    apply Prod.ext
    · have hx := congrArg Prod.fst h
      simpa [nd] using hx
    · have hy := congrArg Prod.snd h
      simpa [nd] using hy
  obtain ⟨w,hvw,hincrease⟩ := inner_neighbor_increasing P v hinner nd hnd
  refine ⟨w,hvw,?_⟩
  dsimp [nd,dot] at hincrease ⊢
  linarith

end
end DiskCovering.N18.Lower.Classification.ActualDisk
