module

public import DiskCovering.N18.Lower.Classification.ActualDiskAffine
public import DiskCovering.Geometry.Radial.RadialBoundaryAdjacency
public import DiskCovering.Geometry.Radial.BoundaryFaceIncidence
public import DiskCovering.Geometry.Radial.RadialFaceExtension
public import DiskCovering.Geometry.FiniteComplex.FiniteLinkFaces
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
public import DiskCovering.Geometry.UnitDiskVoronoi.FaceChains

@[expose] public section

/-!
The complete finite straight disk of a prepared N18 competitor.

All vertices, edges, faces, and outer edges are extracted from `P`.  The
shared `UnitDiskVoronoi` provider retains the original `UnitDiskVoronoi`
objects and proves its finite assertions from their actual witnesses.
-/

namespace DiskCovering.N18.Lower.Classification.ActualDisk
open Geometry.Basic (PreparedCover sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open scoped BigOperators Classical
open Geometry.UnitDiskVoronoi Geometry.FiniteComplex.FiniteLinkEuler
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
open Geometry.Radial.UnitDiskVoronoi.BoundaryFaceIncidence
open Geometry.Radial.UnitDiskVoronoi.RadialFaceExtension

noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (P : StrictInput R)

def graph : SimpleGraph (Vertex P) := Geometry.UnitDiskVoronoi.actualLinkSkeleton P.diagram.center

/-- Sorting is used for the unoriented simplicial incidence table. -/
abbrev triangle (f : Face P) : Triangle (Vertex P) :=
  Geometry.UnitDiskVoronoi.VoronoiFace.linkTriangle f

abbrev incident (f : Face P) (e : Sym2 (Vertex P)) : Prop :=
  e ∈ (triangle P f).edges

theorem vertices_eq (f : Face P) : (triangle P f).vertices = f.val :=
  Geometry.UnitDiskVoronoi.VoronoiFace.linkTriangle_vertices f

theorem triangle_valid (f : Face P) : (triangle P f).Valid (graph P) :=
  Geometry.UnitDiskVoronoi.VoronoiFace.linkTriangle_valid P.diagram.general_position.no_three f

theorem pair_incident_iff (f : Face P) (i j : Vertex P) :
    incident P f s(i,j) ↔ i ≠ j ∧ i ∈ f.val ∧ j ∈ f.val :=
  Geometry.UnitDiskVoronoi.VoronoiFace.linkTriangle_edge f i j

theorem triangle_injective : Function.Injective (fun f : Face P => (triangle P f).vertices) := by
  intro f g h
  apply Subtype.ext
  simpa only [vertices_eq] using h

theorem free_edge (s : Finset (Face P)) (hs : s.Nonempty) :
    ∃ e, (s.filter (fun f => incident P f e)).card = 1 :=
  Geometry.UnitDiskVoronoi.actualLink_faces_free P.diagram.general_position.injective
    P.diagram.general_position.no_three P.diagram.general_position.no_four
    P.diagram.general_position.no_boundary_three s hs

theorem unique_face_of_two_edges (f g : Face P) (e d : Sym2 (Vertex P))
    (hfg : f ≠ g) (hed : e ≠ d) (hfe : incident P f e) (hge : incident P g e)
    (hfd : incident P f d) (hgd : incident P g d) : False :=
  Geometry.UnitDiskVoronoi.actualLink_unique_face_of_two_edges P.diagram.general_position.no_three
    f g e d hfg hed hfe hge hfd hgd

theorem local_edge_card (f : Face P) (v : Vertex P) :
    (Finset.univ.filter (fun e : Sym2 (Vertex P) => v ∈ e ∧ incident P f e)).card = 0 ∨
      (Finset.univ.filter (fun e : Sym2 (Vertex P) => v ∈ e ∧ incident P f e)).card = 2 :=
  Geometry.UnitDiskVoronoi.VoronoiFace.local_edge_card f v

theorem graph_connected : (graph P).Connected := by
  have : NeZero P.diagram.m := ⟨Nat.ne_of_gt P.diagram.positive⟩
  have : Nonempty (Vertex P) := ⟨⟨0, P.diagram.positive⟩⟩
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨⟨0, P.diagram.positive⟩, ?_⟩
  intro j
  rw [SimpleGraph.reachable_iff_reflTransGen]
  exact voronoiDualGraph_reachable P.diagram.center P.diagram.normalized _ j

theorem euler_count : Fintype.card (Vertex P) + Fintype.card (Face P) =
    Nat.card (graph P).edgeSet + 1 := by
  have h := P.actual_euler
  rw [show Nat.card (graph P).edgeSet = (voronoiEdges P.diagram.center).card from
    Geometry.UnitDiskVoronoi.actualLink_skeleton_edge_card P.diagram.center]
  have hfaces : Fintype.card (Face P) = P.diagram.toPreparedCover.faces.card := by
    simpa only [Geometry.Basic.PreparedCover.faces] using actualLink_face_card P.diagram.center
  rw [hfaces]
  simp only [Vertex, Fintype.card_fin]
  omega

def next : Equiv.Perm (Fin P.boundary.count) := finRotate P.boundary.count

theorem next_eq (i : Fin P.boundary.count) : next P i = P.boundary.next i := by
  apply Fin.ext
  exact Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i

def boundaryEdges : Finset (Sym2 (Vertex P)) :=
  Finset.univ.image (fun i : Fin P.boundary.count =>
    s(P.boundary.owner i, P.boundary.owner (next P i)))

def boundaryEdge (e : Sym2 (Vertex P)) : Prop := e ∈ boundaryEdges P

theorem boundary_step_ne (i : Fin P.boundary.count) :
    P.boundary.owner i ≠ P.boundary.owner (next P i) := by
  rw [next_eq]
  exact P.boundary.neighbor_labels_ne (by have := P.boundary_count_ge_eleven; omega) i

theorem boundary_step_adj (i : Fin P.boundary.count) :
    (graph P).Adj (P.boundary.owner i) (P.boundary.owner (next P i)) := by
  refine ⟨boundary_step_ne P i, P.boundary.switch i, ?_, ?_⟩
  · exact (P.boundary.switch_cells i).1
  · simpa only [next_eq] using (P.boundary.switch_cells i).2

/-- The combinatorial outside cycle is precisely the set of real pairs
which have a common restricted Voronoi point on the unit circle. -/
theorem boundary_pair_iff (i j : Vertex P) (hij : i ≠ j) :
    boundaryEdge P s(i,j) ↔ ∃ q, sqNorm q = 1 ∧
      VoronoiCell P.diagram.center i q ∧ VoronoiCell P.diagram.center j q := by
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
    have hp := Sym2.eq_iff.mp hk
    rcases hp with ⟨hki, hkj⟩ | ⟨hkj, hki⟩
    · refine ⟨P.boundary.switch k, P.boundary.switch_unit k, ?_, ?_⟩
      · simpa only [hki] using (P.boundary.switch_cells k).1
      · simpa only [← next_eq P k, hkj] using (P.boundary.switch_cells k).2
    · refine ⟨P.boundary.switch k, P.boundary.switch_unit k, ?_, ?_⟩
      · simpa only [← next_eq P k, hki] using (P.boundary.switch_cells k).2
      · simpa only [hkj] using (P.boundary.switch_cells k).1
  · rintro ⟨q, hq, hi, hj⟩
    obtain ⟨k, hk⟩ := P.boundary.shared_unit_point_is_switch
      P.diagram.normalizedCover hij hq hi hj
    have ho := boundary_switch_owners P.diagram.normalizedCover (boundary_step_ne P k)
      (P.boundary.switch_unit k) (P.boundary.switch_cells k).1
      (by simpa only [next_eq] using (P.boundary.switch_cells k).2)
    have hio := ho i (by simpa only [hk] using hi)
    have hjo := ho j (by simpa only [hk] using hj)
    apply Finset.mem_image.mpr
    refine ⟨k, Finset.mem_univ _, ?_⟩
    rcases hio with hio | hio <;> rcases hjo with hjo | hjo
    · exact False.elim (hij (hio.trans hjo.symm))
    · rw [hio, hjo]
    · rw [hio, hjo]; exact Sym2.eq_swap
    · exact False.elim (hij (hio.trans hjo.symm))

theorem boundary_pair_face_unique {i j : Vertex P} (hij : i ≠ j)
    (hb : boundaryEdge P s(i,j)) : ∃! f : Face P, incident P f s(i,j) := by
  obtain ⟨q, hq, hi, hj⟩ := (boundary_pair_iff P i j hij).1 hb
  obtain ⟨w, k, _hw, hki, hkj, hwi, hwj, hwk⟩ :=
    boundary_switch_has_inner_triple P.diagram.normalizedCover P.rho_lt_half hij hq hi hj
  obtain ⟨f, hf, _⟩ := triple_voronoi_tie_mem_faces P.diagram.center
    P.diagram.general_position.no_three hij hkj.symm hki.symm hwi hwj hwk
  have hfi : i ∈ f.val := by rw [hf]; simp
  have hfj : j ∈ f.val := by rw [hf]; simp
  refine ⟨f, (pair_incident_iff P f i j).2 ⟨hij, hfi, hfj⟩, ?_⟩
  intro g hg
  have hgm := (pair_incident_iff P g i j).1 hg
  exact Geometry.Radial.UnitDiskVoronoi.BoundaryFaceIncidence.boundary_pair_face_unique
    P.diagram.normalizedCover hij hq hi hj g f hgm.2.1 hgm.2.2 hfi hfj

theorem edge_incidence {i j : Vertex P} (hij : (graph P).Adj i j) :
    (Finset.univ.filter (fun f : Face P => incident P f s(i,j))).card =
      if boundaryEdge P s(i,j) then 1 else 2 := by
  by_cases hb : boundaryEdge P s(i,j)
  · rw [ite_eq_left hb]
    apply Finset.card_eq_one_iff_existsUnique.mpr
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      boundary_pair_face_unique P hij.1 hb
  · rw [ite_eq_right hb]
    rw [Geometry.UnitDiskVoronoi.actualLink_pair_faces_card P.diagram.center i j hij.1]
    have hnot (q : Point) (hq : sqNorm q = 1)
        (hi : VoronoiCell P.diagram.center i q) (hj : VoronoiCell P.diagram.center j q) : False :=
      hb ((boundary_pair_iff P i j hij.1).2 ⟨q, hq, hi, hj⟩)
    obtain ⟨q, _q', hi, hj, hkind, _⟩ := shared_pair_cell_extrema_are_boundary_or_face
      P.diagram.center P.diagram.general_position.injective
      P.diagram.general_position.no_three hij.1 hij.2
    obtain ⟨f, hfi, hfj⟩ : ∃ f : Face P, i ∈ f.val ∧ j ∈ f.val := by
      rcases hkind with hq | ⟨f, hfi, hfj, _⟩
      · exact (hnot q hq hi hj).elim
      · exact ⟨f, hfi, hfj⟩
    obtain ⟨g, hgf, hgi, hgj⟩ : ∃ g : Face P, g ≠ f ∧ i ∈ g.val ∧ j ∈ g.val := by
      rcases face_pair_boundary_or_second P.diagram.normalizedCover f hfi hfj hij.1 with
        ⟨w, hw, hwi, hwj⟩ | hg
      · exact (hnot w hw hwi hwj).elim
      · exact hg
    have hfmem : f.val ∈ voronoiPairFaces P.diagram.center i j := by
      simp [voronoiPairFaces, f.prop, hfi, hfj]
    have hgmem : g.val ∈ voronoiPairFaces P.diagram.center i j := by
      simp [voronoiPairFaces, g.prop, hgi, hgj]
    have hlo : 1 < (voronoiPairFaces P.diagram.center i j).card :=
      Finset.one_lt_card.mpr ⟨f.val, hfmem, g.val, hgmem,
        fun h => hgf (Subtype.ext h.symm)⟩
    have hhi := voronoiPairFaces_card_le_two P.diagram.center
      P.diagram.general_position.injective P.diagram.general_position.no_three
      P.diagram.general_position.no_four P.diagram.general_position.no_boundary_three hij.1
    omega

theorem edge_faces_nonempty {i j : Vertex P} (hij : (graph P).Adj i j) :
    ∃ f : Face P, i ∈ (triangle P f).vertices ∧ j ∈ (triangle P f).vertices := by
  have hc := edge_incidence P hij
  have hp : 0 < (Finset.univ.filter (fun f : Face P => incident P f s(i,j))).card := by
    split_ifs at hc <;> omega
  obtain ⟨f, hf⟩ := Finset.card_pos.mp hp
  have hf' := (pair_incident_iff P f i j).1 (Finset.mem_filter.mp hf).2
  exact ⟨f, by simpa only [vertices_eq] using hf'.2.1,
    by simpa only [vertices_eq] using hf'.2.2⟩

theorem vertex_has_face (i : Vertex P) : ∃ f : Face P, i ∈ (triangle P f).vertices := by
  have hm := P.actual_count_bounds.1
  have : Nontrivial (Vertex P) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by
    intro h
    have hval := congrArg Fin.val h
    change (0 : ℕ) = 1 at hval
    omega⟩
  obtain ⟨j, hij⟩ := (graph_connected P).preconnected.exists_adj_of_nontrivial i
  obtain ⟨f, hi, _⟩ := edge_faces_nonempty P hij
  exact ⟨f, hi⟩

theorem incidence_one_iff_boundary (e : Sym2 (Vertex P)) (he : ∃ f, incident P f e) :
    (Finset.univ.filter (fun f : Face P => incident P f e)).card = 1 ↔ boundaryEdge P e := by
  obtain ⟨i, j⟩ := e
  obtain ⟨f, hf⟩ := he
  have hedge := ((triangle P f).valid_iff_edges_subset (graph P)).1
    (triangle_valid P f) s(i,j) hf
  have hadj : (graph P).Adj i j := by
    simpa only [SimpleGraph.mem_edgeSet] using hedge
  rw [edge_incidence P hadj]
  split_ifs <;> simp_all

theorem incidence_one_or_two (e : Sym2 (Vertex P)) (he : ∃ f, incident P f e) :
    (Finset.univ.filter (fun f : Face P => incident P f e)).card = 1 ∨
      (Finset.univ.filter (fun f : Face P => incident P f e)).card = 2 := by
  obtain ⟨i, j⟩ := e
  obtain ⟨f, hf⟩ := he
  have hedge := ((triangle P f).valid_iff_edges_subset (graph P)).1
    (triangle_valid P f) s(i,j) hf
  have hadj : (graph P).Adj i j := by
    simpa only [SimpleGraph.mem_edgeSet] using hedge
  rw [edge_incidence P hadj]
  split_ifs <;> simp

def boundaryFace (i : Fin P.boundary.count) : Face P :=
  Classical.choose (boundary_pair_face_unique P (boundary_step_ne P i)
    (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))

theorem boundaryFace_incident (i : Fin P.boundary.count) :
    incident P (boundaryFace P i) s(P.boundary.owner i, P.boundary.owner (next P i)) :=
  (Classical.choose_spec (boundary_pair_face_unique P (boundary_step_ne P i)
    (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))).1

theorem boundaryFace_unique (i : Fin P.boundary.count) (f : Face P)
    (hf : incident P f s(P.boundary.owner i, P.boundary.owner (next P i))) :
    f = boundaryFace P i :=
  (Classical.choose_spec (boundary_pair_face_unique P (boundary_step_ne P i)
    (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))).2 f hf

theorem boundary_edges_at_owner (i : Fin P.boundary.count) (e : Sym2 (Vertex P)) :
    boundaryEdge P e ∧ P.boundary.owner i ∈ e ↔
      e = s(P.boundary.owner ((next P).symm i), P.boundary.owner i) ∨
      e = s(P.boundary.owner i, P.boundary.owner (next P i)) := by
  constructor
  · rintro ⟨hb, hi⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hb
    rw [← hj] at hi
    rcases Sym2.mem_iff.mp hi with hij | hij
    · have hji : j = i := P.boundary.owner_injective hij.symm
      subst j
      exact Or.inr hj.symm
    · have hn : next P j = i := P.boundary.owner_injective hij.symm
      have hji : j = (next P).symm i := (next P).eq_symm_apply.mpr hn
      left
      simpa only [hji, (next P).apply_symm_apply] using hj.symm
  · rintro (rfl | rfl)
    · constructor
      · exact Finset.mem_image.mpr ⟨(next P).symm i, Finset.mem_univ _, by simp⟩
      · simp
    · exact ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, by simp⟩

def faceGraph : SimpleGraph (Face P) := Geometry.FiniteComplex.FiniteLinkGraph.faceGraph (incident P)
def localFaceGraph (v : Vertex P) : SimpleGraph (Face P) :=
  Geometry.FiniteComplex.FiniteLinkIncidence.localFaceGraph (fun e : Sym2 (Vertex P) => v ∈ e) (incident P)

theorem consecutive_boundary_faces_reachable (i : Fin P.boundary.count) :
    (localFaceGraph P (P.boundary.owner i)).Reachable
      (boundaryFace P ((next P).symm i)) (boundaryFace P i) := by
  let e₀ := s(P.boundary.owner ((next P).symm i), P.boundary.owner i)
  let e₁ := s(P.boundary.owner i, P.boundary.owner (next P i))
  apply Geometry.FiniteComplex.FiniteLinkIncidence.two_boundary_faces_reachable
    (fun e : Sym2 (Vertex P) => P.boundary.owner i ∈ e) (incident P)
    e₀ e₁ _ _ (by simp [e₀]) (by simp [e₁])
  · simpa [e₀] using boundaryFace_incident P ((next P).symm i)
  · exact boundaryFace_incident P i
  · exact fun f => local_edge_card P f (P.boundary.owner i)
  · intro e _ he
    exact incidence_one_or_two P e he
  · intro e he
    constructor
    · intro hc
      have hpos : 0 < (Finset.univ.filter (fun f : Face P => incident P f e)).card := by omega
      obtain ⟨f, hf⟩ := Finset.card_pos.mp hpos
      have hb := (incidence_one_iff_boundary P e ⟨f, (Finset.mem_filter.mp hf).2⟩).1 hc
      exact (boundary_edges_at_owner P i e).1 ⟨hb, he⟩
    · intro hb
      have hb' := (boundary_edges_at_owner P i e).2 hb
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hb'.1
      have hinc : incident P (boundaryFace P j) e := by rw [← hj]; exact boundaryFace_incident P j
      exact (incidence_one_iff_boundary P e ⟨_, hinc⟩).2 hb'.1
  · exact unique_face_of_two_edges P

theorem localFaceGraph_le (v : Vertex P) : localFaceGraph P v ≤ faceGraph P := by
  intro f g h
  obtain ⟨hne, e, _, hf, hg⟩ := h
  exact ⟨hne, e, hf, hg⟩

theorem faceGraph_connected : (faceGraph P).Connected := by
  let zero : Fin P.boundary.count := ⟨0, P.boundary.count_pos⟩
  have hstep (i : Fin P.boundary.count) :
      (faceGraph P).Reachable (boundaryFace P i) (boundaryFace P (next P i)) := by
    have h := (consecutive_boundary_faces_reachable P (next P i)).mono
      (localFaceGraph_le P (P.boundary.owner (next P i)))
    simpa only [(next P).symm_apply_apply] using h
  have hseq : ∀ k : ℕ, (faceGraph P).Reachable (boundaryFace P zero)
      (boundaryFace P ((next P : Fin P.boundary.count → Fin P.boundary.count)^[k] zero)) := by
    intro k
    induction k with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ k ih =>
        simpa only [Function.iterate_succ_apply'] using ih.trans (hstep _)
  have hreach (i : Fin P.boundary.count) :
      (faceGraph P).Reachable (boundaryFace P zero) (boundaryFace P i) := by
    have hi : (next P : Fin P.boundary.count → Fin P.boundary.count)^[i.val] zero = i := by
      apply Fin.ext
      change ((finRotate P.boundary.count : Fin P.boundary.count → Fin P.boundary.count)^[i.val]
        zero).val = i.val
      rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val]
      simp [zero, Nat.mod_eq_of_lt i.isLt]
    simpa only [hi] using hseq i.val
  apply Geometry.FiniteComplex.FiniteLinkGraph.faceGraph_connected_of_free_edges (incident P) (boundaryFace P zero)
  · exact free_edge P
  · intro e f hc hf
    have hb := (incidence_one_iff_boundary P e ⟨f, hf⟩).1 hc
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hb
    have hfi : incident P f s(P.boundary.owner i, P.boundary.owner (next P i)) := by
      simpa only [hi] using hf
    rw [boundaryFace_unique P i f hfi]
    exact hreach i

theorem neighbor_link_connected (v : Vertex P) :
    ∀ a b, (graph P).Adj v a → (graph P).Adj v b →
      (triangleLinkGraph (triangle P) v).Reachable a b :=
  actual_neighbor_link_connected (triangle P) (graph P) v
    (triangle_valid P) (vertex_has_face P) (fun _ _ => edge_faces_nonempty P)
    (free_edge P) (faceGraph_connected P) (euler_count P)

theorem link_degree (v a : Vertex P) (hva : (graph P).Adj v a) :
    (triangleLinkGraph (triangle P) v).degree a =
      if boundaryEdge P s(v,a) then 1 else 2 := by
  rw [triangleLink_degree (triangle P) (graph P) v a hva.ne
    (triangle_valid P) (fun f g h => triangle_injective P h)]
  have heq : Finset.univ.filter (fun f : Face P =>
        v ∈ (triangle P f).vertices ∧ a ∈ (triangle P f).vertices) =
      Finset.univ.filter (fun f : Face P => incident P f s(v,a)) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, vertices_eq,
      pair_incident_iff]
    exact ⟨fun h => ⟨hva.ne, h⟩, fun h => h.2⟩
  rw [heq]
  exact edge_incidence P hva

/-! The F₂ filling is already available at this stage; geometric winding is
not used to manufacture a filling or to assume away holes. -/

abbrev Edge := (graph P).edgeSet
abbrev src (e : Edge P) : Vertex P := e.val.out.1
abbrev dst (e : Edge P) : Vertex P := e.val.out.2
abbrev faceBoundary (f : Face P) (e : Edge P) : ZMod 2 :=
  if incident P f e.val then 1 else 0

theorem edge_endpoints (e : Edge P) : s(src P e, dst P e) = e.val :=
  Geometry.UnitDiskVoronoi.actualEdge_endpoints e

theorem edge_adj (e : Edge P) : (graph P).Adj (src P e) (dst P e) :=
  Geometry.UnitDiskVoronoi.actualEdge_adj e

theorem faceBoundary_independent : LinearIndependent (ZMod 2) (faceBoundary P) :=
  Geometry.UnitDiskVoronoi.actualFaceBoundary_independent P.diagram.general_position.injective
    P.diagram.general_position.no_three P.diagram.general_position.no_four
    P.diagram.general_position.no_boundary_three

theorem faceBoundary_closed (f : Face P) :
    (Geometry.FiniteComplex.FiniteCycleFilling.incidence (src P) (dst P)).mulVecLin (faceBoundary P f) = 0 :=
  Geometry.UnitDiskVoronoi.actualFaceBoundary_closed P.diagram.general_position.no_three f

theorem labelConnected : Geometry.FiniteComplex.FiniteCycleFilling.LabelConnected (src P) (dst P) := by
  intro label hedge u v
  have hstep (a b : Vertex P) (hab : (graph P).Adj a b) : label a = label b := by
    let e : Edge P := ⟨s(a,b), by simpa only [SimpleGraph.mem_edgeSet] using hab⟩
    have heq : s(src P e, dst P e) = s(a,b) := edge_endpoints P e
    rcases Sym2.eq_iff.mp heq with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · simpa only [hs, ht] using hedge e
    · simpa only [hs, ht] using (hedge e).symm
  have hr := (graph_connected P).preconnected u v
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => rfl
  | tail _ hab ih => exact ih.trans (hstep _ _ hab)

theorem existsUnique_cycle_filling (c : Edge P → ZMod 2)
    (hc : (Geometry.FiniteComplex.FiniteCycleFilling.incidence (src P) (dst P)).mulVecLin c = 0) :
    ∃! x : Face P → ZMod 2, (∑ f, x f • faceBoundary P f) = c := by
  have : Nonempty (Vertex P) := ⟨⟨0, P.diagram.positive⟩⟩
  apply Geometry.FiniteComplex.FiniteCycleFilling.existsUnique_cycle_filling (src P) (dst P)
    (fun e => (edge_adj P e).ne) (labelConnected P) (faceBoundary P)
    (faceBoundary_independent P) (faceBoundary_closed P) ?_ c hc
  have hedges : Fintype.card (Edge P) = Nat.card (graph P).edgeSet :=
    Nat.card_eq_fintype_card.symm
  have h := euler_count P
  omega

end
end DiskCovering.N18.Lower.Classification.ActualDisk
