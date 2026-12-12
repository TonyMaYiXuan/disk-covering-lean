module

public import DiskCovering.N17.Lower.Classification.CoreBoundaryCriterion

@[expose] public section

/-! Connectivity of all original mixed faces through original BI edges.

At an inner site, the local mixed-face incidence graph has precisely two
one-face columns: the incoming and outgoing core edges.  Handshaking joins
their two support faces.  The complete actual neighbor link then propagates
this component to every mixed face at that site.  The actual Hamiltonian
inner ring joins these local components.  Neither an outer-ear deletion nor
an assumed annular topology is used. -/

namespace DiskCovering.N17.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.FiniteComplex.FiniteLinkIncidence
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open scoped Classical

noncomputable section

namespace PreparedCover

variable {ρ : ℝ} (G : PreparedCover ρ)

def mixedFaceEdge (f : G.MixedFace) (e : Sym2 (Fin 17)) : Prop :=
  e ∈ f.val.linkTriangle.edges

def mixedEdgeFaces (e : Sym2 (Fin 17)) : Finset G.MixedFace :=
  Finset.univ.filter (fun f => G.mixedFaceEdge f e)

theorem mixedFace_not_inner (f : G.MixedFace) :
    f.val ∉ innerVoronoiFaces G.centers := by
  intro hf
  obtain ⟨v,hv,hout⟩ := f.property.2
  exact hout ((G.inner_face_iff _).mp hf v hv)

theorem mixedFaceEdge_pair (f : G.MixedFace) (u v : Fin 17) :
    G.mixedFaceEdge f s(u,v) ↔ u ≠ v ∧ u ∈ f.val.val ∧ v ∈ f.val.val :=
  f.val.linkTriangle_edge u v

theorem mixed_pair_card_two {u v : Fin 17} (hu : G.InnerSite u)
    (hv : ¬ G.InnerSite v) (hadj : (actualLinkSkeleton G.centers).Adj u v) :
    (G.mixedEdgeFaces s(u,v)).card = 2 := by
  let e : G.MixedEdge := ⟨(v,u),hv,hu,hadj.symm⟩
  have heq : (Finset.univ.filter (fun f : G.MixedFace => e ∈ G.mixedIncident f)) =
      G.mixedEdgeFaces s(u,v) := by
    ext f
    simp only [mixedEdgeFaces,Finset.mem_filter,Finset.mem_univ,true_and,
      G.mem_mixedIncident,G.mixedFaceEdge_pair,e,and_comm]
    constructor
    · rintro ⟨hu,hv⟩; exact ⟨hadj.ne,hu,hv⟩
    · rintro ⟨_,hu,hv⟩; exact ⟨hu,hv⟩
  rw [← heq]
  exact G.mixed_edge_two e

end PreparedCover

private theorem sym2_at_vertex {V : Type*} (v : V) (e : Sym2 V) (he : v ∈ e) :
    ∃ a, e = s(v,a) := by
  obtain ⟨x,y⟩ := e
  rcases Sym2.mem_iff.mp he with rfl | rfl
  · exact ⟨y,rfl⟩
  · exact ⟨x,Sym2.eq_swap⟩

namespace SupportedCycle
open DiskCovering.Geometry.Basic (length)

variable {ρ : ℝ} {G : PreparedCover ρ} (S : SupportedCycle G)

include S in
theorem mixed_pair_card_one {u v : Fin 17} (hu : G.InnerSite u)
    (hv : G.InnerSite v) (hne : u ≠ v)
    (hf : ∃ f : G.MixedFace, G.mixedFaceEdge f s(u,v)) :
    (G.mixedEdgeFaces s(u,v)).card = 1 := by
  obtain ⟨f,hf⟩ := hf
  have hfm := (G.mixedFaceEdge_pair f u v).mp hf
  apply Finset.card_eq_one.mpr
  refine ⟨f,?_⟩
  ext g
  simp only [DiskCovering.N17.Lower.Classification.PreparedCover.mixedEdgeFaces,Finset.mem_filter,Finset.mem_univ,
    true_and,Finset.mem_singleton]
  constructor
  · intro hg
    have hgm := (G.mixedFaceEdge_pair g u v).mp hg
    apply Subtype.ext
    exact S.outer_face_unique_on_inner_edge u v hu hv hne g.val f.val
      (G.mixedFace_not_inner g) (G.mixedFace_not_inner f)
      hgm.2.1 hgm.2.2 hfm.2.1 hfm.2.2
  · rintro rfl
    exact hf

include S in
theorem mixed_pair_count_at_inner {u v : Fin 17} (hu : G.InnerSite u)
    (hne : u ≠ v) (hf : ∃ f : G.MixedFace, G.mixedFaceEdge f s(u,v)) :
    (G.mixedEdgeFaces s(u,v)).card = if G.InnerSite v then 1 else 2 := by
  by_cases hv : G.InnerSite v
  · simpa only [hv,ite_true] using S.mixed_pair_card_one hu hv hne hf
  · obtain ⟨f,hf⟩ := hf
    have hm := (G.mixedFaceEdge_pair f u v).mp hf
    have hadj : (actualLinkSkeleton G.centers).Adj u v := by
      apply f.val.linkTriangle.adj_of_mem_vertices (actualLinkSkeleton G.centers)
        (f.val.linkTriangle_valid G.normalized.no_three_collinear) hne
      · simpa only [f.val.linkTriangle_vertices] using hm.2.1
      · simpa only [f.val.linkTriangle_vertices] using hm.2.2
    simpa only [hv,ite_false] using G.mixed_pair_card_two hu hv hadj

private theorem support_index_at_vertex (i j : Fin S.cycle.length) (a : Fin 17)
    (he : s(S.cycle.vertex i,a) =
      s(S.cycle.vertex j,S.cycle.vertex (finRotate S.cycle.length j))) :
    j = (finRotate S.cycle.length).symm i ∨ j = i := by
  rcases Sym2.eq_iff.mp he with ⟨hu,_⟩ | ⟨hu,_⟩
  · exact Or.inr (S.cycle.vertex_injective hu).symm
  · left
    have hj : finRotate S.cycle.length j = i := (S.cycle.vertex_injective hu).symm
    have hp := congrArg (finRotate S.cycle.length).symm hj
    simpa only [Equiv.symm_apply_apply] using hp

/-- The only BII faces through an inner ring site are its two selected
support faces; the statement identifies the original faces themselves. -/
theorem mixed_inner_pair_at_vertex_of_check (hcheck : DiskCovering.N17.Lower.Classification.Kernel6Certificate.check = true) (i : Fin S.cycle.length) (a : Fin 17)
    (ha : G.InnerSite a) (hne : S.cycle.vertex i ≠ a)
    (f : G.MixedFace) (hif : S.cycle.vertex i ∈ f.val.val) (haf : a ∈ f.val.val) :
    f.val = S.supportFace ((finRotate S.cycle.length).symm i) ∨
      f.val = S.supportFace i := by
  obtain ⟨j,hf,hpair⟩ := S.outer_face_inner_edge_is_support_of_check hcheck f.val
    (G.mixedFace_not_inner f) (S.cycle.vertex i) a (S.vertex_inner i) ha hne hif haf
  rcases S.support_index_at_vertex i j a hpair with hj | hj
  · exact Or.inl (by simpa only [hj] using hf)
  · exact Or.inr (by simpa only [hj] using hf)

private theorem cycle_edge_ne (i : Fin S.cycle.length) :
    S.cycle.vertex i ≠ S.cycle.vertex (finRotate S.cycle.length i) :=
  (actualDirectedBoundary_simple G.normalized.no_three_collinear
    (innerVoronoiFaces G.centers)).1 _ (S.cycle.edge_mem i)

/-- Exactly the incoming and outgoing core edges have one local mixed
face at this inner site.  All other used local columns have two faces. -/
theorem mixed_boundary_edges_at_inner_of_check (hcheck : DiskCovering.N17.Lower.Classification.Kernel6Certificate.check = true) (i : Fin S.cycle.length)
    (e : Sym2 (Fin 17)) (he : S.cycle.vertex i ∈ e) :
    ((G.mixedEdgeFaces e).card = 1 ↔
      e = s(S.cycle.vertex ((finRotate S.cycle.length).symm i),S.cycle.vertex i) ∨
      e = s(S.cycle.vertex i,S.cycle.vertex (finRotate S.cycle.length i))) := by
  constructor
  · intro hc
    have hpos : 0 < (G.mixedEdgeFaces e).card := by omega
    obtain ⟨f,hf⟩ := Finset.card_pos.mp hpos
    have hf' : G.mixedFaceEdge f e := (Finset.mem_filter.mp hf).2
    obtain ⟨a,rfl⟩ := sym2_at_vertex (S.cycle.vertex i) e he
    have hm := (G.mixedFaceEdge_pair f _ _).mp hf'
    have hcount := S.mixed_pair_count_at_inner (S.vertex_inner i) hm.1 ⟨f,hf'⟩
    have ha : G.InnerSite a := by
      by_contra ha
      rw [ite_eq_right ha] at hcount
      omega
    obtain ⟨j,hj,hpair⟩ := S.outer_face_inner_edge_is_support_of_check hcheck f.val
      (G.mixedFace_not_inner f) (S.cycle.vertex i) a (S.vertex_inner i) ha hm.1 hm.2.1 hm.2.2
    rcases S.support_index_at_vertex i j a hpair with hp | hp
    · left
      simpa only [hp,Equiv.apply_symm_apply] using hpair
    · right
      simpa only [hp] using hpair
  · rintro (rfl | rfl)
    · let j := (finRotate S.cycle.length).symm i
      have hj : finRotate S.cycle.length j = i := (finRotate S.cycle.length).apply_symm_apply i
      have hne : S.cycle.vertex j ≠ S.cycle.vertex i := by
        simpa only [hj] using S.cycle_edge_ne j
      apply S.mixed_pair_card_one (S.vertex_inner j) (S.vertex_inner i) hne
      refine ⟨S.supportMixed j,(G.mixedFaceEdge_pair _ _ _).mpr ⟨hne,S.first_mem j,?_⟩⟩
      change S.cycle.vertex i ∈ (S.supportFace j).val
      simpa only [hj] using S.second_mem j
    · apply S.mixed_pair_card_one (S.vertex_inner i)
        (S.vertex_inner (finRotate S.cycle.length i)) (S.cycle_edge_ne i)
      exact ⟨S.supportMixed i,(G.mixedFaceEdge_pair _ _ _).mpr
        ⟨S.cycle_edge_ne i,S.first_mem i,S.second_mem i⟩⟩

/-- The endpoint path keeps the same inner vertex on every shared edge. -/
theorem support_ends_local_reachable_of_check (hcheck : DiskCovering.N17.Lower.Classification.Kernel6Certificate.check = true)
    (i : Fin S.cycle.length) :
    (localFaceGraph (fun e : Sym2 (Fin 17) => S.cycle.vertex i ∈ e) G.mixedFaceEdge).Reachable
      (S.supportMixed ((finRotate S.cycle.length).symm i)) (S.supportMixed i) := by
  let v := S.cycle.vertex i
  let j := (finRotate S.cycle.length).symm i
  let e₀ : Sym2 (Fin 17) := s(S.cycle.vertex j,v)
  let e₁ : Sym2 (Fin 17) := s(v,S.cycle.vertex (finRotate S.cycle.length i))
  let near : Sym2 (Fin 17) → Prop := fun e => v ∈ e
  let inc := G.mixedFaceEdge
  have hj : finRotate S.cycle.length j = i := (finRotate S.cycle.length).apply_symm_apply i
  have h₀ : inc (S.supportMixed j) e₀ := by
    apply (G.mixedFaceEdge_pair _ _ _).mpr
    refine ⟨?_,S.first_mem j,?_⟩
    · simpa only [v,hj] using S.cycle_edge_ne j
    · change S.cycle.vertex i ∈ (S.supportFace j).val
      simpa only [hj] using S.second_mem j
  have h₁ : inc (S.supportMixed i) e₁ :=
    (G.mixedFaceEdge_pair _ _ _).mpr
      ⟨S.cycle_edge_ne i,S.first_mem i,S.second_mem i⟩
  have hlocal := two_boundary_faces_reachable near inc e₀ e₁
    (S.supportMixed j) (S.supportMixed i)
    (by simp [near,e₀]) (by simp [near,e₁]) h₀ h₁
    (fun f => by
      simpa only [near,inc,DiskCovering.N17.Lower.Classification.PreparedCover.mixedFaceEdge] using f.val.local_edge_card v)
    (by
      intro e he hfound
      obtain ⟨a,rfl⟩ := sym2_at_vertex v e he
      obtain ⟨f,hf⟩ := hfound
      have hn := ((G.mixedFaceEdge_pair f v a).mp hf).1
      have hc := S.mixed_pair_count_at_inner (S.vertex_inner i) hn ⟨f,hf⟩
      by_cases ha : G.InnerSite a
      · exact Or.inl (by simpa only [DiskCovering.N17.Lower.Classification.PreparedCover.mixedEdgeFaces,ha,ite_true] using hc)
      · exact Or.inr (by simpa only [DiskCovering.N17.Lower.Classification.PreparedCover.mixedEdgeFaces,ha,ite_false] using hc))
    (by
      intro e he
      exact S.mixed_boundary_edges_at_inner_of_check hcheck i e he)
    (by
      intro f g e d hfg hed hfe hge hfd hgd
      exact actualLink_unique_face_of_two_edges G.normalized.no_three_collinear
        f.val g.val e d (fun h => hfg (Subtype.ext h)) hed hfe hge hfd hgd)
  exact hlocal

/-- Every actual mixed-face step through the chosen inner vertex is
an actual BI adjacency. -/
theorem local_face_graph_le_mixed (i : Fin S.cycle.length) :
    localFaceGraph (fun e : Sym2 (Fin 17) => S.cycle.vertex i ∈ e) G.mixedFaceEdge ≤
      G.mixedGraph := by
  let v := S.cycle.vertex i
  let near : Sym2 (Fin 17) → Prop := fun e => v ∈ e
  let inc := G.mixedFaceEdge
  intro f g hfg
  obtain ⟨hne,e,he,hf,hg⟩ := hfg
  obtain ⟨a,rfl⟩ := sym2_at_vertex v e he
  have hfm := (G.mixedFaceEdge_pair f v a).mp hf
  have hgm := (G.mixedFaceEdge_pair g v a).mp hg
  have ha : ¬ G.InnerSite a := by
    intro ha
    apply hne
    apply Subtype.ext
    exact S.outer_face_unique_on_inner_edge v a (S.vertex_inner i) ha hfm.1
      f.val g.val (G.mixedFace_not_inner f) (G.mixedFace_not_inner g)
      hfm.2.1 hfm.2.2 hgm.2.1 hgm.2.2
  let d : G.MixedEdge := ⟨(a,v),ha,S.vertex_inner i,
    G.mixed_face_pair_adj f.val hfm.2.2 hfm.2.1 ha (S.vertex_inner i)⟩
  exact ⟨hne,d,(G.mem_mixedIncident f d).mpr ⟨hfm.2.2,hfm.2.1⟩,
    (G.mem_mixedIncident g d).mpr ⟨hgm.2.2,hgm.2.1⟩⟩

theorem support_ends_reachable_of_check (hcheck : DiskCovering.N17.Lower.Classification.Kernel6Certificate.check = true) (i : Fin S.cycle.length) :
    G.mixedGraph.Reachable (S.supportMixed ((finRotate S.cycle.length).symm i))
      (S.supportMixed i) :=
  (S.support_ends_local_reachable_of_check hcheck i).mono (S.local_face_graph_le_mixed i)

/-- Every actual mixed face containing an inner ring site lies in the
component of that site's outgoing support face.  The final propagation
uses the full actual neighbor link, so an extra local component is not
silently discarded. -/
theorem mixed_at_inner_reachable_of_check (hcheck : DiskCovering.N17.Lower.Classification.Kernel6Certificate.check = true) (i : Fin S.cycle.length) (f : G.MixedFace)
    (hif : S.cycle.vertex i ∈ f.val.val) :
    G.mixedGraph.Reachable (S.supportMixed i) f := by
  let v := S.cycle.vertex i
  let label : G.Face → Prop := fun h =>
    ∀ hh : G.IsMixedFace h, G.mixedGraph.Reachable (S.supportMixed i) ⟨h,hh⟩
  have hglue : ∀ a (g h : G.Face), (actualLinkSkeleton G.centers).Adj v a →
      v ∈ g.val → a ∈ g.val → v ∈ h.val → a ∈ h.val → label g = label h := by
    intro a g h hadj hvg hag hvh hah
    by_cases ha : G.InnerSite a
    · have good (q : G.Face) (hvq : v ∈ q.val) (haq : a ∈ q.val) : label q := by
        intro hq
        let q' : G.MixedFace := ⟨q,hq⟩
        rcases S.mixed_inner_pair_at_vertex_of_check hcheck i a ha hadj.ne q' hvq haq with he | he
        · have hq' : q' = S.supportMixed ((finRotate S.cycle.length).symm i) :=
            Subtype.ext he
          change G.mixedGraph.Reachable (S.supportMixed i) q'
          rw [hq']
          exact (S.support_ends_reachable_of_check hcheck i).symm
        · have hq' : q' = S.supportMixed i := Subtype.ext he
          change G.mixedGraph.Reachable (S.supportMixed i) q'
          rw [hq']
      exact propext ⟨fun _ => good h hvh hah,fun _ => good g hvg hag⟩
    · have hgm : G.IsMixedFace g :=
        ⟨⟨v,hvg,S.vertex_inner i⟩,⟨a,hag,ha⟩⟩
      have hhm : G.IsMixedFace h :=
        ⟨⟨v,hvh,S.vertex_inner i⟩,⟨a,hah,ha⟩⟩
      let g' : G.MixedFace := ⟨g,hgm⟩
      let h' : G.MixedFace := ⟨h,hhm⟩
      have hp : G.mixedGraph.Reachable g' h' := by
        by_cases he : g = h
        · have he' : g' = h' := Subtype.ext he
          rw [he']
        · let e : G.MixedEdge := ⟨(a,v),ha,S.vertex_inner i,hadj.symm⟩
          have hadj' : G.mixedGraph.Adj g' h' :=
            ⟨fun hh => he (congrArg Subtype.val hh),e,
              (G.mem_mixedIncident g' e).mpr ⟨hag,hvg⟩,
              (G.mem_mixedIncident h' e).mpr ⟨hah,hvh⟩⟩
          exact hadj'.reachable
      apply propext
      constructor
      · intro hg hh
        exact (hg hgm).trans hp
      · intro hh hg
        exact (hh hhm).trans hp.symm
  have heq := G.actualFace_labels_at_vertex G.normalized.no_three_collinear
    G.normalized.no_four_cocircular G.normalized.no_boundary_circumcenter
    label v hglue f.val (S.supportFace i) hif (S.first_mem i)
  have hbase : label (S.supportFace i) := by
    intro h
    exact SimpleGraph.Reachable.rfl
  have hf : label f.val := heq.symm ▸ hbase
  exact hf f.property

include S in
/-- The complete original mixed-face graph is connected.  All faces,
including zero-length fan transitions, are retained by this theorem. -/
theorem mixedGraph_connected_of_check (hcheck : DiskCovering.N17.Lower.Classification.Kernel6Certificate.check = true) : G.mixedGraph.Connected := by
  let zero : Fin S.cycle.length := ⟨0,S.cycle.length_pos⟩
  have hstep (i : Fin S.cycle.length) :
      G.mixedGraph.Reachable (S.supportMixed i)
        (S.supportMixed (finRotate S.cycle.length i)) :=
    (S.mixed_at_inner_reachable_of_check hcheck (finRotate S.cycle.length i) (S.supportMixed i)
      (S.second_mem i)).symm
  have hseq : ∀ k : ℕ, G.mixedGraph.Reachable (S.supportMixed zero)
      (S.supportMixed ((finRotate S.cycle.length)^[k] zero)) := by
    intro k
    induction k with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ k ih =>
        simpa only [Function.iterate_succ_apply'] using
          ih.trans (hstep ((finRotate S.cycle.length)^[k] zero))
  have hall (i : Fin S.cycle.length) :
      G.mixedGraph.Reachable (S.supportMixed zero) (S.supportMixed i) := by
    have hi : (finRotate S.cycle.length)^[i.val] zero = i := by
      apply Fin.ext
      rw [finRotate_iterate_val]
      simp [zero,Nat.mod_eq_of_lt i.isLt]
    simpa only [hi] using hseq i.val
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨S.supportMixed zero,?_⟩
  intro f
  obtain ⟨v,hv,hin⟩ := f.property.1
  obtain ⟨i,hi⟩ := S.all_inner_sites v hin
  exact (hall i).trans (S.mixed_at_inner_reachable_of_check hcheck i f (hi.symm ▸ hv))

end SupportedCycle

namespace PreparedCover
open DiskCovering.Geometry.Basic (length)

variable {ρ : ℝ} (G : PreparedCover ρ)

theorem mixedGraph_connected_of_check (hcheck : DiskCovering.N17.Lower.Classification.Kernel6Certificate.check = true) : G.mixedGraph.Connected := by
  obtain ⟨S⟩ := G.supported_cycle_exists
  exact S.mixedGraph_connected_of_check hcheck

/-- A cyclic listing, assuming the six-site finite check, of every original mixed face, with
exactly its original BI adjacencies and with no missing component. -/
theorem mixed_cycle_exists_of_check (hcheck : DiskCovering.N17.Lower.Classification.Kernel6Certificate.check = true) :
    ∃ xs : List G.MixedFace, xs.Nodup ∧ xs.length = Fintype.card G.MixedFace ∧
      3 ≤ xs.length ∧ (∀ f, f ∈ xs) ∧
      ∀ f g, G.mixedGraph.Adj f g ↔
        s(f,g) ∈ (DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs xs).map
          (fun fg => s(fg.1,fg.2)) :=
  G.mixed_complete_cycle (G.mixedGraph_connected_of_check hcheck)

end PreparedCover
end
end DiskCovering.N17.Lower.Classification
