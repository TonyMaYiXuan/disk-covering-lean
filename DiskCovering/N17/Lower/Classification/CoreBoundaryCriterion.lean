module

public import DiskCovering.N17.Lower.Classification.Kernel6Criterion
public import DiskCovering.N17.Lower.Classification.MixedFaces
public import DiskCovering.N17.Lower.Geometry.FiniteTriangleFanBoundary
public import DiskCovering.N17.Lower.Classification.Kernel6BoundaryFinite

@[expose] public section

/-! The boundary of the complete actual III complex is the supported
Hamiltonian ring.  In particular every actual BII face is the original
support face of one ring edge.  The finite checks below concern only the
already proved four/five/six vertex templates; no position, orientation,
or symmetry condition is imposed on the centers of a competitor. -/

namespace DiskCovering.N17.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.N17.Lower.Geometry.FiniteTriangleFan DiskCovering.Geometry.FiniteComplex.FiniteTriangleFan
open scoped BigOperators Classical

noncomputable section

namespace SupportedCycle
open DiskCovering.Geometry.Basic (length)

variable {ρ : ℝ} {G : PreparedCover ρ} (S : SupportedCycle G)

private theorem four_pair_one_iff (h : S.cycle.length = 4) (u v : Fin 4)
    (hne : u ≠ v) :
    (((innerVoronoiFaces G.centers).filter
      (fun f => S.siteOfLength h u ∈ f.val ∧ S.siteOfLength h v ∈ f.val)).card = 1 ↔
      u = finRotate 4 v ∨ v = finRotate 4 u) := by
  let site := S.siteOfLength h
  let state := actualInnerFaceState G.centers site triangles4
  have hinput : RingInput triangles4 state :=
    actualInner_ringInput G.normalized.distinct G.normalized.no_three_collinear
      G.normalized.no_four_cocircular G.normalized.no_boundary_circumcenter
      site (S.siteOfLength_injective h) (S.siteOfLength_covers h)
      triangles4 triangles4_slots triangles4_frame_edge_match (S.siteOfLength_boundary h)
  obtain ⟨pivot,hfan⟩ := ringInput4_isFan state hinput
  have hm : edgeMultiplicity triangles4 state u v = fanMultiplicity triangles4 pivot u v := by
    unfold edgeMultiplicity fanMultiplicity
    apply Finset.sum_congr rfl
    intro j _
    simp only [hfan j]
  rw [← actualInner_edgeMultiplicity site (S.siteOfLength_injective h)
    (S.siteOfLength_covers h) triangles4 triangles4_slots u v,hm]
  exact fanMultiplicity4_one pivot u v hne

private theorem five_pair_one_iff (h : S.cycle.length = 5) (u v : Fin 5)
    (hne : u ≠ v) :
    (((innerVoronoiFaces G.centers).filter
      (fun f => S.siteOfLength h u ∈ f.val ∧ S.siteOfLength h v ∈ f.val)).card = 1 ↔
      u = finRotate 5 v ∨ v = finRotate 5 u) := by
  let site := S.siteOfLength h
  let state := actualInnerFaceState G.centers site triangles5
  have hinput : RingInput triangles5 state :=
    actualInner_ringInput G.normalized.distinct G.normalized.no_three_collinear
      G.normalized.no_four_cocircular G.normalized.no_boundary_circumcenter
      site (S.siteOfLength_injective h) (S.siteOfLength_covers h)
      triangles5 triangles5_slots triangles5_frame_edge_match (S.siteOfLength_boundary h)
  obtain ⟨pivot,hfan⟩ := ringInput5_isFan state hinput
  have hm : edgeMultiplicity triangles5 state u v = fanMultiplicity triangles5 pivot u v := by
    unfold edgeMultiplicity fanMultiplicity
    apply Finset.sum_congr rfl
    intro j _
    simp only [hfan j]
  rw [← actualInner_edgeMultiplicity site (S.siteOfLength_injective h)
    (S.siteOfLength_covers h) triangles5 triangles5_slots u v,hm]
  exact fanMultiplicity5_one pivot u v hne

private theorem six_pair_one_iff_of_check (hc : DiskCovering.N17.Lower.Classification.Kernel6Certificate.check = true) (h : S.cycle.length = 6) (u v : Fin 6)
    (hne : u ≠ v) :
    (((innerVoronoiFaces G.centers).filter
      (fun f => S.siteOfLength h u ∈ f.val ∧ S.siteOfLength h v ∈ f.val)).card = 1 ↔
      u = finRotate 6 v ∨ v = finRotate 6 u) := by
  obtain ⟨kind,shift,reflected,hmatch⟩ :=
    DiskCovering.N17.Lower.Classification.Kernel6Certificate.sound_of_check hc _ (S.six_admissible h)
  have hm : DiskCovering.N17.Lower.Classification.Kernel6Certificate.multiplicity (S.sixState h) u v =
      DiskCovering.N17.Lower.Classification.Kernel6Certificate.multiplicity (templateState kind shift reflected) u v := by
    unfold DiskCovering.N17.Lower.Classification.Kernel6Certificate.multiplicity
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro j _
    have hp : templateState kind shift reflected j ≠ 0 ↔ S.sixState h j ≠ 0 := by
      by_cases ht : ∃ k : Fin 4, vertices (DiskCovering.N17.Lower.Classification.Kernel6Certificate.slots j) =
          (vertices (DiskCovering.N17.Lower.Classification.Kernel6Certificate.template kind k)).image
            (DiskCovering.N17.Lower.Classification.Kernel6Certificate.dihedral shift reflected)
      · simp [templateState,ht,(hmatch j).mpr ht]
      · have hs : ¬ S.sixState h j ≠ 0 := fun hs => ht ((hmatch j).mp hs)
        simp [templateState,ht,hs]
    simp only [hp]
  rw [← S.six_multiplicity h u v,hm]
  exact templateMultiplicity6_one kind shift reflected u v hne

/-- A pair of distinct inner sites has exactly one actual III face if and
only if it is an edge of this competitor's supported Hamiltonian ring. -/
theorem inner_pair_one_iff_of_check (hc : DiskCovering.N17.Lower.Classification.Kernel6Certificate.check = true) (u v : Fin S.cycle.length) (hne : u ≠ v) :
    (((innerVoronoiFaces G.centers).filter
      (fun f => S.cycle.vertex u ∈ f.val ∧ S.cycle.vertex v ∈ f.val)).card = 1 ↔
      u = finRotate S.cycle.length v ∨ v = finRotate S.cycle.length u) := by
  have hlen : S.cycle.length = 4 ∨ S.cycle.length = 5 ∨ S.cycle.length = 6 := by
    rcases G.branch_counts with ⟨_,hI⟩ | ⟨_,hI⟩ | ⟨_,hI⟩
    · exact Or.inr (Or.inr (S.length_eq_inner.trans hI))
    · exact Or.inr (Or.inl (S.length_eq_inner.trans hI))
    · exact Or.inl (S.length_eq_inner.trans hI)
  have cast_ne {n : ℕ} (h : S.cycle.length = n) :
      finCongr h u ≠ finCongr h v := (finCongr h).injective.ne hne
  have cast_adj {n : ℕ} (h : S.cycle.length = n) :
      (finCongr h u = finRotate n (finCongr h v) ∨
        finCongr h v = finRotate n (finCongr h u)) ↔
      (u = finRotate S.cycle.length v ∨ v = finRotate S.cycle.length u) := by
    rw [← finCongr_rotate h v,← finCongr_rotate h u]
    simp only [Equiv.apply_eq_iff_eq]
  rcases hlen with h | h | h
  · have ht := S.four_pair_one_iff h (finCongr h u) (finCongr h v) (cast_ne h)
    simpa only [siteOfLength,Equiv.symm_apply_apply,cast_adj h] using ht
  · have ht := S.five_pair_one_iff h (finCongr h u) (finCongr h v) (cast_ne h)
    simpa only [siteOfLength,Equiv.symm_apply_apply,cast_adj h] using ht
  · have ht := S.six_pair_one_iff_of_check hc h (finCongr h u) (finCongr h v) (cast_ne h)
    simpa only [siteOfLength,Equiv.symm_apply_apply,cast_adj h] using ht

theorem inner_boundary_on_ring_of_check (hc : DiskCovering.N17.Lower.Classification.Kernel6Certificate.check = true) {u v : Fin 17} (he : (u,v) ∈ G.innerBoundary) :
    ∃ i : Fin S.cycle.length,
      s(u,v) = s(S.cycle.vertex i,S.cycle.vertex (finRotate S.cycle.length i)) := by
  obtain ⟨hu,hv⟩ := G.inner_boundary_vertices he
  obtain ⟨i,rfl⟩ := S.all_inner_sites u hu
  obtain ⟨j,rfl⟩ := S.all_inner_sites v hv
  have hij : i ≠ j := by
    intro h
    have hn := (actualDirectedBoundary_simple G.normalized.no_three_collinear
      (innerVoronoiFaces G.centers)).1 _ he
    exact hn (congrArg S.cycle.vertex h)
  have hc := (S.inner_pair_one_iff_of_check hc i j hij).mp (G.inner_boundary_pair_card_one he)
  rcases hc with h | h
  · refine ⟨j,?_⟩
    rw [h]
    exact Sym2.eq_swap
  · exact ⟨i,by rw [h]⟩

/-- The full reduced III boundary is exactly the chosen original directed
cycle, including its orientation.  Extra boundary components are excluded. -/
theorem inner_boundary_eq_cycle_of_check (hc : DiskCovering.N17.Lower.Classification.Kernel6Certificate.check = true) :
    G.innerBoundary = Finset.univ.image (fun i : Fin S.cycle.length =>
      (S.cycle.vertex i,S.cycle.vertex (finRotate S.cycle.length i))) := by
  ext e
  rcases e with ⟨u,v⟩
  constructor
  · intro he
    obtain ⟨i,hi⟩ := S.inner_boundary_on_ring_of_check hc he
    rcases Sym2.eq_iff.mp hi with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,Prod.ext hu.symm hv.symm⟩
    · have hrev : (v,u) ∈ G.innerBoundary := by
        simpa only [hu,hv] using S.cycle.edge_mem i
      exact False.elim ((actualDirectedBoundary_simple G.normalized.no_three_collinear
        (innerVoronoiFaces G.centers)).2 (u,v) he hrev)
  · rintro he
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
    rw [← hi]
    exact S.cycle.edge_mem i

include S in
theorem inner_edge_has_III (u v : Fin 17) (hu : G.InnerSite u) (hv : G.InnerSite v)
    (hadj : (actualLinkSkeleton G.centers).Adj u v) :
    ∃ f : G.Face, f ∈ innerVoronoiFaces G.centers ∧ u ∈ f.val ∧ v ∈ f.val := by
  let e : ActualEdge G.centers := ⟨s(u,v),by simpa only [SimpleGraph.mem_edgeSet] using hadj⟩
  have hei : G.InnerEdge e := by
    have hp := actualEdge_endpoints e
    change s(actualEdgeSrc e,actualEdgeDst e) = s(u,v) at hp
    rcases Sym2.eq_iff.mp hp with ⟨hs,hd⟩ | ⟨hs,hd⟩
    · exact ⟨hs.symm ▸ hu,hd.symm ▸ hv⟩
    · exact ⟨hs.symm ▸ hv,hd.symm ▸ hu⟩
  obtain ⟨f,hf,hef⟩ := S.inner_edge_has_face e hei
  exact ⟨f,hf,((f.linkTriangle_edge u v).mp hef).2⟩

include S in
theorem outer_face_inner_edge_on_boundary (g : G.Face)
    (hg : g ∉ innerVoronoiFaces G.centers) (u v : Fin 17)
    (hu : G.InnerSite u) (hv : G.InnerSite v) (hne : u ≠ v)
    (hug : u ∈ g.val) (hvg : v ∈ g.val) :
    (u,v) ∈ G.innerBoundary ∨ (v,u) ∈ G.innerBoundary := by
  have hadj : (actualLinkSkeleton G.centers).Adj u v := by
    apply g.linkTriangle.adj_of_mem_vertices (actualLinkSkeleton G.centers)
      (g.linkTriangle_valid G.normalized.no_three_collinear) hne
    · simpa only [g.linkTriangle_vertices] using hug
    · simpa only [g.linkTriangle_vertices] using hvg
  obtain ⟨f,hf,huf,hvf⟩ := S.inner_edge_has_III u v hu hv hadj
  have hfg : f ≠ g := by rintro rfl; exact hg hf
  have hfdir := (f.positive_edge_iff_pair (u,v) hne).mpr ⟨huf,hvf⟩
  have hgdir := (g.positive_edge_iff_pair (u,v) hne).mpr ⟨hug,hvg⟩
  rcases hfdir with hfuv | hfvu
  · have hgvu : (v,u) ∈ g.positiveEdges := by
      rcases hgdir with hguv | hgvu
      · exact False.elim (hfg (positive_actual_edge_unique G.normalized.distinct
          G.normalized.no_three_collinear G.normalized.no_four_cocircular
          G.normalized.no_boundary_circumcenter f g (u,v) hfuv hguv))
      · exact hgvu
    left
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_biUnion.mpr ⟨f,hf,hfuv⟩,?_⟩
    rintro hr
    obtain ⟨q,hq,hqvu⟩ := Finset.mem_biUnion.mp hr
    have hqg := positive_actual_edge_unique G.normalized.distinct
      G.normalized.no_three_collinear G.normalized.no_four_cocircular
      G.normalized.no_boundary_circumcenter q g (v,u) hqvu hgvu
    exact hg (by simpa only [hqg] using hq)
  · have hguv : (u,v) ∈ g.positiveEdges := by
      rcases hgdir with hguv | hgvu
      · exact hguv
      · exact False.elim (hfg (positive_actual_edge_unique G.normalized.distinct
          G.normalized.no_three_collinear G.normalized.no_four_cocircular
          G.normalized.no_boundary_circumcenter f g (v,u) hfvu hgvu))
    right
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_biUnion.mpr ⟨f,hf,hfvu⟩,?_⟩
    rintro hr
    obtain ⟨q,hq,hquv⟩ := Finset.mem_biUnion.mp hr
    have hqg := positive_actual_edge_unique G.normalized.distinct
      G.normalized.no_three_collinear G.normalized.no_four_cocircular
      G.normalized.no_boundary_circumcenter q g (u,v) hquv hguv
    exact hg (by simpa only [hqg] using hq)

include S in
theorem outer_face_unique_on_inner_edge (u v : Fin 17)
    (hu : G.InnerSite u) (hv : G.InnerSite v) (hne : u ≠ v)
    (g h : G.Face) (hg : g ∉ innerVoronoiFaces G.centers)
    (hh : h ∉ innerVoronoiFaces G.centers)
    (hug : u ∈ g.val) (hvg : v ∈ g.val) (huh : u ∈ h.val) (hvh : v ∈ h.val) :
    g = h := by
  have he := S.outer_face_inner_edge_on_boundary g hg u v hu hv hne hug hvg
  have unique {a b : Fin 17} (hab : (a,b) ∈ G.innerBoundary)
      (ga : a ∈ g.val) (gb : b ∈ g.val) (ha : a ∈ h.val) (hb : b ∈ h.val) : g = h := by
    have hk := Finset.mem_filter.mp hab
    obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp hk.1
    have hn := (actualDirectedBoundary_simple G.normalized.no_three_collinear
      (innerVoronoiFaces G.centers)).1 _ hab
    have rev (q : G.Face) (hq : q ∉ innerVoronoiFaces G.centers)
        (hqa : a ∈ q.val) (hqb : b ∈ q.val) : (b,a) ∈ q.positiveEdges := by
      rcases (q.positive_edge_iff_pair (a,b) hn).mpr ⟨hqa,hqb⟩ with hp | hp
      · have heq := positive_actual_edge_unique G.normalized.distinct
          G.normalized.no_three_collinear G.normalized.no_four_cocircular
          G.normalized.no_boundary_circumcenter q f (a,b) hp hef
        exact False.elim (hq (heq.symm ▸ hf))
      · exact hp
    exact positive_actual_edge_unique G.normalized.distinct
      G.normalized.no_three_collinear G.normalized.no_four_cocircular
      G.normalized.no_boundary_circumcenter g h (b,a)
      (rev g hg ga gb) (rev h hh ha hb)
  rcases he with he | he
  · exact unique he hug hvg huh hvh
  · exact unique he hvg hug hvh huh

theorem support_owner_outer (i : Fin S.cycle.length) :
    ¬ G.InnerSite (G.boundary.owner (S.support i)) := by
  exact fun hi => hi ((G.boundary.owner_range _).mpr ⟨S.support i,rfl⟩)

theorem supportFace_not_inner (i : Fin S.cycle.length) :
    S.supportFace i ∉ innerVoronoiFaces G.centers := by
  intro hf
  exact S.support_owner_outer i ((G.inner_face_iff _).mp hf _ (S.owner_mem i))

def supportMixed (i : Fin S.cycle.length) : G.MixedFace :=
  ⟨S.supportFace i,
    ⟨S.cycle.vertex i,S.first_mem i,S.vertex_inner i⟩,
    ⟨G.boundary.owner (S.support i),S.owner_mem i,S.support_owner_outer i⟩⟩

/-- Every BII face, with its original witness, is one selected support. -/
theorem outer_face_inner_edge_is_support_of_check (hc : DiskCovering.N17.Lower.Classification.Kernel6Certificate.check = true) (g : G.Face)
    (hg : g ∉ innerVoronoiFaces G.centers) (u v : Fin 17)
    (hu : G.InnerSite u) (hv : G.InnerSite v) (hne : u ≠ v)
    (hug : u ∈ g.val) (hvg : v ∈ g.val) :
    ∃ i : Fin S.cycle.length, g = S.supportFace i ∧
      s(u,v) = s(S.cycle.vertex i,S.cycle.vertex (finRotate S.cycle.length i)) := by
  have he := S.outer_face_inner_edge_on_boundary g hg u v hu hv hne hug hvg
  have hr : ∃ i : Fin S.cycle.length,
      s(u,v) = s(S.cycle.vertex i,S.cycle.vertex (finRotate S.cycle.length i)) := by
    rcases he with he | he
    · exact S.inner_boundary_on_ring_of_check hc he
    · obtain ⟨i,hi⟩ := S.inner_boundary_on_ring_of_check hc he
      exact ⟨i,Sym2.eq_swap.trans hi⟩
  obtain ⟨i,hi⟩ := hr
  have hs : u ∈ (S.supportFace i).val ∧ v ∈ (S.supportFace i).val := by
    rcases Sym2.eq_iff.mp hi with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact ⟨ha.symm ▸ S.first_mem i,hb.symm ▸ S.second_mem i⟩
    · exact ⟨ha.symm ▸ S.second_mem i,hb.symm ▸ S.first_mem i⟩
  exact ⟨i,S.outer_face_unique_on_inner_edge u v hu hv hne g (S.supportFace i)
    hg (S.supportFace_not_inner i) hug hvg hs.1 hs.2,hi⟩

end SupportedCycle
end
end DiskCovering.N17.Lower.Classification
