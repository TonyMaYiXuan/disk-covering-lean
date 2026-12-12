module

public import DiskCovering.N16.Lower.Classification.TwoCoreInnerFanPivot
public import DiskCovering.N16.Lower.Classification.TwoCoreBoundaryBinding
public import DiskCovering.N16.Lower.Classification.ActualSidePropagation
public import DiskCovering.N16.Lower.Classification.ActualChordCycles

@[expose] public section

/-! Actual inner edges have actual III faces.  A closed chain supported on
inner sites has no filled face meeting a boundary owner: coefficients agree
along its real link and vanish on an actual boundary edge. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.N16.Root

open DiskCovering Root DiskCovering.N16.Lower.Classification.Model
open Geometry.FiniteComplex.FiniteCycleFilling
open scoped BigOperators Classical

noncomputable section

/-- An inner-supported F₂ filling has zero coefficient on every actual face
touching a boundary owner.  This uses the real link, including BII, BBI and
BBB faces, rather than only the abstract core fan. -/
theorem twoCore_inner_chain_filling_only_inner
    (ρ : ℝ) (s : TwoCoreInput ρ)
    (cycle : ActualEdge s.centers → ZMod 2)
    (coeff : VoronoiFace s.centers → ZMod 2)
    (hfill : (∑ f, coeff f • actualEdgeFaceBoundary f) = cycle)
    (hII : ∀ (e : ActualEdge s.centers) (v : Fin 16),
      v ∈ e.val → v.val < s.B → cycle e = 0) :
    ∀ f, f ∉ innerVoronoiFaces s.centers → coeff f = 0 := by
  classical
  obtain ⟨model⟩ := twoCore_has_boundary_owner_walk ρ s
  have hzeroAt (v : Fin 16) (hv : v.val < s.B) :
      ∀ f : VoronoiFace s.centers, v ∈ f.val → coeff f = 0 := by
    let i : Fin s.B := ⟨v.val,hv⟩
    let a : Fin 16 := twoCoreBoundaryOwner ρ s (finRotate s.B i)
    have howner : twoCoreBoundaryOwner ρ s i = v := Fin.ext rfl
    have hadj : (actualLinkSkeleton s.centers).Adj v a := by
      simpa [a,howner] using twoCoreBoundary_step ρ s i
    let e : ActualEdge s.centers :=
      ⟨s(v,a), by simpa only [SimpleGraph.mem_edgeSet] using hadj⟩
    have hb : e.val.toFinset ∈ model.boundaryEdges := by
      simpa [e,a,howner,Sym2.toFinset_mk_eq] using twoCoreBoundary_step_mem ρ s model i
    have hone : (Finset.univ.filter (fun f : VoronoiFace s.centers =>
        e.val ∈ f.linkTriangle.edges)).card = 1 := by
      simpa [hb] using model.actualEdge_face_count s.general_position.no_three
        s.general_position.no_four s.general_position.no_boundary_triple e
    obtain ⟨q,hvq,haq⟩ := model.actualLink_edge_has_face s.general_position.no_three
      s.general_position.no_four s.general_position.no_boundary_triple v a hadj
    have hvq' : v ∈ q.val := by simpa only [q.linkTriangle_vertices] using hvq
    have haq' : a ∈ q.val := by simpa only [q.linkTriangle_vertices] using haq
    have hqe : e.val ∈ q.linkTriangle.edges :=
      (q.linkTriangle_edge v a).mpr ⟨hadj.ne,hvq',haq'⟩
    have hqzero : coeff q = 0 := by
      rw [actualFace_coeff_on_oneface_edge coeff cycle hfill e hone q hqe]
      apply hII e v
      · simp [e]
      · exact hv
    have hsame : ∀ f g : VoronoiFace s.centers,
        v ∈ f.val → v ∈ g.val → coeff f = coeff g := by
      apply model.actualFace_labels_at_vertex s.general_position.no_three
        s.general_position.no_four s.general_position.no_boundary_triple coeff v
      intro x f g hax hvf hxf hvg hxg
      let d : ActualEdge s.centers :=
        ⟨s(v,x), by simpa only [SimpleGraph.mem_edgeSet] using hax⟩
      have hfe : d.val ∈ f.linkTriangle.edges :=
        (f.linkTriangle_edge v x).mpr ⟨hax.ne,hvf,hxf⟩
      have hge : d.val ∈ g.linkTriangle.edges :=
        (g.linkTriangle_edge v x).mpr ⟨hax.ne,hvg,hxg⟩
      have hcount := model.actualEdge_face_count s.general_position.no_three
        s.general_position.no_four s.general_position.no_boundary_triple d
      by_cases hboundary : d.val.toFinset ∈ model.boundaryEdges
      · have hc : (Finset.univ.filter (fun f : VoronoiFace s.centers =>
            d.val ∈ f.linkTriangle.edges)).card = 1 := by simpa [hboundary] using hcount
        obtain ⟨t,ht,hu⟩ := Finset.card_eq_one_iff_existsUnique.mp hc
        have hf : f ∈ Finset.univ.filter (fun f : VoronoiFace s.centers =>
            d.val ∈ f.linkTriangle.edges) := by simp [hfe]
        have hg : g ∈ Finset.univ.filter (fun f : VoronoiFace s.centers =>
            d.val ∈ f.linkTriangle.edges) := by simp [hge]
        exact congrArg coeff ((hu f hf).trans (hu g hg).symm)
      · have hc : (Finset.univ.filter (fun f : VoronoiFace s.centers =>
            d.val ∈ f.linkTriangle.edges)).card = 2 := by simpa [hboundary] using hcount
        have hz : cycle d = 0 := hII d v (by simp [d]) hv
        exact actualFace_coeff_agree_on_twoface_edge coeff cycle hfill d hc hz f g hfe hge
    intro f hvf
    exact (hsame f q hvf hvq').trans hqzero
  intro f hf
  by_contra hz
  apply hf
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  intro v hv hcontact
  exact hz (hzeroAt v ((s.boundary_owners v).mp hcontact) f hv)

/-- Every real edge joining two inner sites is incident with a genuine III
face of the same input.  No extra internal edge lies outside the core fan. -/
theorem twoCore_inner_edge_has_III (ρ : ℝ) (s : TwoCoreInput ρ)
    (u v : Fin 16) (hu : s.B ≤ u.val) (hv : s.B ≤ v.val)
    (hadj : (actualLinkSkeleton s.centers).Adj u v) :
    ∃ f : VoronoiFace s.centers, f ∈ innerVoronoiFaces s.centers ∧
      u ∈ f.val ∧ v ∈ f.val := by
  classical
  have hn45 : s.I = 4 ∨ s.I = 5 := by rcases s.counts with h | h <;> omega
  have hni (x : Fin 16) (hx : s.B ≤ x.val) :
      ¬ ∃ q, sqNorm q = 1 ∧ VoronoiCell s.centers x q := by
    intro h
    have := (s.boundary_owners x).mp h
    omega
  obtain ⟨iu,hiu⟩ := twoCoreInnerSite_covers ρ s s.I rfl u (hni u hu)
  obtain ⟨iv,hiv⟩ := twoCoreInnerSite_covers ρ s s.I rfl v (hni v hv)
  let pivot : Fin 16 := twoCoreInnerSite ρ s s.I rfl ⟨0,s.inner_pos⟩
  have hp : s.B ≤ pivot.val := (s.inner_order ⟨0,s.inner_pos⟩).property
  obtain ⟨fu,hfu,hup⟩ := twoCore_inner_fan_covers ρ s s.I rfl hn45 iu
  obtain ⟨fv,hfv,hvp⟩ := twoCore_inner_fan_covers ρ s s.I rfl hn45 iv
  have huf : u ∈ fu.val := by simpa [hiu] using hup
  have hvf : v ∈ fv.val := by simpa [hiv] using hvp
  have hpfu : pivot ∈ fu.val := twoCore_inner_fan_pivot ρ s s.I rfl s.inner_pos fu hfu
  have hpfv : pivot ∈ fv.val := twoCore_inner_fan_pivot ρ s s.I rfl s.inner_pos fv hfv
  by_cases hup' : u = pivot
  · exact ⟨fv,hfv,by simpa [hup'] using hpfv,hvf⟩
  by_cases hvp' : v = pivot
  · exact ⟨fu,hfu,huf,by simpa [hvp'] using hpfu⟩
  have hupAdj : (actualLinkSkeleton s.centers).Adj u pivot := by
    apply fu.linkTriangle.adj_of_mem_vertices (actualLinkSkeleton s.centers)
      (fu.linkTriangle_valid s.general_position.no_three) hup'
    · simpa only [fu.linkTriangle_vertices] using huf
    · simpa only [fu.linkTriangle_vertices] using hpfu
  have hpvAdj : (actualLinkSkeleton s.centers).Adj pivot v := by
    apply fv.linkTriangle.adj_of_mem_vertices (actualLinkSkeleton s.centers)
      (fv.linkTriangle_valid s.general_position.no_three) (Ne.symm hvp')
    · simpa only [fv.linkTriangle_vertices] using hpfv
    · simpa only [fv.linkTriangle_vertices] using hvf
  by_contra hnone
  let e1 : ActualEdge s.centers :=
    ⟨s(u,pivot), by simpa only [SimpleGraph.mem_edgeSet] using hupAdj⟩
  let e2 : ActualEdge s.centers :=
    ⟨s(pivot,v), by simpa only [SimpleGraph.mem_edgeSet] using hpvAdj⟩
  let e3 : ActualEdge s.centers :=
    ⟨s(v,u), by simpa only [SimpleGraph.mem_edgeSet] using hadj.symm⟩
  let walk : (actualLinkSkeleton s.centers).Walk u u :=
    .cons hupAdj (.cons hpvAdj (.cons hadj.symm .nil))
  let chain : ActualEdge s.centers → ZMod 2 := Pi.single e1 1 + Pi.single e2 1 + Pi.single e3 1
  have hnil : actualWalkChain (.nil : (actualLinkSkeleton s.centers).Walk u u) = 0 := by
    funext e
    simp [actualWalkChain]
  have hchain : actualWalkChain walk = chain := by
    simp only [walk, actualWalkChain_cons, hnil, add_zero]
    simp [chain,e1,e2,e3,add_assoc]
  have hc : (incidence (@actualEdgeSrc 16 s.centers) (@actualEdgeDst 16 s.centers)).mulVecLin
      chain = 0 := by rw [←hchain]; exact actualClosedWalkChain walk
  have hII : ∀ (e : ActualEdge s.centers) (x : Fin 16),
      x ∈ e.val → x.val < s.B → chain e = 0 := by
    intro e x hx hxB
    have h1 : e ≠ e1 := by
      intro he
      have h : x = u ∨ x = pivot := by simpa [he,e1,Sym2.mem_iff] using hx
      rcases h with rfl | rfl <;> omega
    have h2 : e ≠ e2 := by
      intro he
      have h : x = pivot ∨ x = v := by simpa [he,e2,Sym2.mem_iff] using hx
      rcases h with rfl | rfl <;> omega
    have h3 : e ≠ e3 := by
      intro he
      have h : x = v ∨ x = u := by simpa [he,e3,Sym2.mem_iff] using hx
      rcases h with rfl | rfl <;> omega
    simp [chain,h1,h2,h3]
  have he13 : e1 ≠ e3 := by
    intro he
    have hs : s(u,pivot) = s(v,u) := congrArg Subtype.val he
    rcases Sym2.eq_iff.mp hs with ⟨h,_⟩ | ⟨_,h⟩
    · exact hadj.ne h
    · exact hvp' h.symm
  have he23 : e2 ≠ e3 := by
    intro he
    have hs : s(pivot,v) = s(v,u) := congrArg Subtype.val he
    rcases Sym2.eq_iff.mp hs with ⟨h,_⟩ | ⟨h,_⟩
    · exact hvp' h.symm
    · exact hup' h.symm
  have heval : chain e3 = 1 := by
    simp [chain,Ne.symm he13,Ne.symm he23]
  obtain ⟨model⟩ := twoCore_has_boundary_owner_walk ρ s
  obtain ⟨coeff,hfill,_⟩ := model.actualCycle_existsUnique_filling
    s.general_position.no_three s.general_position.no_four
    s.general_position.no_boundary_triple chain hc
  have hcoeff := twoCore_inner_chain_filling_only_inner ρ s chain coeff hfill hII
  have hsum := actualFace_coeff_sum_at_edge coeff chain hfill e3
  have hz : (∑ f ∈ Finset.univ.filter (fun f : VoronoiFace s.centers =>
      e3.val ∈ f.linkTriangle.edges), coeff f) = 0 := by
    apply Finset.sum_eq_zero
    intro f hf
    by_cases hfinner : f ∈ innerVoronoiFaces s.centers
    · have he := (Finset.mem_filter.mp hf).2
      have hends : v ∈ f.val ∧ u ∈ f.val := by
        have h := (f.linkTriangle_edge v u).mp he
        exact ⟨h.2.1,h.2.2⟩
      exact False.elim (hnone ⟨f,hfinner,hends.2,hends.1⟩)
    · exact hcoeff f hfinner
  rw [hz,heval] at hsum
  norm_num at hsum

end
end DiskCovering.N16.Lower.Classification
