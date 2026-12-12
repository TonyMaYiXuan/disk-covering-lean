module

public import DiskCovering.N17.Lower.Classification.Winding
public import DiskCovering.Geometry.UnitDiskVoronoi.FiniteComplex
public import DiskCovering.Geometry.UnitDiskVoronoi.FiniteFilling

@[expose] public section

/-! The complete real Voronoi complex has connected real face and vertex
links.  The generic finite-link split argument consumes the actual
one/two-face counts, actual boundary cycle, free edges, and Euler identity.
-/

namespace DiskCovering.N17.Lower.Classification.PreparedCover
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular PerturbationCurve)

open Geometry.UnitDiskVoronoi
open Geometry.FiniteComplex.FiniteLinkEuler
open scoped BigOperators Classical

noncomputable section

variable {ρ : ℝ}

def boundaryEdges (G : PreparedCover ρ) : Finset (Finset (Fin 17)) :=
  Finset.univ.image (fun i : Fin G.boundary.count =>
    {G.boundary.owner i, G.boundary.owner (G.next i)})

theorem boundary_step_adj (G : PreparedCover ρ) (i : Fin G.boundary.count) :
    (actualLinkSkeleton G.centers).Adj (G.boundary.owner i)
      (G.boundary.owner (G.next i)) :=
  ⟨G.adjacent_owners_ne i, G.anchor i, G.anchor_left_cell i, G.anchor_right_cell i⟩

theorem pair_mem_boundaryEdges (G : PreparedCover ρ) {i j : Fin 17} (hij : i ≠ j) :
    ({i, j} : Finset (Fin 17)) ∈ G.boundaryEdges ↔ G.BoundaryPair i j := by
  rw [G.boundaryPair_iff_neighbors hij]
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
    have hs : s(G.boundary.owner k, G.boundary.owner (G.next k)) = s(i,j) := by
      apply sym2SiteSet_injective
      simpa only [Sym2.toFinset_mk_eq] using hk
    refine ⟨k, ?_⟩
    rcases Sym2.eq_iff.mp hs with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact Or.inl ⟨ha.symm,hb.symm⟩
    · exact Or.inr ⟨ha.symm,hb.symm⟩
  · rintro ⟨k, h | h⟩
    · rcases h with ⟨rfl,rfl⟩
      exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩
    · rcases h with ⟨rfl,rfl⟩
      exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,by ext; simp [or_comm]⟩

theorem actualLink_edge_has_face
    (G : PreparedCover ρ)
    (_hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (G.centers i) (G.centers j) (G.centers k) ≠ 0)
    (_hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (G.centers i) (G.centers j) (G.centers k) (G.centers l))
    (_hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (G.centers i) (G.centers j) (G.centers k))
    (i j : Fin 17) (hadj : (actualLinkSkeleton G.centers).Adj i j) :
    ∃ f : G.Face, i ∈ f.linkTriangle.vertices ∧ j ∈ f.linkTriangle.vertices := by
  obtain ⟨f, hi,hj⟩ := G.adjacent_pair_face_exists hadj
  exact ⟨f,by simpa only [f.linkTriangle_vertices] using hi,
    by simpa only [f.linkTriangle_vertices] using hj⟩

theorem actualLink_pair_incidence
    (G : PreparedCover ρ)
    (_hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (G.centers i) (G.centers j) (G.centers k) ≠ 0)
    (_hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (G.centers i) (G.centers j) (G.centers k) (G.centers l))
    (_hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (G.centers i) (G.centers j) (G.centers k))
    (i j : Fin 17) (hadj : (actualLinkSkeleton G.centers).Adj i j) :
    (Finset.univ.filter (fun f : G.Face => s(i,j) ∈ f.linkTriangle.edges)).card =
      if ({i,j} : Finset (Fin 17)) ∈ G.boundaryEdges then 1 else 2 := by
  rw [actualLink_pair_faces_card G.centers i j hadj.1]
  by_cases hb : ({i,j} : Finset (Fin 17)) ∈ G.boundaryEdges
  · simp only [hb,ite_true]
    exact G.boundary_pair_card_one hadj.1 ((G.pair_mem_boundaryEdges hadj.1).mp hb)
  · simp only [hb,ite_false]
    exact G.nonboundary_pair_card_two hadj (fun h => hb ((G.pair_mem_boundaryEdges hadj.1).mpr h))

theorem actualLink_euler (G : PreparedCover ρ)
    (_hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (G.centers i) (G.centers j) (G.centers k) (G.centers l)) :
    Fintype.card (Fin 17) + Fintype.card G.Face =
      Nat.card (actualLinkSkeleton G.centers).edgeSet + 1 := by
  have h := G.euler
  rw [actualLink_skeleton_edge_card, actualLink_face_card]
  simp only [Fintype.card_fin]
  omega

/-- At a real boundary owner, the only boundary edges are its two adjacent
edges in the original cyclic owner order. -/
theorem actualLink_boundary_edges_at_owner
    {ρ : ℝ} (G : PreparedCover ρ)
    (i : Fin G.boundary.count) (e : Sym2 (Fin 17)) :
    (e.toFinset ∈ G.boundaryEdges ∧ G.boundary.owner i ∈ e) ↔
      e = s(G.boundary.owner i,
        G.boundary.owner (G.next i)) ∨
      e = s(G.boundary.owner
        ((finRotate G.boundary.count).symm i), G.boundary.owner i) := by
  classical
  let n := G.boundary.count
  let owner := G.boundary.owner
  let prev := (finRotate n).symm i
  have hnext (j : Fin n) : G.next j = finRotate n j := by
    exact G.next_eq_finRotate j
  have hprev : G.next prev = i := by
    rw [hnext]
    exact (finRotate n).apply_symm_apply i
  constructor
  · rintro ⟨hedge, hmem⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hedge
    have hej : e = s(owner j, owner (G.next j)) := by
      apply sym2SiteSet_injective
      simpa [Sym2.toFinset_mk_eq, owner] using hj.symm
    subst e
    rcases (Sym2.mem_iff.mp hmem) with h | h
    · have hji : j = i := G.boundary.owner_injective h.symm
      subst j
      exact Or.inl rfl
    · have hni : G.next j = i := G.boundary.owner_injective h.symm
      have hjprev : j = prev := by
        calc
          j = (finRotate n).symm (finRotate n j) := ((finRotate n).symm_apply_apply j).symm
          _ = prev := by rw [← hnext j, hni]
      subst j
      exact Or.inr (by rw [hprev])
  · rintro (h | h)
    · subst e
      constructor
      · apply Finset.mem_image.mpr
        exact ⟨i, Finset.mem_univ _, by simp [Sym2.toFinset_mk_eq]⟩
      · simp
    · subst e
      constructor
      · apply Finset.mem_image.mpr
        refine ⟨prev, Finset.mem_univ _, ?_⟩
        rw [Sym2.toFinset_mk_eq]
        change ({owner prev, owner (G.next prev)} : Finset (Fin 17)) =
          {owner prev, owner i}
        rw [hprev]
      · simp

/-- The two actual faces on the boundary edges adjacent to one boundary
owner are connected through faces at that same owner. -/
theorem actualLink_boundary_faces_reachable
    {ρ : ℝ} (G : PreparedCover ρ)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (G.centers i) (G.centers j) (G.centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (G.centers i) (G.centers j) (G.centers k) (G.centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (G.centers i) (G.centers j) (G.centers k))
    (i : Fin G.boundary.count) (f g : VoronoiFace G.centers)
    (hf : s(G.boundary.owner
      ((finRotate G.boundary.count).symm i),
      G.boundary.owner i) ∈ f.linkTriangle.edges)
    (hg : s(G.boundary.owner i,
      G.boundary.owner (G.next i)) ∈ g.linkTriangle.edges) :
    (Geometry.FiniteComplex.FiniteLinkGraph.faceGraph
      (fun f : VoronoiFace G.centers => fun e => e ∈ f.linkTriangle.edges)).Reachable f g := by
  classical
  let n := G.boundary.count
  let owner := G.boundary.owner
  let prev := (finRotate n).symm i
  let e₀ : Sym2 (Fin 17) := s(owner prev, owner i)
  let e₁ : Sym2 (Fin 17) := s(owner i, owner (G.next i))
  let near : Sym2 (Fin 17) → Prop := fun e => owner i ∈ e
  let inc : VoronoiFace G.centers → Sym2 (Fin 17) → Prop :=
    fun h e => e ∈ h.linkTriangle.edges
  have hcount (e : Sym2 (Fin 17)) (he : ∃ h, inc h e) :
      (Finset.univ.filter (fun h : VoronoiFace G.centers => inc h e)).card =
        if e.toFinset ∈ G.boundaryEdges then 1 else 2 := by
    obtain ⟨x,y⟩ := e
    obtain ⟨h, hh⟩ := he
    have hed : s(x,y) ∈ (actualLinkSkeleton G.centers).edgeSet :=
      (h.linkTriangle.valid_iff_edges_subset (actualLinkSkeleton G.centers)).mp
        (h.linkTriangle_valid hnoThree) s(x,y) hh
    have hadj : (actualLinkSkeleton G.centers).Adj x y := by
      simpa only [SimpleGraph.mem_edgeSet] using hed
    simpa [inc, Sym2.toFinset_mk_eq] using
      G.actualLink_pair_incidence hnoThree hnoFour hnoBoundary x y hadj
  have hboundaryCount (e : Sym2 (Fin 17)) (he : e.toFinset ∈ G.boundaryEdges) :
      (Finset.univ.filter (fun h : VoronoiFace G.centers => inc h e)).card = 1 := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp he
    have hej : e = s(owner j, owner (G.next j)) := by
      apply sym2SiteSet_injective
      simpa [Sym2.toFinset_mk_eq, owner] using hj.symm
    subst e
    have hadj : (actualLinkSkeleton G.centers).Adj (owner j)
        (owner (G.next j)) := G.boundary_step_adj j
    have hpair : ({owner j, owner (G.next j)} : Finset (Fin 17)) ∈
        G.boundaryEdges := by
      apply Finset.mem_image.mpr
      exact ⟨j, Finset.mem_univ _, rfl⟩
    simpa [inc, hpair] using
      G.actualLink_pair_incidence hnoThree hnoFour hnoBoundary _ _ hadj
  have hboundary (e : Sym2 (Fin 17)) (he : near e) :
      ((Finset.univ.filter (fun h : VoronoiFace G.centers => inc h e)).card = 1 ↔
        e = e₀ ∨ e = e₁) := by
    constructor
    · intro hcard
      have hfound : ∃ h, inc h e := by
        have hpos : 0 < (Finset.univ.filter (fun h : VoronoiFace G.centers => inc h e)).card := by omega
        obtain ⟨h, hh⟩ := Finset.card_pos.mp hpos
        exact ⟨h, (Finset.mem_filter.mp hh).2⟩
      have hbound : e.toFinset ∈ G.boundaryEdges := by
        by_contra hb
        have h := hcount e hfound
        simp only [hb, ite_false] at h
        omega
      have h := (G.actualLink_boundary_edges_at_owner i e).mp ⟨hbound, he⟩
      rcases h with h | h
      · exact Or.inr (by simpa [e₀, e₁, prev, n, owner] using h)
      · exact Or.inl (by simpa [e₀, e₁, prev, n, owner] using h)
    · intro heq
      have howner : e = e₁ ∨ e = e₀ := by tauto
      have hbound := (G.actualLink_boundary_edges_at_owner i e).mpr (by
        simpa [e₀, e₁, prev, n, owner] using howner)
      exact hboundaryCount e hbound.1
  have hlocal := Geometry.FiniteComplex.FiniteLinkIncidence.two_boundary_faces_reachable near inc e₀ e₁ f g
    (by simp [near,e₀]) (by simp [near,e₁]) hf hg
    (fun h => h.local_edge_card (owner i))
    (by
      intro e he hfound
      have hh := hcount e hfound
      by_cases hb : e.toFinset ∈ G.boundaryEdges
      · exact Or.inl (by simpa [hb] using hh)
      · exact Or.inr (by simpa [hb] using hh))
    hboundary
    (actualLink_unique_face_of_two_edges hnoThree)
  have hle : Geometry.FiniteComplex.FiniteLinkIncidence.localFaceGraph near inc ≤
      Geometry.FiniteComplex.FiniteLinkGraph.faceGraph inc := by
    intro a b hab
    obtain ⟨hne,e,_,ha,hb⟩ := hab
    exact ⟨hne,e,ha,hb⟩
  exact hlocal.mono hle

/-- Every original owner-cycle edge has exactly one actual face. -/
theorem actualLink_boundary_face_unique
    {ρ : ℝ} (G : PreparedCover ρ)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (G.centers i) (G.centers j) (G.centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (G.centers i) (G.centers j) (G.centers k) (G.centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (G.centers i) (G.centers j) (G.centers k))
    (i : Fin G.boundary.count) :
    ∃! f : VoronoiFace G.centers,
      s(G.boundary.owner i,
        G.boundary.owner (G.next i)) ∈ f.linkTriangle.edges := by
  classical
  let a := G.boundary.owner i
  let b := G.boundary.owner (G.next i)
  have hadj : (actualLinkSkeleton G.centers).Adj a b := G.boundary_step_adj i
  have hbound : ({a,b} : Finset (Fin 17)) ∈ G.boundaryEdges := by
    apply Finset.mem_image.mpr
    exact ⟨i, Finset.mem_univ _, rfl⟩
  have hcount := G.actualLink_pair_incidence hnoThree hnoFour hnoBoundary a b hadj
  simp only [hbound, ite_true] at hcount
  simpa using Finset.card_eq_one_iff_existsUnique.mp hcount

noncomputable def actualLink_boundaryFace
    {ρ : ℝ} (G : PreparedCover ρ)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (G.centers i) (G.centers j) (G.centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (G.centers i) (G.centers j) (G.centers k) (G.centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (G.centers i) (G.centers j) (G.centers k))
    (i : Fin G.boundary.count) : VoronoiFace G.centers :=
  Classical.choose (G.actualLink_boundary_face_unique hnoThree hnoFour hnoBoundary i)

theorem actualLink_boundaryFace_incident
    {ρ : ℝ} (G : PreparedCover ρ)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (G.centers i) (G.centers j) (G.centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (G.centers i) (G.centers j) (G.centers k) (G.centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (G.centers i) (G.centers j) (G.centers k))
    (i : Fin G.boundary.count) :
    s(G.boundary.owner i,
      G.boundary.owner (G.next i)) ∈
        (G.actualLink_boundaryFace hnoThree hnoFour hnoBoundary i).linkTriangle.edges :=
  (Classical.choose_spec (G.actualLink_boundary_face_unique hnoThree hnoFour hnoBoundary i)).1

/-- All real faces are connected by shared real edges.  First the boundary
faces connect through each boundary owner, then free-edge elimination rules
out any remaining face component without a boundary edge. -/
theorem actualLink_faces_connected
    {ρ : ℝ} (G : PreparedCover ρ)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (G.centers i) (G.centers j) (G.centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (G.centers i) (G.centers j) (G.centers k) (G.centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (G.centers i) (G.centers j) (G.centers k)) :
    (Geometry.FiniteComplex.FiniteLinkGraph.faceGraph
      (fun f : VoronoiFace G.centers => fun e => e ∈ f.linkTriangle.edges)).Connected := by
  classical
  let n := G.boundary.count
  let owner := G.boundary.owner
  let face := G.actualLink_boundaryFace hnoThree hnoFour hnoBoundary
  let H := Geometry.FiniteComplex.FiniteLinkGraph.faceGraph
    (fun f : VoronoiFace G.centers => fun e => e ∈ f.linkTriangle.edges)
  let zero : Fin n := ⟨0, G.boundary.count_pos⟩
  have hnext (i : Fin n) : G.next i = finRotate n i := by
    exact G.next_eq_finRotate i
  have hstep (i : Fin n) : H.Reachable (face i) (face (finRotate n i)) := by
    let j := finRotate n i
    have hprev : (finRotate n).symm j = i := (finRotate n).symm_apply_apply i
    have hfirst := G.actualLink_boundaryFace_incident hnoThree hnoFour hnoBoundary i
    have hsecond := G.actualLink_boundaryFace_incident hnoThree hnoFour hnoBoundary j
    apply G.actualLink_boundary_faces_reachable hnoThree hnoFour hnoBoundary j (face i) (face j)
    · change s(owner ((finRotate n).symm j), owner j) ∈ (face i).linkTriangle.edges
      rw [hprev]
      change s(owner i, owner (finRotate n i)) ∈ (face i).linkTriangle.edges
      rw [← hnext i]
      exact hfirst
    · exact hsecond
  have hseq : ∀ k : ℕ, H.Reachable (face zero) (face ((finRotate n)^[k] zero)) := by
    intro k
    induction k with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ k ih =>
        simpa only [Function.iterate_succ_apply'] using
          ih.trans (hstep ((finRotate n)^[k] zero))
  have hreach (i : Fin n) : H.Reachable (face zero) (face i) := by
    have hi : (finRotate n)^[i.val] zero = i := by
      apply Fin.ext
      rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val]
      simp [zero, Nat.mod_eq_of_lt i.isLt]
    simpa only [hi] using hseq i.val
  apply Geometry.FiniteComplex.FiniteLinkGraph.faceGraph_connected_of_free_edges
    (fun f : VoronoiFace G.centers => fun e => e ∈ f.linkTriangle.edges) (face zero)
  · exact actualLink_faces_free G.normalized.distinct hnoThree hnoFour hnoBoundary
  · intro e f hcount hfe
    have hed : e ∈ (actualLinkSkeleton G.centers).edgeSet :=
      (f.linkTriangle.valid_iff_edges_subset (actualLinkSkeleton G.centers)).mp
        (f.linkTriangle_valid hnoThree) e hfe
    obtain ⟨x,y⟩ := e
    have hadj : (actualLinkSkeleton G.centers).Adj x y := by
      simpa only [SimpleGraph.mem_edgeSet] using hed
    have hformula := G.actualLink_pair_incidence hnoThree hnoFour hnoBoundary x y hadj
    have hbound : ({x,y} : Finset (Fin 17)) ∈ G.boundaryEdges := by
      by_contra hb
      have hcount' : (Finset.univ.filter (fun g : VoronoiFace G.centers =>
          s(x,y) ∈ g.linkTriangle.edges)).card = 1 := hcount
      have htwo : (Finset.univ.filter (fun g : VoronoiFace G.centers =>
          s(x,y) ∈ g.linkTriangle.edges)).card = 2 := by
        simpa only [hb, ite_false] using hformula
      have hfalse : (1 : ℕ) = 2 := hcount'.symm.trans htwo
      omega
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hbound
    have heq : s(x,y) = s(owner i, owner (G.next i)) := by
      apply sym2SiteSet_injective
      simpa [Sym2.toFinset_mk_eq, owner] using hi.symm
    have hfe' : s(owner i, owner (G.next i)) ∈ f.linkTriangle.edges := by
      simpa [← heq] using hfe
    have huniq := (Classical.choose_spec
      (G.actualLink_boundary_face_unique hnoThree hnoFour hnoBoundary i)).2
    have hsame : f = face i := huniq f hfe'
    rw [hsame]
    exact hreach i

/-- Every actual site belongs to a real face once there are at least two
sites.  Connectivity supplies an actual neighboring site, and the
previous theorem supplies their common actual face. -/
theorem actualLink_vertex_has_face
    {ρ : ℝ} (G : PreparedCover ρ) (hm : 2 ≤ 17)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (G.centers i) (G.centers j) (G.centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (G.centers i) (G.centers j) (G.centers k) (G.centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (G.centers i) (G.centers j) (G.centers k))
    (i : Fin 17) : ∃ f : VoronoiFace G.centers, i ∈ f.linkTriangle.vertices := by
  have : NeZero 17 := ⟨(lt_of_lt_of_le (by decide : 0 < 2) hm).ne'⟩
  have : Nontrivial (Fin 17) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by
    intro h
    have hval := congrArg Fin.val h
    change (0 : ℕ) = 1 at hval
    omega⟩
  have hconnected : (actualLinkSkeleton G.centers).Preconnected := by
    intro a b
    rw [SimpleGraph.reachable_iff_reflTransGen]
    exact voronoiDualGraph_reachable G.centers G.centers_in_disk a b
  obtain ⟨j, hij⟩ := hconnected.exists_adj_of_nontrivial i
  obtain ⟨f, hi, _⟩ := G.actualLink_edge_has_face hnoThree hnoFour hnoBoundary i j hij
  exact ⟨f, hi⟩


/-- Once the genuine actual face adjacency graph is connected, the generic
split argument gives the link connectivity of every actual site. -/
theorem actualLink_connected_of_faceGraph
    {ρ : ℝ} (G : PreparedCover ρ)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (G.centers i) (G.centers j) (G.centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (G.centers i) (G.centers j) (G.centers k) (G.centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (G.centers i) (G.centers j) (G.centers k))
    (hfaces : (Geometry.FiniteComplex.FiniteLinkGraph.faceGraph
      (fun f : VoronoiFace G.centers => fun e => e ∈ f.linkTriangle.edges)).Connected)
    (v : Fin 17) :
    ∀ a b, (actualLinkSkeleton G.centers).Adj v a → (actualLinkSkeleton G.centers).Adj v b →
      (triangleLinkGraph (fun f : VoronoiFace G.centers => f.linkTriangle) v).Reachable a b := by
  classical
  have hB : G.boundary.count ≤ 17 := by
    simpa using Fintype.card_le_of_injective G.boundary.owner
      G.boundary.owner_injective
  have hm : 2 ≤ 17 := by
    have h := G.boundary_count_ge_eleven
    omega
  apply actual_neighbor_link_connected (fun f : VoronoiFace G.centers => f.linkTriangle)
    (actualLinkSkeleton G.centers) v
  · exact fun f => f.linkTriangle_valid hnoThree
  · exact fun x => G.actualLink_vertex_has_face hm hnoThree hnoFour hnoBoundary x
  · exact fun x y h => G.actualLink_edge_has_face hnoThree hnoFour hnoBoundary x y h
  · exact actualLink_faces_free G.normalized.distinct hnoThree hnoFour hnoBoundary
  · exact hfaces
  · exact G.actualLink_euler hnoFour

/-- Each actual site's Voronoi-neighbor link is connected. -/
theorem actualLink_connected
    {ρ : ℝ} (G : PreparedCover ρ)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (G.centers i) (G.centers j) (G.centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (G.centers i) (G.centers j) (G.centers k) (G.centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (G.centers i) (G.centers j) (G.centers k))
    (v : Fin 17) :
    ∀ a b, (actualLinkSkeleton G.centers).Adj v a → (actualLinkSkeleton G.centers).Adj v b →
      (triangleLinkGraph (fun f : VoronoiFace G.centers => f.linkTriangle) v).Reachable a b :=
  G.actualLink_connected_of_faceGraph hnoThree hnoFour hnoBoundary
    (G.actualLink_faces_connected hnoThree hnoFour hnoBoundary) v

/-- The actual, fully instantiated local-link connectivity theorem. -/
theorem neighbor_link_connected (G : PreparedCover ρ) (v a b : Fin 17)
    (ha : VoronoiAdjacent G.centers v a) (hb : VoronoiAdjacent G.centers v b) :
    (triangleLinkGraph (fun f : G.Face => f.linkTriangle) v).Reachable a b :=
  G.actualLink_connected G.normalized.no_three_collinear G.normalized.no_four_cocircular
    G.normalized.no_boundary_circumcenter v a b ha hb

/-- All original even chains have unique original-face fillings. -/
theorem cycle_filling (G : PreparedCover ρ) (z : ActualEdge G.centers → ZMod 2)
    (hz : (Geometry.FiniteComplex.FiniteCycleFilling.incidence (@actualEdgeSrc 17 G.centers)
      (@actualEdgeDst 17 G.centers)).mulVecLin z = 0) :
    ∃! c : G.Face → ZMod 2, (∑ f, c f • actualEdgeFaceBoundary f) = z :=
  actualCycle_existsUnique_filling G.normalized.distinct G.centers_in_disk
    G.normalized.no_three_collinear G.normalized.no_four_cocircular
    G.normalized.no_boundary_circumcenter z hz

end
end DiskCovering.N17.Lower.Classification.PreparedCover
