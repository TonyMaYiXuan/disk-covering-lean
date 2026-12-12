module

public import DiskCovering.Geometry.FiniteComplex.FiniteLink
public import DiskCovering.Geometry.FiniteComplex.FiniteCycleOrientation
public import DiskCovering.Geometry.UnitDiskVoronoi.ActualDiagram
public import DiskCovering.Geometry.UnitDiskVoronoi.FiniteComplex

@[expose] public section

/-! The generic finite-link construction instantiated with the actual
Voronoi faces and actual site-adjacency relation. -/

namespace DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Basic (BoundaryCircumcenter FourPointCocircular PerturbationCurve sqNorm)

/- The local finite-link proofs use RadialDiagram.cycle as the owner walk. -/

open FiniteComplex.FiniteLinkEuler

noncomputable section

/- The actual skeleton, face triangles, free edges and their finite
cardinalities are supplied once by UnitDiskVoronoi.FiniteComplex. -/

/-- Every edge of the actual skeleton belongs to a real three-center face.
Boundary edges have one incident face and all other edges have two. -/
theorem RadialDiagram.actualLink_edge_has_face
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : RadialDiagram centers r)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (i j : Fin m) (hadj : (actualLinkSkeleton centers).Adj i j) :
    ∃ f : VoronoiFace centers,
      i ∈ f.linkTriangle.vertices ∧ j ∈ f.linkTriangle.vertices := by
  classical
  change voronoiDualGraph centers i j at hadj
  have hij : i ≠ j := hadj.1
  have hcard : (voronoiPairFaces centers i j).card = 1 ∨
      (voronoiPairFaces centers i j).card = 2 := by
    by_cases hboundary : ({i,j} : Finset (Fin m)) ∈ (RadialBoundaryCycle.BoundaryCycle.boundaryEdges model.cycle)
    · obtain ⟨p, hp, hi, hj⟩ :=
        (model.pair_mem_boundaryEdges_iff hnoBoundary hij).mp hboundary
      exact Or.inl (model.boundary_pair_faces_eq_one hnoThree hnoFour hnoBoundary
        hij hp hi hj)
    · have hnot : ∀ p, sqNorm p = 1 →
          ¬ (VoronoiCell centers i p ∧ VoronoiCell centers j p) := by
        intro p hp hpairs
        exact hboundary ((model.pair_mem_boundaryEdges_iff hnoBoundary hij).mpr
          ⟨p, hp, hpairs.1, hpairs.2⟩)
      exact Or.inr (pair_faces_eq_two_of_no_boundary centers model.centers_injective
        model.centers_in_disk hnoThree hnoFour hnoBoundary hij hadj.2 hnot)
  have hne : (voronoiPairFaces centers i j).Nonempty := Finset.card_pos.mp (by
    rcases hcard with h | h <;> omega)
  obtain ⟨s, hs⟩ := hne
  have hs' : s ∈ voronoiFaces centers ∧ i ∈ s ∧ j ∈ s := by
    simpa [voronoiPairFaces] using hs
  let f : VoronoiFace centers := ⟨s, hs'.1⟩
  refine ⟨f, ?_, ?_⟩ <;> rw [f.linkTriangle_vertices]
  · exact hs'.2.1
  · exact hs'.2.2

/-- The generic incidence count is one precisely on the real owner boundary
and two on every other actual Voronoi edge. -/
theorem RadialDiagram.actualLink_pair_incidence
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : RadialDiagram centers r)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (i j : Fin m) (hadj : (actualLinkSkeleton centers).Adj i j) :
    (Finset.univ.filter (fun f : VoronoiFace centers => s(i,j) ∈ f.linkTriangle.edges)).card =
      if ({i,j} : Finset (Fin m)) ∈ (RadialBoundaryCycle.BoundaryCycle.boundaryEdges model.cycle) then 1 else 2 := by
  classical
  change voronoiDualGraph centers i j at hadj
  have hij : i ≠ j := hadj.1
  rw [actualLink_pair_faces_card centers i j hij]
  by_cases hboundary : ({i,j} : Finset (Fin m)) ∈ (RadialBoundaryCycle.BoundaryCycle.boundaryEdges model.cycle)
  · obtain ⟨p, hp, hi, hj⟩ :=
      (model.pair_mem_boundaryEdges_iff hnoBoundary hij).mp hboundary
    simp only [hboundary, ite_true]
    exact model.boundary_pair_faces_eq_one hnoThree hnoFour hnoBoundary hij hp hi hj
  · have hnot : ∀ p, sqNorm p = 1 →
        ¬ (VoronoiCell centers i p ∧ VoronoiCell centers j p) := by
      intro p hp hpairs
      exact hboundary ((model.pair_mem_boundaryEdges_iff hnoBoundary hij).mpr
        ⟨p, hp, hpairs.1, hpairs.2⟩)
    simp only [hboundary, ite_false]
    exact pair_faces_eq_two_of_no_boundary centers model.centers_injective
      model.centers_in_disk hnoThree hnoFour hnoBoundary hij hadj.2 hnot

/-- At a real boundary owner, the only boundary edges are its two adjacent
edges in the original cyclic owner order. -/
theorem RadialDiagram.actualLink_boundary_edges_at_owner
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : RadialDiagram centers r)
    (i : Fin model.cycle.count) (e : Sym2 (Fin m)) :
    (e.toFinset ∈ (RadialBoundaryCycle.BoundaryCycle.boundaryEdges model.cycle) ∧ model.cycle.owner i ∈ e) ↔
      e = s(model.cycle.owner i,
        model.cycle.owner (model.cycle.next i)) ∨
      e = s(model.cycle.owner
        ((finRotate model.cycle.count).symm i), model.cycle.owner i) := by
  classical
  let n := model.cycle.count
  let owner := model.cycle.owner
  let prev := (finRotate n).symm i
  have hnext (j : Fin n) : model.cycle.next j = finRotate n j := by
    apply Fin.ext
    simpa [Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next, n] using
      (FiniteComplex.FiniteDirectedCycles.finRotate_val j).symm
  have hprev : model.cycle.next prev = i := by
    rw [hnext]
    exact (finRotate n).apply_symm_apply i
  constructor
  · rintro ⟨hedge, hmem⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hedge
    have hej : e = s(owner j, owner (model.cycle.next j)) := by
      apply sym2SiteSet_injective
      simpa [Sym2.toFinset_mk_eq, RadialBoundaryCycle.BoundaryCycle.boundaryEdge, owner] using hj.symm
    subst e
    rcases (Sym2.mem_iff.mp hmem) with h | h
    · have hji : j = i := model.cycle.owner_injective h.symm
      subst j
      exact Or.inl rfl
    · have hni : model.cycle.next j = i := model.cycle.owner_injective h.symm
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
        exact ⟨i, Finset.mem_univ _, by simp [Sym2.toFinset_mk_eq, RadialBoundaryCycle.BoundaryCycle.boundaryEdge]⟩
      · simp
    · subst e
      constructor
      · apply Finset.mem_image.mpr
        refine ⟨prev, Finset.mem_univ _, ?_⟩
        rw [Sym2.toFinset_mk_eq]
        change ({owner prev, owner (model.cycle.next prev)} : Finset (Fin m)) =
          {owner prev, owner i}
        rw [hprev]
      · simp

/-- The two actual faces on the boundary edges adjacent to one boundary
owner are connected through faces at that same owner. -/
theorem RadialDiagram.actualLink_boundary_faces_reachable
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : RadialDiagram centers r)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (i : Fin model.cycle.count) (f g : VoronoiFace centers)
    (hf : s(model.cycle.owner
      ((finRotate model.cycle.count).symm i),
      model.cycle.owner i) ∈ f.linkTriangle.edges)
    (hg : s(model.cycle.owner i,
      model.cycle.owner (model.cycle.next i)) ∈ g.linkTriangle.edges) :
    (FiniteComplex.FiniteLinkGraph.faceGraph
      (fun f : VoronoiFace centers => fun e => e ∈ f.linkTriangle.edges)).Reachable f g := by
  classical
  let n := model.cycle.count
  let owner := model.cycle.owner
  let prev := (finRotate n).symm i
  let e₀ : Sym2 (Fin m) := s(owner prev, owner i)
  let e₁ : Sym2 (Fin m) := s(owner i, owner (model.cycle.next i))
  let near : Sym2 (Fin m) → Prop := fun e => owner i ∈ e
  let inc : VoronoiFace centers → Sym2 (Fin m) → Prop :=
    fun h e => e ∈ h.linkTriangle.edges
  have hcount (e : Sym2 (Fin m)) (he : ∃ h, inc h e) :
      (Finset.univ.filter (fun h : VoronoiFace centers => inc h e)).card =
        if e.toFinset ∈ (RadialBoundaryCycle.BoundaryCycle.boundaryEdges model.cycle) then 1 else 2 := by
    obtain ⟨x,y⟩ := e
    obtain ⟨h, hh⟩ := he
    have hed : s(x,y) ∈ (actualLinkSkeleton centers).edgeSet :=
      (h.linkTriangle.valid_iff_edges_subset (actualLinkSkeleton centers)).mp
        (h.linkTriangle_valid hnoThree) s(x,y) hh
    have hadj : (actualLinkSkeleton centers).Adj x y := by
      simpa only [SimpleGraph.mem_edgeSet] using hed
    simpa [inc, Sym2.toFinset_mk_eq] using
      model.actualLink_pair_incidence hnoThree hnoFour hnoBoundary x y hadj
  have hboundaryCount (e : Sym2 (Fin m)) (he : e.toFinset ∈ (RadialBoundaryCycle.BoundaryCycle.boundaryEdges model.cycle)) :
      (Finset.univ.filter (fun h : VoronoiFace centers => inc h e)).card = 1 := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp he
    have hej : e = s(owner j, owner (model.cycle.next j)) := by
      apply sym2SiteSet_injective
      simpa [Sym2.toFinset_mk_eq, RadialBoundaryCycle.BoundaryCycle.boundaryEdge, owner] using hj.symm
    subst e
    have hadj : (actualLinkSkeleton centers).Adj (owner j)
        (owner (model.cycle.next j)) := model.boundaryCycleIndex_step_edge j
    have hpair : ({owner j, owner (model.cycle.next j)} : Finset (Fin m)) ∈
        (RadialBoundaryCycle.BoundaryCycle.boundaryEdges model.cycle) := by
      apply Finset.mem_image.mpr
      exact ⟨j, Finset.mem_univ _, rfl⟩
    simpa [inc, hpair] using
      model.actualLink_pair_incidence hnoThree hnoFour hnoBoundary _ _ hadj
  have hboundary (e : Sym2 (Fin m)) (he : near e) :
      ((Finset.univ.filter (fun h : VoronoiFace centers => inc h e)).card = 1 ↔
        e = e₀ ∨ e = e₁) := by
    constructor
    · intro hcard
      have hfound : ∃ h, inc h e := by
        have hpos : 0 < (Finset.univ.filter (fun h : VoronoiFace centers => inc h e)).card := by omega
        obtain ⟨h, hh⟩ := Finset.card_pos.mp hpos
        exact ⟨h, (Finset.mem_filter.mp hh).2⟩
      have hbound : e.toFinset ∈ (RadialBoundaryCycle.BoundaryCycle.boundaryEdges model.cycle) := by
        by_contra hb
        have h := hcount e hfound
        simp only [hb, ite_false] at h
        omega
      have h := (model.actualLink_boundary_edges_at_owner i e).mp ⟨hbound, he⟩
      rcases h with h | h
      · exact Or.inr (by simpa [e₀, e₁, prev, n, owner] using h)
      · exact Or.inl (by simpa [e₀, e₁, prev, n, owner] using h)
    · intro heq
      have howner : e = e₁ ∨ e = e₀ := by tauto
      have hbound := (model.actualLink_boundary_edges_at_owner i e).mpr (by
        simpa [e₀, e₁, prev, n, owner] using howner)
      exact hboundaryCount e hbound.1
  have hlocal := FiniteComplex.FiniteLinkIncidence.two_boundary_faces_reachable near inc e₀ e₁ f g
    (by simp [near,e₀]) (by simp [near,e₁]) hf hg
    (fun h => h.local_edge_card (owner i))
    (by
      intro e he hfound
      have hh := hcount e hfound
      by_cases hb : e.toFinset ∈ (RadialBoundaryCycle.BoundaryCycle.boundaryEdges model.cycle)
      · exact Or.inl (by simpa [hb] using hh)
      · exact Or.inr (by simpa [hb] using hh))
    hboundary
    (actualLink_unique_face_of_two_edges hnoThree)
  have hle : FiniteComplex.FiniteLinkIncidence.localFaceGraph near inc ≤
      FiniteComplex.FiniteLinkGraph.faceGraph inc := by
    intro a b hab
    obtain ⟨hne,e,_,ha,hb⟩ := hab
    exact ⟨hne,e,ha,hb⟩
  exact hlocal.mono hle

/-- Every original owner-cycle edge has exactly one actual face. -/
theorem RadialDiagram.actualLink_boundary_face_unique
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : RadialDiagram centers r)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (i : Fin model.cycle.count) :
    ∃! f : VoronoiFace centers,
      s(model.cycle.owner i,
        model.cycle.owner (model.cycle.next i)) ∈ f.linkTriangle.edges := by
  classical
  let a := model.cycle.owner i
  let b := model.cycle.owner (model.cycle.next i)
  have hadj : (actualLinkSkeleton centers).Adj a b := model.boundaryCycleIndex_step_edge i
  have hbound : ({a,b} : Finset (Fin m)) ∈ (RadialBoundaryCycle.BoundaryCycle.boundaryEdges model.cycle) := by
    apply Finset.mem_image.mpr
    exact ⟨i, Finset.mem_univ _, rfl⟩
  have hcount := model.actualLink_pair_incidence hnoThree hnoFour hnoBoundary a b hadj
  simp only [hbound, ite_true] at hcount
  simpa using Finset.card_eq_one_iff_existsUnique.mp hcount

noncomputable def RadialDiagram.actualLink_boundaryFace
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : RadialDiagram centers r)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (i : Fin model.cycle.count) : VoronoiFace centers :=
  Classical.choose (model.actualLink_boundary_face_unique hnoThree hnoFour hnoBoundary i)

theorem RadialDiagram.actualLink_boundaryFace_incident
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : RadialDiagram centers r)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (i : Fin model.cycle.count) :
    s(model.cycle.owner i,
      model.cycle.owner (model.cycle.next i)) ∈
        (model.actualLink_boundaryFace hnoThree hnoFour hnoBoundary i).linkTriangle.edges :=
  (Classical.choose_spec (model.actualLink_boundary_face_unique hnoThree hnoFour hnoBoundary i)).1

/-- All real faces are connected by shared real edges.  First the boundary
faces connect through each boundary owner, then free-edge elimination rules
out any remaining face component without a boundary edge. -/
theorem RadialDiagram.actualLink_faces_connected
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : RadialDiagram centers r)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k)) :
    (FiniteComplex.FiniteLinkGraph.faceGraph
      (fun f : VoronoiFace centers => fun e => e ∈ f.linkTriangle.edges)).Connected := by
  classical
  let n := model.cycle.count
  let owner := model.cycle.owner
  let face := model.actualLink_boundaryFace hnoThree hnoFour hnoBoundary
  let H := FiniteComplex.FiniteLinkGraph.faceGraph
    (fun f : VoronoiFace centers => fun e => e ∈ f.linkTriangle.edges)
  let zero : Fin n := ⟨0, by have h := model.boundary_count_lower; omega⟩
  have hnext (i : Fin n) : model.cycle.next i = finRotate n i := by
    apply Fin.ext
    simpa [Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next, n] using
      (FiniteComplex.FiniteDirectedCycles.finRotate_val i).symm
  have hstep (i : Fin n) : H.Reachable (face i) (face (finRotate n i)) := by
    let j := finRotate n i
    have hprev : (finRotate n).symm j = i := (finRotate n).symm_apply_apply i
    have hfirst := model.actualLink_boundaryFace_incident hnoThree hnoFour hnoBoundary i
    have hsecond := model.actualLink_boundaryFace_incident hnoThree hnoFour hnoBoundary j
    apply model.actualLink_boundary_faces_reachable hnoThree hnoFour hnoBoundary j (face i) (face j)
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
      rw [FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val]
      simp [zero, Nat.mod_eq_of_lt i.isLt]
    simpa only [hi] using hseq i.val
  apply FiniteComplex.FiniteLinkGraph.faceGraph_connected_of_free_edges
    (fun f : VoronoiFace centers => fun e => e ∈ f.linkTriangle.edges) (face zero)
  · exact actualLink_faces_free model.centers_injective hnoThree hnoFour hnoBoundary
  · intro e f hcount hfe
    have hed : e ∈ (actualLinkSkeleton centers).edgeSet :=
      (f.linkTriangle.valid_iff_edges_subset (actualLinkSkeleton centers)).mp
        (f.linkTriangle_valid hnoThree) e hfe
    obtain ⟨x,y⟩ := e
    have hadj : (actualLinkSkeleton centers).Adj x y := by
      simpa only [SimpleGraph.mem_edgeSet] using hed
    have hformula := model.actualLink_pair_incidence hnoThree hnoFour hnoBoundary x y hadj
    have hbound : ({x,y} : Finset (Fin m)) ∈ (RadialBoundaryCycle.BoundaryCycle.boundaryEdges model.cycle) := by
      by_contra hb
      have hcount' : (Finset.univ.filter (fun g : VoronoiFace centers =>
          s(x,y) ∈ g.linkTriangle.edges)).card = 1 := hcount
      have htwo : (Finset.univ.filter (fun g : VoronoiFace centers =>
          s(x,y) ∈ g.linkTriangle.edges)).card = 2 := by
        simpa only [hb, ite_false] using hformula
      have hfalse : (1 : ℕ) = 2 := hcount'.symm.trans htwo
      omega
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hbound
    have heq : s(x,y) = s(owner i, owner (model.cycle.next i)) := by
      apply sym2SiteSet_injective
      simpa [Sym2.toFinset_mk_eq, RadialBoundaryCycle.BoundaryCycle.boundaryEdge, owner] using hi.symm
    have hfe' : s(owner i, owner (model.cycle.next i)) ∈ f.linkTriangle.edges := by
      simpa [← heq] using hfe
    have huniq := (Classical.choose_spec
      (model.actualLink_boundary_face_unique hnoThree hnoFour hnoBoundary i)).2
    have hsame : f = face i := huniq f hfe'
    rw [hsame]
    exact hreach i

/-- Every actual site belongs to a real face once there are at least two
sites.  Connectivity supplies an actual neighboring site, and the
previous theorem supplies their common actual face. -/
theorem RadialDiagram.actualLink_vertex_has_face
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : RadialDiagram centers r) (hm : 2 ≤ m)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (i : Fin m) : ∃ f : VoronoiFace centers, i ∈ f.linkTriangle.vertices := by
  have : NeZero m := ⟨by omega⟩
  have : Nontrivial (Fin m) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by
    intro h
    have hval := congrArg Fin.val h
    change (0 : ℕ) = 1 at hval
    omega⟩
  have hconnected : (actualLinkSkeleton centers).Preconnected := by
    intro a b
    rw [SimpleGraph.reachable_iff_reflTransGen]
    exact voronoiDualGraph_reachable centers model.centers_in_disk a b
  obtain ⟨j, hij⟩ := hconnected.exists_adj_of_nontrivial i
  obtain ⟨f, hi, _⟩ := model.actualLink_edge_has_face hnoThree hnoFour hnoBoundary i j hij
  exact ⟨f, hi⟩

theorem RadialDiagram.actualLink_euler
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : RadialDiagram centers r)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l)) :
    Fintype.card (Fin m) + Fintype.card (VoronoiFace centers) =
      Nat.card (actualLinkSkeleton centers).edgeSet + 1 := by
  have : NeZero m := ⟨Nat.ne_of_gt model.count_positive⟩
  have h := voronoi_dual_euler centers model.centers_in_disk hnoFour
  change (m : ℤ) - ((voronoiEdges centers).card : ℤ) +
    ((voronoiFaces centers).card : ℤ) = 1 at h
  rw [actualLink_skeleton_edge_card, actualLink_face_card]
  simp only [Fintype.card_fin]
  omega

/-- Once the genuine actual face adjacency graph is connected, the generic
split argument gives the link connectivity of every actual site. -/
theorem RadialDiagram.actualLink_connected_of_faceGraph
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : RadialDiagram centers r)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (hfaces : (FiniteComplex.FiniteLinkGraph.faceGraph
      (fun f : VoronoiFace centers => fun e => e ∈ f.linkTriangle.edges)).Connected)
    (v : Fin m) :
    ∀ a b, (actualLinkSkeleton centers).Adj v a → (actualLinkSkeleton centers).Adj v b →
      (triangleLinkGraph (fun f : VoronoiFace centers => f.linkTriangle) v).Reachable a b := by
  classical
  have hB : model.cycle.count ≤ m := by
    simpa using Fintype.card_le_of_injective model.cycle.owner
      model.cycle.owner_injective
  have hm : 2 ≤ m := by
    have h := model.boundary_count_lower
    omega
  apply actual_neighbor_link_connected (fun f : VoronoiFace centers => f.linkTriangle)
    (actualLinkSkeleton centers) v
  · exact fun f => f.linkTriangle_valid hnoThree
  · exact fun x => model.actualLink_vertex_has_face hm hnoThree hnoFour hnoBoundary x
  · exact fun x y h => model.actualLink_edge_has_face hnoThree hnoFour hnoBoundary x y h
  · exact actualLink_faces_free model.centers_injective hnoThree hnoFour hnoBoundary
  · exact hfaces
  · exact model.actualLink_euler hnoFour

/-- Each actual site's Voronoi-neighbor link is connected. -/
theorem RadialDiagram.actualLink_connected
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : RadialDiagram centers r)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (v : Fin m) :
    ∀ a b, (actualLinkSkeleton centers).Adj v a → (actualLinkSkeleton centers).Adj v b →
      (triangleLinkGraph (fun f : VoronoiFace centers => f.linkTriangle) v).Reachable a b :=
  model.actualLink_connected_of_faceGraph hnoThree hnoFour hnoBoundary
    (model.actualLink_faces_connected hnoThree hnoFour hnoBoundary) v

end
end DiskCovering.Geometry.UnitDiskVoronoi
