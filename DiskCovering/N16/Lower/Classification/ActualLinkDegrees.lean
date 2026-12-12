module

public import DiskCovering.Geometry.FiniteComplex.FiniteLinkDegree
public import DiskCovering.N16.Lower.Classification.ActualLinks

@[expose] public section

/-! Bind each actual Voronoi link degree to the number of actual faces on
its corresponding original skeleton edge. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular length)

open DiskCovering.N16.Root

open Geometry.FiniteComplex.FiniteLinkEuler
open scoped Classical

noncomputable section

theorem actualLink_incident_face_vertices {m : ℕ} (centers : Fin m → Point) (v : Fin m) :
    (Finset.univ.filter (fun f : VoronoiFace centers => v ∈ f.linkTriangle.vertices)).image
        (fun f => f.linkTriangle.vertices) =
      (voronoiFaces centers).filter (fun s => v ∈ s) := by
  classical
  ext s
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f,hv,rfl⟩
    simpa only [f.linkTriangle_vertices] using And.intro f.property hv
  · rintro ⟨hs,hv⟩
    let f : VoronoiFace centers := ⟨s,hs⟩
    refine ⟨f, ?_, ?_⟩
    · simpa only [f.linkTriangle_vertices] using hv
    · exact f.linkTriangle_vertices

theorem CyclicBoundaryOwnerWalk.actualLink_neighbor_iff
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (v a : Fin m) : (actualLinkSkeleton centers).Adj v a ↔
      a ≠ v ∧ ∃ s ∈ voronoiFaces centers, v ∈ s ∧ a ∈ s := by
  classical
  constructor
  · intro h
    obtain ⟨f,hv,ha⟩ := model.actualLink_edge_has_face hnoThree hnoFour hnoBoundary v a h
    refine ⟨h.ne.symm,f.val,f.property,?_,?_⟩
    · simpa only [f.linkTriangle_vertices] using hv
    · simpa only [f.linkTriangle_vertices] using ha
  · rintro ⟨hav,s,hs,hv,ha⟩
    let f : VoronoiFace centers := ⟨s,hs⟩
    apply f.linkTriangle.adj_of_mem_vertices (actualLinkSkeleton centers)
      (f.linkTriangle_valid hnoThree) hav.symm
    · simpa only [f.linkTriangle_vertices] using hv
    · simpa only [f.linkTriangle_vertices] using ha

theorem CyclicBoundaryOwnerWalk.actualLink_active_degree
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (v : Fin m) (a : {x // (actualLinkSkeleton centers).Adj v x}) :
    (activeLinkGraph (fun f : VoronoiFace centers => f.linkTriangle)
      (actualLinkSkeleton centers) v).degree a =
      if ({v,a.val} : Finset (Fin m)) ∈ model.boundaryEdges then 1 else 2 := by
  classical
  let tri : VoronoiFace centers → Triangle (Fin m) := fun f => f.linkTriangle
  let G := actualLinkSkeleton centers
  have hvalid : ∀ f, (tri f).Valid G := fun f => f.linkTriangle_valid hnoThree
  rw [activeLinkGraph_degree tri G hvalid v a]
  rw [triangleLink_degree tri G v a.val a.property.ne hvalid]
  · have hfilt : (Finset.univ.filter (fun f : VoronoiFace centers =>
        v ∈ (tri f).vertices ∧ a.val ∈ (tri f).vertices)) =
        (Finset.univ.filter (fun f : VoronoiFace centers =>
          s(v,a.val) ∈ f.linkTriangle.edges)) := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, tri,
        f.linkTriangle_vertices, f.linkTriangle_edge]
      constructor
      · intro h
        exact ⟨a.property.ne,h⟩
      · exact And.right
    rw [hfilt]
    exact model.actualLink_pair_incidence hnoThree hnoFour hnoBoundary v a.val a.property
  · intro f g h
    apply Subtype.ext
    simpa only [tri, VoronoiFace.linkTriangle_vertices] using h

theorem CyclicBoundaryOwnerWalk.actualLink_active_connected
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (v : Fin m) :
    (activeLinkGraph (fun f : VoronoiFace centers => f.linkTriangle)
      (actualLinkSkeleton centers) v).Connected := by
  classical
  have hB : model.ownerEntrySequence.length ≤ m := by
    simpa using Fintype.card_le_of_injective model.boundaryCycleSiteIndex
      model.boundaryCycleSiteIndex_injective
  have hm : 2 ≤ m := by
    have h := model.ownerEntrySequence_length_ge_eleven
    omega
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
  apply activeLinkGraph_connected _ _ (fun f => f.linkTriangle_valid hnoThree) v
  · exact hconnected.exists_adj_of_nontrivial v
  · exact model.actualLink_connected hnoThree hnoFour hnoBoundary v

/-- An edge incident with a boundary owner is a boundary edge exactly when
its other endpoint is the previous or next real owner. -/
theorem CyclicBoundaryOwnerWalk.actualLink_boundary_neighbors
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (i : Fin model.ownerEntrySequence.length) (a : Fin m)
    (ha : a ≠ model.boundaryCycleSiteIndex i) :
    ({model.boundaryCycleSiteIndex i,a} : Finset (Fin m)) ∈ model.boundaryEdges ↔
      a = model.boundaryCycleSiteIndex (model.previousEntryIndex i) ∨
      a = model.boundaryCycleSiteIndex (model.nextEntryIndex i) := by
  classical
  let n := model.ownerEntrySequence.length
  let prev := model.previousEntryIndex i
  let owner := model.boundaryCycleSiteIndex
  have hnext (j : Fin n) : model.nextEntryIndex j = finRotate n j := by
    apply Fin.ext
    simpa [CyclicBoundaryOwnerWalk.nextEntryIndex, n] using
      (Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val j).symm
  have hprev : (finRotate n).symm i = prev := by
    apply (finRotate n).injective
    rw [(finRotate n).apply_symm_apply, ← hnext, model.nextEntryIndex_previousEntryIndex]
  have h := model.actualLink_boundary_edges_at_owner i s(owner i,a)
  simp only [Sym2.toFinset_mk_eq, Sym2.mem_iff, Sym2.eq_iff] at h
  simp only [owner] at h ⊢
  aesop

/-- No skeleton edge at an internal site is a boundary edge. -/
theorem CyclicBoundaryOwnerWalk.actualLink_internal_no_boundary
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers) (v a : Fin m)
    (hinternal : ∀ i, v ≠ model.boundaryCycleSiteIndex i) :
    ({v,a} : Finset (Fin m)) ∉ model.boundaryEdges := by
  classical
  intro h
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
  have hv : v ∈ ({model.boundaryCycleSiteIndex i,
      model.boundaryCycleSiteIndex (model.nextEntryIndex i)} : Finset (Fin m)) := by
    rw [hi]
    simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with hv | hv
  · exact hinternal i hv
  · exact hinternal (model.nextEntryIndex i) hv

/-- The previous and next owners are distinct because the actual owner
cycle has at least three entries and each boundary edge occurs once. -/
theorem CyclicBoundaryOwnerWalk.actualLink_previous_ne_following
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (i : Fin model.ownerEntrySequence.length) :
    model.boundaryCycleSiteIndex (model.previousEntryIndex i) ≠
      model.boundaryCycleSiteIndex (model.nextEntryIndex i) := by
  classical
  let prev := model.previousEntryIndex i
  let owner := model.boundaryCycleSiteIndex
  have hB : 3 ≤ model.ownerEntrySequence.length := by
    have h := model.ownerEntrySequence_length_ge_eleven
    omega
  have hnext (j : Fin model.ownerEntrySequence.length) :
      model.nextEntryIndex j = cyclicSuccessor (by omega) j := by
    apply Fin.ext
    rfl
  have hprev : model.nextEntryIndex prev = i := model.nextEntryIndex_previousEntryIndex i
  have hprevEdge : (actualLinkSkeleton centers).Adj (owner i) (owner prev) := by
    have h : (actualLinkSkeleton centers).Adj (owner prev)
        (owner (model.nextEntryIndex prev)) := model.boundaryCycleIndex_step_edge prev
    rw [hprev] at h
    exact h.symm
  intro heq
  change owner prev = owner (model.nextEntryIndex i) at heq
  have hpairs : ({owner prev, owner (model.nextEntryIndex prev)} : Finset (Fin m)) =
      {owner i, owner (model.nextEntryIndex i)} := by
    rw [hprev, heq]
    exact Finset.pair_comm _ _
  have hindices : prev = i := by
    apply cyclic_owner_edge_unique hB owner model.boundaryCycleSiteIndex_injective prev i
    simpa only [← hnext prev, ← hnext i] using hpairs
  exact hprevEdge.ne (congrArg owner hindices).symm

end
end DiskCovering.N16.Lower.Classification
