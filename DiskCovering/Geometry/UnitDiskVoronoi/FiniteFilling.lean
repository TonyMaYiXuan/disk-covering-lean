module

public import DiskCovering.Geometry.UnitDiskVoronoi.FaceChains

@[expose] public section

/-! Unique F₂ fillings in the complete actual clipped Voronoi complex.
Every coefficient indexes an original Voronoi face.  No numbered abstract
triangulation or additional disk topology premise is introduced.
-/

namespace DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Basic (BoundaryCircumcenter FourPointCocircular PerturbationCurve)

open FiniteComplex.FiniteLinkEuler FiniteComplex.FiniteCycleFilling
open scoped BigOperators Classical

noncomputable section

theorem actualFace_coeff_sum_at_edge {m : ℕ} {centers : Fin m → Point}
    (coeff : VoronoiFace centers → ZMod 2) (cycle : ActualEdge centers → ZMod 2)
    (hfill : (∑ f, coeff f • actualEdgeFaceBoundary f) = cycle)
    (e : ActualEdge centers) :
    (∑ f ∈ Finset.univ.filter (fun f : VoronoiFace centers =>
      e.val ∈ f.linkTriangle.edges), coeff f) = cycle e := by
  classical
  have h := congrFun hfill e
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, actualEdgeFaceBoundary,
    mul_ite, mul_one, mul_zero, ← Finset.sum_filter] using h

/-- Across an actual edge with two incident faces and zero boundary chain,
the two actual face coefficients agree. -/
theorem actualFace_coeff_agree_on_twoface_edge {m : ℕ} {centers : Fin m → Point}
    (coeff : VoronoiFace centers → ZMod 2) (cycle : ActualEdge centers → ZMod 2)
    (hfill : (∑ f, coeff f • actualEdgeFaceBoundary f) = cycle)
    (e : ActualEdge centers)
    (hcard : (Finset.univ.filter (fun f : VoronoiFace centers =>
      e.val ∈ f.linkTriangle.edges)).card = 2) (hzero : cycle e = 0)
    (f g : VoronoiFace centers) (hf : e.val ∈ f.linkTriangle.edges)
    (hg : e.val ∈ g.linkTriangle.edges) : coeff f = coeff g := by
  classical
  by_cases hfg : f = g
  · subst g; rfl
  let S : Finset (VoronoiFace centers) := Finset.univ.filter
    (fun f => e.val ∈ f.linkTriangle.edges)
  have hsub : ({f,g} : Finset (VoronoiFace centers)) ⊆ S := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> simp [S,hf,hg]
  have heq : S = {f,g} := by
    apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [show S.card = 2 from hcard]
    simp [hfg]
  have hsum := actualFace_coeff_sum_at_edge coeff cycle hfill e
  change (∑ q ∈ S, coeff q) = cycle e at hsum
  rw [heq,hzero] at hsum
  have hadd : coeff f + coeff g = 0 := by simpa [hfg] using hsum
  have hneg := eq_neg_of_add_eq_zero_left hadd
  simpa only [ZMod.neg_eq_self_mod_two] using hneg

/-- A boundary edge has one actual face, whose coefficient is exactly the
chain value on that original edge. -/
theorem actualFace_coeff_on_oneface_edge {m : ℕ} {centers : Fin m → Point}
    (coeff : VoronoiFace centers → ZMod 2) (cycle : ActualEdge centers → ZMod 2)
    (hfill : (∑ f, coeff f • actualEdgeFaceBoundary f) = cycle)
    (e : ActualEdge centers)
    (hcard : (Finset.univ.filter (fun f : VoronoiFace centers =>
      e.val ∈ f.linkTriangle.edges)).card = 1)
    (f : VoronoiFace centers) (hf : e.val ∈ f.linkTriangle.edges) : coeff f = cycle e := by
  classical
  let S : Finset (VoronoiFace centers) := Finset.univ.filter
    (fun f => e.val ∈ f.linkTriangle.edges)
  have hmem : f ∈ S := by simp [S,hf]
  have heq : S = {f} := by
    obtain ⟨g,hg⟩ := Finset.card_eq_one.mp hcard
    change S = {g} at hg
    have hfg : f = g := by rw [hg] at hmem; simpa using hmem
    simpa [hfg] using hg
  have hsum := actualFace_coeff_sum_at_edge coeff cycle hfill e
  change (∑ q ∈ S, coeff q) = cycle e at hsum
  simpa [heq] using hsum


/-- Actual graph connectivity forces any edge-constant F₂ label to be
constant on the original sites. -/
theorem actualEdge_labelConnected {m : ℕ} [NeZero m]
    {centers : Fin m → Point} (hcenters : ∀ i, inUnitDisk (centers i)) :
    LabelConnected (@actualEdgeSrc m centers) (@actualEdgeDst m centers) := by
  intro label hedge u v
  have hstep (a b : Fin m) (h : (actualLinkSkeleton centers).Adj a b) :
      label a = label b := by
    let e : ActualEdge centers := ⟨s(a,b), by simpa only [SimpleGraph.mem_edgeSet] using h⟩
    have heq : s(actualEdgeSrc e, actualEdgeDst e) = s(a,b) := actualEdge_endpoints e
    rcases Sym2.eq_iff.mp heq with ⟨hsrc, hdst⟩ | ⟨hsrc, hdst⟩
    · simpa only [hsrc, hdst] using hedge e
    · simpa only [hsrc, hdst] using (hedge e).symm
  have hreach := voronoiDualGraph_reachable centers hcenters u v
  induction hreach with
  | refl => rfl
  | tail hpath hadj ih => exact ih.trans (hstep _ _ hadj)

/-- Every closed chain of actual edges has a unique filling by the
complete family of actual faces. -/
theorem actualCycle_existsUnique_filling {m : ℕ} [NeZero m]
    {centers : Fin m → Point}
    (hinj : Function.Injective centers)
    (hcenters : ∀ i, inUnitDisk (centers i))
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (cycle : ActualEdge centers → ZMod 2)
    (hcycle : (incidence (@actualEdgeSrc m centers) (@actualEdgeDst m centers)).mulVecLin
      cycle = 0) :
    ∃! coeff : VoronoiFace centers → ZMod 2,
      (∑ f, coeff f • actualEdgeFaceBoundary f) = cycle := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩⟩
  apply existsUnique_cycle_filling (@actualEdgeSrc m centers) (@actualEdgeDst m centers)
    actualEdge_ne (actualEdge_labelConnected hcenters) actualEdgeFaceBoundary
    (actualFaceBoundary_independent hinj hnoThree hnoFour hnoBoundary)
    (actualFaceBoundary_closed hnoThree) ?_ cycle hcycle
  have hEuler := voronoi_dual_euler centers hcenters hnoFour
  have hEdge := actualLink_skeleton_edge_card centers
  have hFace := actualLink_face_card centers
  simp only [Nat.card_eq_fintype_card] at hEdge
  simp only [Fintype.card_fin]
  change (m : ℤ) - ((voronoiEdges centers).card : ℤ) +
    ((voronoiFaces centers).card : ℤ) = 1 at hEuler
  change Fintype.card (VoronoiFace centers) + m =
    Fintype.card (actualLinkSkeleton centers).edgeSet + 1
  omega

end
end DiskCovering.Geometry.UnitDiskVoronoi
