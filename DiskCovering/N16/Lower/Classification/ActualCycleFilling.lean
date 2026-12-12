module

public import DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIndependence
public import DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling
public import DiskCovering.N16.Lower.Classification.ActualLinks

@[expose] public section

/-! F₂ edge chains on the original Voronoi skeleton.  Edges and faces are
the actual geometric objects, not freshly numbered stand-ins. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular)

open DiskCovering.N16.Root

open Geometry.FiniteComplex.FiniteLinkEuler Geometry.FiniteComplex.FiniteCycleFilling
open scoped BigOperators Classical

noncomputable section

abbrev ActualEdge {m : ℕ} (centers : Fin m → Point) :=
  (actualLinkSkeleton centers).edgeSet

def actualEdgeSrc {m : ℕ} {centers : Fin m → Point} (e : ActualEdge centers) : Fin m :=
  e.val.out.1

def actualEdgeDst {m : ℕ} {centers : Fin m → Point} (e : ActualEdge centers) : Fin m :=
  e.val.out.2

theorem actualEdge_endpoints {m : ℕ} {centers : Fin m → Point} (e : ActualEdge centers) :
    s(actualEdgeSrc e, actualEdgeDst e) = e.val := by
  simp [actualEdgeSrc, actualEdgeDst, Sym2.mk]

theorem actualEdge_adj {m : ℕ} {centers : Fin m → Point} (e : ActualEdge centers) :
    (actualLinkSkeleton centers).Adj (actualEdgeSrc e) (actualEdgeDst e) := by
  have h := e.property
  rw [← actualEdge_endpoints e] at h
  simpa only [SimpleGraph.mem_edgeSet] using h

theorem actualEdge_ne {m : ℕ} {centers : Fin m → Point} (e : ActualEdge centers) :
    actualEdgeSrc e ≠ actualEdgeDst e := (actualEdge_adj e).ne

theorem actualEdge_mem {m : ℕ} {centers : Fin m → Point}
    (e : ActualEdge centers) (v : Fin m) :
    (v = actualEdgeSrc e ∨ v = actualEdgeDst e) ↔ v ∈ e.val := by
  rw [← actualEdge_endpoints e, Sym2.mem_iff]

/-- Each column is the original three-edge boundary of the actual face. -/
def actualEdgeFaceBoundary {m : ℕ} {centers : Fin m → Point}
    (f : VoronoiFace centers) (e : ActualEdge centers) : ZMod 2 :=
  if e.val ∈ f.linkTriangle.edges then 1 else 0

theorem CyclicBoundaryOwnerWalk.actualEdge_labelConnected
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers) :
    LabelConnected (@actualEdgeSrc m centers) (@actualEdgeDst m centers) := by
  intro label hedge u v
  have hstep (a b : Fin m) (h : (actualLinkSkeleton centers).Adj a b) :
      label a = label b := by
    let e : ActualEdge centers := ⟨s(a,b), by simpa only [SimpleGraph.mem_edgeSet] using h⟩
    have heq : s(actualEdgeSrc e, actualEdgeDst e) = s(a,b) := actualEdge_endpoints e
    have hpairs : (actualEdgeSrc e = a ∧ actualEdgeDst e = b) ∨
        (actualEdgeSrc e = b ∧ actualEdgeDst e = a) := Sym2.eq_iff.mp heq
    rcases hpairs with ⟨hsrc,hdst⟩ | ⟨hsrc,hdst⟩
    · simpa only [hsrc,hdst] using hedge e
    · simpa only [hsrc,hdst] using (hedge e).symm
  have : NeZero m := ⟨Nat.ne_of_gt model.count_positive⟩
  have hreach := voronoiDualGraph_reachable centers model.centers_in_disk u v
  induction hreach with
  | refl => rfl
  | tail hpath hadj ih => exact ih.trans (hstep _ _ hadj)

/-- Free edges are selected from the original graph edge set, retaining
their identities as actual unordered site pairs. -/
theorem actualFaceBoundary_independent {m : ℕ} {centers : Fin m → Point}
    (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k)) :
    LinearIndependent (ZMod 2) (@actualEdgeFaceBoundary m centers) := by
  classical
  apply Geometry.FiniteComplex.FiniteBoundaryIndependence.boundaries_linearIndependent
    (fun f : VoronoiFace centers => fun e : ActualEdge centers =>
      e.val ∈ f.linkTriangle.edges)
  intro faces hne
  obtain ⟨e,he⟩ := actualLink_faces_free hinj hnoThree hnoFour hnoBoundary faces hne
  obtain ⟨f,hf⟩ := Finset.card_pos.mp (by omega :
    0 < (faces.filter (fun f => e ∈ f.linkTriangle.edges)).card)
  have hfe := (Finset.mem_filter.mp hf).2
  have hedge : e ∈ (actualLinkSkeleton centers).edgeSet :=
    (f.linkTriangle.valid_iff_edges_subset (actualLinkSkeleton centers)).mp
      (f.linkTriangle_valid hnoThree) e hfe
  exact ⟨⟨e,hedge⟩,he⟩

/-- The actual edge subtype and the generic triangle edge set give the
same local count, because every triangle edge is an actual skeleton edge. -/
theorem actualFace_local_edge_card {m : ℕ} {centers : Fin m → Point}
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (f : VoronoiFace centers) (v : Fin m) :
    (Finset.univ.filter (fun e : ActualEdge centers =>
      v ∈ e.val ∧ e.val ∈ f.linkTriangle.edges)).card = 0 ∨
    (Finset.univ.filter (fun e : ActualEdge centers =>
      v ∈ e.val ∧ e.val ∈ f.linkTriangle.edges)).card = 2 := by
  classical
  let S : Finset (ActualEdge centers) := Finset.univ.filter
    (fun e => v ∈ e.val ∧ e.val ∈ f.linkTriangle.edges)
  let T : Finset (Sym2 (Fin m)) := Finset.univ.filter
    (fun e => v ∈ e ∧ e ∈ f.linkTriangle.edges)
  have himage : S.image Subtype.val = T := by
    ext e
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S, T]
    constructor
    · rintro ⟨q,⟨hq,hqe⟩,rfl⟩
      exact ⟨hq,hqe⟩
    · rintro ⟨hv,he⟩
      have hedge : e ∈ (actualLinkSkeleton centers).edgeSet :=
        (f.linkTriangle.valid_iff_edges_subset (actualLinkSkeleton centers)).mp
          (f.linkTriangle_valid hnoThree) e he
      exact ⟨⟨e,hedge⟩,⟨hv,he⟩,rfl⟩
  have hcard := Finset.card_image_of_injective S (@Subtype.val_injective _ _)
  rw [himage] at hcard
  have h := f.local_edge_card v
  simpa only [S,T, ← hcard] using h

/-- At each actual vertex a triangular face uses zero or two incident
edges, hence its F₂ boundary is a closed edge chain. -/
theorem actualFaceBoundary_closed {m : ℕ} {centers : Fin m → Point}
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (f : VoronoiFace centers) :
    (incidence (@actualEdgeSrc m centers) (@actualEdgeDst m centers)).mulVecLin
      (actualEdgeFaceBoundary f) = 0 := by
  classical
  funext v
  have hlocal := actualFace_local_edge_card hnoThree f v
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, incidence,
    actualEdgeFaceBoundary, Pi.zero_apply, ite_mul, one_mul, zero_mul]
  simp_rw [actualEdge_mem]
  simp only [← ite_and, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rcases hlocal with h | h
  · simp [h]
  · simpa only [h] using ZMod.natCast_self 2

/-- Every closed chain of actual Voronoi edges has a unique filling by
actual Voronoi faces, with coefficients in F₂. -/
theorem CyclicBoundaryOwnerWalk.actualCycle_existsUnique_filling
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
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
  have : Nonempty (Fin m) := ⟨⟨0,model.count_positive⟩⟩
  apply existsUnique_cycle_filling (@actualEdgeSrc m centers) (@actualEdgeDst m centers)
    actualEdge_ne model.actualEdge_labelConnected actualEdgeFaceBoundary
    (actualFaceBoundary_independent model.centers_injective hnoThree hnoFour hnoBoundary)
    (actualFaceBoundary_closed hnoThree) ?_ cycle hcycle
  have hEuler := model.actualLink_euler hnoFour
  simp only [Nat.card_eq_fintype_card] at hEuler
  have hcard : Fintype.card (ActualEdge centers) =
      Fintype.card (actualLinkSkeleton centers).edgeSet := Fintype.card_congr (Equiv.refl _)
  omega

end
end DiskCovering.N16.Lower.Classification
