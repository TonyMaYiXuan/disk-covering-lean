module

public import DiskCovering.N16.Lower.Classification.ActualCycleFilling
public import DiskCovering.N16.Lower.Classification.ActualLinkColors

@[expose] public section

/-! Propagate the F₂ filling coefficients through actual Voronoi faces and
across actual site edges away from the chosen chord. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular)

open DiskCovering.N16.Root

open Geometry.FiniteComplex.FiniteCycleFilling
open scoped BigOperators Classical

noncomputable section

theorem CyclicBoundaryOwnerWalk.actualEdge_face_count
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (e : ActualEdge centers) :
    (Finset.univ.filter (fun f : VoronoiFace centers => e.val ∈ f.linkTriangle.edges)).card =
      if e.val.toFinset ∈ model.boundaryEdges then 1 else 2 := by
  classical
  have h := model.actualLink_pair_incidence hnoThree hnoFour hnoBoundary
    (actualEdgeSrc e) (actualEdgeDst e) (actualEdge_adj e)
  have heq : ({actualEdgeSrc e, actualEdgeDst e} : Finset (Fin m)) = e.val.toFinset := by
    rw [← Sym2.toFinset_mk_eq, actualEdge_endpoints]
  simpa only [actualEdge_endpoints,heq] using h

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

/-- At every vertex other than the two chord endpoints, a chain supported
only on boundary edges and that chord induces a single actual face color. -/
theorem CyclicBoundaryOwnerWalk.actualFace_coeffs_constant_at_site
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (coeff : VoronoiFace centers → ZMod 2) (cycle : ActualEdge centers → ZMod 2)
    (hfill : (∑ f, coeff f • actualEdgeFaceBoundary f) = cycle)
    (chord : ActualEdge centers)
    (hsupport : ∀ e, e.val.toFinset ∉ model.boundaryEdges → e.val ≠ chord.val → cycle e = 0)
    (v : Fin m) (hvChord : v ∉ chord.val) :
    ∀ f g : VoronoiFace centers, v ∈ f.val → v ∈ g.val → coeff f = coeff g := by
  classical
  apply model.actualFace_labels_at_vertex hnoThree hnoFour hnoBoundary coeff v
  intro a f g hadj hvf haf hvg hag
  let e : ActualEdge centers := ⟨s(v,a), by simpa only [SimpleGraph.mem_edgeSet] using hadj⟩
  have hfe : e.val ∈ f.linkTriangle.edges :=
    (f.linkTriangle_edge v a).mpr ⟨hadj.ne,hvf,haf⟩
  have hge : e.val ∈ g.linkTriangle.edges :=
    (g.linkTriangle_edge v a).mpr ⟨hadj.ne,hvg,hag⟩
  have hnotChord : e.val ≠ chord.val := by
    intro he
    apply hvChord
    rw [← he]
    simp [e]
  have hcount := model.actualEdge_face_count hnoThree hnoFour hnoBoundary e
  by_cases hboundary : e.val.toFinset ∈ model.boundaryEdges
  · have hone : (Finset.univ.filter (fun f : VoronoiFace centers =>
        e.val ∈ f.linkTriangle.edges)).card = 1 := by simpa [hboundary] using hcount
    obtain ⟨q,hq,hunique⟩ := Finset.card_eq_one_iff_existsUnique.mp hone
    have hf : f ∈ Finset.univ.filter (fun f : VoronoiFace centers =>
        e.val ∈ f.linkTriangle.edges) := by simp [hfe]
    have hg : g ∈ Finset.univ.filter (fun f : VoronoiFace centers =>
        e.val ∈ f.linkTriangle.edges) := by simp [hge]
    exact congrArg coeff ((hunique f hf).trans (hunique g hg).symm)
  · have htwo : (Finset.univ.filter (fun f : VoronoiFace centers =>
        e.val ∈ f.linkTriangle.edges)).card = 2 := by simpa [hboundary] using hcount
    exact actualFace_coeff_agree_on_twoface_edge coeff cycle hfill e htwo
      (hsupport e hboundary hnotChord) f g hfe hge

/-- An actual edge cannot join differently colored sites away from the
chord endpoints; the common incident face keeps the real edge identity. -/
theorem CyclicBoundaryOwnerWalk.actualAdjacent_sites_same_side
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (coeff : VoronoiFace centers → ZMod 2) (cycle : ActualEdge centers → ZMod 2)
    (hfill : (∑ f, coeff f • actualEdgeFaceBoundary f) = cycle)
    (chord : ActualEdge centers)
    (hsupport : ∀ e, e.val.toFinset ∉ model.boundaryEdges → e.val ≠ chord.val → cycle e = 0)
    (v w : Fin m) (hvChord : v ∉ chord.val) (hwChord : w ∉ chord.val)
    (hadj : (actualLinkSkeleton centers).Adj v w)
    (f g : VoronoiFace centers) (hvf : v ∈ f.val) (hwg : w ∈ g.val) :
    coeff f = coeff g := by
  obtain ⟨q,hvq,hwq⟩ := model.actualLink_edge_has_face hnoThree hnoFour hnoBoundary v w hadj
  have hvq' : v ∈ q.val := by simpa only [q.linkTriangle_vertices] using hvq
  have hwq' : w ∈ q.val := by simpa only [q.linkTriangle_vertices] using hwq
  have hv := model.actualFace_coeffs_constant_at_site hnoThree hnoFour hnoBoundary
    coeff cycle hfill chord hsupport v hvChord f q hvf hvq'
  have hw := model.actualFace_coeffs_constant_at_site hnoThree hnoFour hnoBoundary
    coeff cycle hfill chord hsupport w hwChord q g hwq' hwg
  exact hv.trans hw

end
end DiskCovering.N16.Lower.Classification
