module

public import DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIndependence
public import DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling
public import DiskCovering.N20.Lower.Classification.SupportedCycle.ActualFaceLinks
public import DiskCovering.Geometry.Basic.PreparedCover

@[expose] public section

/-! Unique F₂ filling on the full actual Voronoi graph. Its independence,
connectivity and Euler cardinality are all proved from the prepared cover. -/

namespace DiskCovering.N20.Lower.Classification.SupportedCycle
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular PerturbationCurve PreparedCover)
open Geometry.UnitDiskVoronoi Geometry.FiniteComplex.FiniteLinkEuler Geometry.FiniteComplex.FiniteCycleFilling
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
    (f : ActualFace centers) (e : ActualEdge centers) : ZMod 2 :=
  if e.val ∈ f.linkTriangle.edges then 1 else 0

/-- Free edges are selected from the original graph edge set, retaining
their identities as actual unordered site pairs. -/
theorem actualFaceBoundary_independent {m : ℕ} {centers : Fin m → Point}
    (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k)) :
    LinearIndependent (ZMod 2) (@actualEdgeFaceBoundary m centers) := by
  classical
  apply Geometry.FiniteComplex.FiniteBoundaryIndependence.boundaries_linearIndependent
    (fun f : ActualFace centers => fun e : ActualEdge centers =>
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
      Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (f : ActualFace centers) (v : Fin m) :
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
      Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (f : ActualFace centers) :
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


/-- Connectivity uses the original clipped Voronoi cells, not a supplied
connected graph certificate. -/
theorem actualEdge_labelConnected {N : ℕ} {r : ℝ} (C : PreparedCover N r) :
    LabelConnected (@actualEdgeSrc C.m C.center) (@actualEdgeDst C.m C.center) := by
  intro label hedge u v
  have hstep (a b : Fin C.m) (h : (actualLinkSkeleton C.center).Adj a b) :
      label a = label b := by
    let e : ActualEdge C.center :=
      ⟨s(a,b),by simpa only [SimpleGraph.mem_edgeSet] using h⟩
    have heq : s(actualEdgeSrc e,actualEdgeDst e) = s(a,b) := actualEdge_endpoints e
    rcases Sym2.eq_iff.mp heq with ⟨hsrc,hdst⟩ | ⟨hsrc,hdst⟩
    · simpa only [hsrc,hdst] using hedge e
    · simpa only [hsrc,hdst] using (hedge e).symm
  let : NeZero C.m := ⟨C.positive.ne'⟩
  have hreach := voronoiDualGraph_reachable C.center C.normalized u v
  induction hreach with
  | refl => rfl
  | tail hpath hadj ih => exact ih.trans (hstep _ _ hadj)

def actualEdge_siteSet {m : ℕ} {c : Fin m → Point} (e : ActualEdge c) :
    ↥(voronoiEdges c) := by
  refine ⟨e.val.toFinset,?_⟩
  rw [← actualEdge_endpoints e,Sym2.toFinset_mk_eq]
  exact (pair_mem_voronoiEdges_iff c _ _).2 (actualEdge_adj e)

theorem actualEdge_siteSet_bijective {m : ℕ} (c : Fin m → Point) :
    Function.Bijective (@actualEdge_siteSet m c) := by
  constructor
  · intro e d he
    apply Subtype.ext
    exact sym2SiteSet_injective (congrArg Subtype.val he)
  · intro q
    have hcard := ((mem_voronoiEdges_iff c q.val).mp q.property).1
    obtain ⟨i,j,hij,hq⟩ := Finset.card_eq_two.mp hcard
    have hadj : voronoiDualGraph c i j := by
      apply (pair_mem_voronoiEdges_iff c i j).mp
      simpa only [hq] using q.property
    let e : ActualEdge c :=
      ⟨s(i,j), by
        rw [SimpleGraph.mem_edgeSet]
        exact hadj⟩
    refine ⟨e,Subtype.ext ?_⟩
    change (s(i,j)).toFinset = q.val
    rw [Sym2.toFinset_mk_eq,hq]

theorem actualEdge_card {m : ℕ} (c : Fin m → Point) :
    Fintype.card (ActualEdge c) = (voronoiEdges c).card := by
  calc
    _ = Fintype.card ↥(voronoiEdges c) := Fintype.card_congr
      (Equiv.ofBijective actualEdge_siteSet (actualEdge_siteSet_bijective c))
    _ = _ := Fintype.card_coe _

theorem actualFace_card {m : ℕ} (c : Fin m → Point) :
    Fintype.card (ActualFace c) = (voronoiFaces c).card := Fintype.card_coe _

/-- An arbitrary closed chain on actual edges has a unique subfamily of
actual faces. None of the existence, uniqueness or Euler premises is an
extra assumption on the prepared cover. -/
theorem actual_cycle_existsUnique_filling {N : ℕ} {r : ℝ} (C : PreparedCover N r)
    (cycle : ActualEdge C.center → ZMod 2)
    (hcycle : (incidence (@actualEdgeSrc C.m C.center)
      (@actualEdgeDst C.m C.center)).mulVecLin cycle = 0) :
    ∃! coeff : ActualFace C.center → ZMod 2,
      (∑ f, coeff f • actualEdgeFaceBoundary f) = cycle := by
  let : Nonempty (Fin C.m) := ⟨⟨0,C.positive⟩⟩
  apply existsUnique_cycle_filling (@actualEdgeSrc C.m C.center)
    (@actualEdgeDst C.m C.center) actualEdge_ne
    (actualEdge_labelConnected C) actualEdgeFaceBoundary
    (actualFaceBoundary_independent C.general_position.injective
      C.general_position.no_three C.general_position.no_four
      C.general_position.no_boundary_three)
    (actualFaceBoundary_closed C.general_position.no_three) ?_ cycle hcycle
  rw [actualEdge_card,actualFace_card,Fintype.card_fin]
  have hEuler := C.euler
  change (C.m : ℤ)-((voronoiEdges C.center).card : ℤ)+
    ((voronoiFaces C.center).card : ℤ)=1 at hEuler
  omega

/-- On an edge not in the prescribed boundary, its two incident faces
carry equal coefficients. This is the local propagation step used to
remove every outer-owner link from a purely inner filling. -/
theorem filling_coeff_equal_across_edge {m : ℕ} {c : Fin m → Point}
    (coeff : ActualFace c → ZMod 2) (cycle : ActualEdge c → ZMod 2)
    (hfill : (∑ f, coeff f • actualEdgeFaceBoundary f)=cycle)
    (e : ActualEdge c) (f g : ActualFace c) (hfg : f ≠ g)
    (hincident : ∀ h : ActualFace c,
      e.val ∈ h.linkTriangle.edges ↔ h=f ∨ h=g)
    (he : cycle e=0) : coeff f=coeff g := by
  have h := congrFun hfill e
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,actualEdgeFaceBoundary] at h
  simp_rw [hincident] at h
  have hsum : (∑ h : ActualFace c, coeff h*(if h=f ∨ h=g then 1 else 0)) =
      coeff f+coeff g := by
    simp_rw [mul_ite,mul_one,mul_zero]
    rw [← Finset.sum_filter]
    have hset : Finset.univ.filter (fun h : ActualFace c => h=f ∨ h=g)={f,g} := by
      ext h
      simp
    rw [hset]
    simp [hfg]
  rw [hsum,he] at h
  have hneg := eq_neg_of_add_eq_zero_left h
  simpa only [ZMod.neg_eq_self_mod_two] using hneg

theorem filling_coeff_zero_at_boundary_edge {m : ℕ} {c : Fin m → Point}
    (coeff : ActualFace c → ZMod 2) (cycle : ActualEdge c → ZMod 2)
    (hfill : (∑ f, coeff f • actualEdgeFaceBoundary f)=cycle)
    (e : ActualEdge c) (f : ActualFace c)
    (hincident : ∀ h : ActualFace c,e.val ∈ h.linkTriangle.edges ↔ h=f)
    (he : cycle e=0) : coeff f=0 := by
  have h := congrFun hfill e
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,actualEdgeFaceBoundary] at h
  simp_rw [hincident,mul_ite,mul_one,mul_zero] at h
  simpa only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,he] using h

end
end DiskCovering.N20.Lower.Classification.SupportedCycle
