module

public import DiskCovering.N27.Lower.Classification.PhysicalSupports
public import DiskCovering.Geometry.UnitDiskVoronoi.FiniteComplex
public import DiskCovering.Geometry.FiniteComplex.FiniteLink
public import DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIndependence
public import DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling

@[expose] public section

/-!
Original Voronoi edge chains and their actual face fillings over F₂.
The source uses original unordered site pairs and original three-site faces.
Free-edge independence and the actual Euler equation give the unique filling
of every closed chain, without a planar-region or supplied mesh hypothesis.
-/

namespace DiskCovering.N27.Lower.Classification.ActualFaceGeometry
open DiskCovering.Geometry.Basic (BoundaryCircumcenter FourPointCocircular PerturbationCurve)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 0

abbrev Face.linkTriangle {m : ℕ} {centers : Fin m → Point}
    (f : Face centers) : Triangle (Fin m) :=
  DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.linkTriangle f

theorem Face.linkTriangle_vertices {m : ℕ} {centers : Fin m → Point}
    (f : Face centers) : f.linkTriangle.vertices = f.val :=
  DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.linkTriangle_vertices f

theorem Face.linkTriangle_edge {m : ℕ} {centers : Fin m → Point}
    (f : Face centers) (i j : Fin m) :
    s(i,j) ∈ f.linkTriangle.edges ↔ i ≠ j ∧ i ∈ f.val ∧ j ∈ f.val :=
  DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.linkTriangle_edge f i j

/-- A real triangular face contributes either zero or exactly two edges at
a chosen actual site. -/
theorem Face.local_edge_card {m : ℕ} {centers : Fin m → Point}
    (f : Face centers) (v : Fin m) :
    (Finset.univ.filter (fun e : Sym2 (Fin m) => v ∈ e ∧ e ∈ f.linkTriangle.edges)).card = 0 ∨
      (Finset.univ.filter (fun e : Sym2 (Fin m) => v ∈ e ∧ e ∈ f.linkTriangle.edges)).card = 2 := by
  classical
  have heq : (Finset.univ.filter (fun e : Sym2 (Fin m) => v ∈ e ∧ e ∈ f.linkTriangle.edges)) =
      f.linkTriangle.edges.filter (fun e => v ∈ e) := by
    ext e
    simp [and_comm]
  rw [heq]
  by_cases hv : v ∈ f.val
  · have h01 : f.labels 0 ≠ f.labels 1 := f.labels.injective.ne (by decide)
    have h02 : f.labels 0 ≠ f.labels 2 := f.labels.injective.ne (by decide)
    have h12 : f.labels 1 ≠ f.labels 2 := f.labels.injective.ne (by decide)
    rcases (f.mem_iff_labels v).mp hv with rfl | rfl | rfl
    all_goals right
    all_goals simp [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.linkTriangle, DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.edges, Finset.filter_insert,
      Finset.filter_singleton, Sym2.mem_iff, 
      h01, h02, h12, Ne.symm h01, Ne.symm h02, Ne.symm h12]
  · left
    apply Finset.card_eq_zero.mpr
    ext e
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro he hv_e
    apply hv
    rw [← f.linkTriangle_vertices]
    exact f.linkTriangle.edge_endpoint_mem he hv_e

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
    (f : Face centers) (e : ActualEdge centers) : ZMod 2 :=
  if e.val ∈ f.linkTriangle.edges then 1 else 0

/-- Free edges are selected from the original graph edge set, retaining
their identities as actual unordered site pairs. -/
theorem actualFaceBoundary_independent {m : ℕ} {centers : Fin m → Point}
    (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      DiskCovering.Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k)) :
    LinearIndependent (ZMod 2) (@actualEdgeFaceBoundary m centers) := by
  classical
  apply DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIndependence.boundaries_linearIndependent
    (fun f : Face centers => fun e : ActualEdge centers =>
      e.val ∈ f.linkTriangle.edges)
  intro faces hne
  obtain ⟨e,he⟩ := actualLink_faces_free hinj hnoThree hnoFour hnoBoundary faces hne
  obtain ⟨f,hf⟩ := Finset.card_pos.mp (by
    rw [he]
    decide : 0 < (faces.filter (fun f => e ∈ f.linkTriangle.edges)).card)
  have hfe := (Finset.mem_filter.mp hf).2
  have hedge : e ∈ (actualLinkSkeleton centers).edgeSet :=
    (f.linkTriangle.valid_iff_edges_subset (actualLinkSkeleton centers)).mp
      (f.linkTriangle_valid hnoThree) e hfe
  exact ⟨⟨e,hedge⟩,he⟩

/-- The actual edge subtype and the generic triangle edge set give the
same local count, because every triangle edge is an actual skeleton edge. -/
theorem actualFace_local_edge_card {m : ℕ} {centers : Fin m → Point}
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      DiskCovering.Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (f : Face centers) (v : Fin m) :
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
      DiskCovering.Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (f : Face centers) :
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

end
end DiskCovering.N27.Lower.Classification.ActualFaceGeometry

namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ActualFaceGeometry DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling
open scoped BigOperators Classical
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

theorem actualEdge_labelConnected :
    LabelConnected (@actualEdgeSrc C.siteCount C.centers)
      (@actualEdgeDst C.siteCount C.centers) := by
  intro label hedge u v
  have hstep (a b : Fin C.siteCount) (h : (actualLinkSkeleton C.centers).Adj a b) :
      label a = label b := by
    let e : ActualEdge C.centers :=
      ⟨s(a, b), by simpa only [SimpleGraph.mem_edgeSet] using h⟩
    have heq : s(actualEdgeSrc e, actualEdgeDst e) = s(a, b) := actualEdge_endpoints e
    rcases Sym2.eq_iff.mp heq with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · simpa only [hs, ht] using hedge e
    · simpa only [hs, ht] using (hedge e).symm
  let : NeZero C.siteCount := ⟨ne_of_gt C.prepared.positive⟩
  have hreach := voronoiDualGraph_reachable C.centers C.prepared.normalized u v
  induction hreach with
  | refl => rfl
  | tail hpath hadj ih => exact ih.trans (hstep _ _ hadj)

theorem actualEdge_euler :
    Fintype.card C.Face + Fintype.card (Fin C.siteCount) =
      Fintype.card (ActualEdge C.centers) + 1 := by
  have he := actualLink_skeleton_edge_card C.centers
  have hf := actualLink_face_card C.centers
  have hEuler := C.actual_euler
  simp only [Nat.card_eq_fintype_card] at he
  simp only [Fintype.card_fin]
  change Fintype.card (DiskCovering.N27.Lower.Classification.ActualFaceGeometry.Face C.centers) + C.siteCount =
    Fintype.card (actualLinkSkeleton C.centers).edgeSet + 1
  rw [he, hf]
  omega

/-- Every actual closed edge chain has a UNIQUE filling by actual faces.
All hypotheses are discharged by this same prepared competitor. -/
theorem actualCycle_existsUnique_filling (cycle : ActualEdge C.centers → ZMod 2)
    (hcycle : (incidence (@actualEdgeSrc C.siteCount C.centers)
      (@actualEdgeDst C.siteCount C.centers)).mulVecLin cycle = 0) :
    ∃! coeff : C.Face → ZMod 2,
      (∑ f, coeff f • actualEdgeFaceBoundary f) = cycle := by
  let : Nonempty (Fin C.siteCount) := ⟨⟨0, C.prepared.positive⟩⟩
  exact existsUnique_cycle_filling (@actualEdgeSrc C.siteCount C.centers)
    (@actualEdgeDst C.siteCount C.centers) actualEdge_ne C.actualEdge_labelConnected
    actualEdgeFaceBoundary
    (actualFaceBoundary_independent C.prepared.general_position.injective
      C.prepared.general_position.no_three C.prepared.general_position.no_four
      C.prepared.general_position.no_boundary_three)
    (actualFaceBoundary_closed C.prepared.general_position.no_three)
    C.actualEdge_euler cycle hcycle

def blockCycleEdge (i : Fin C.boundaryCycleOfBlock.length) : ActualEdge C.centers :=
  ⟨s(C.boundaryCycleOfBlock.vertex i,
      C.boundaryCycleOfBlock.vertex (finRotate C.boundaryCycleOfBlock.length i)),
    by simpa only [SimpleGraph.mem_edgeSet, actualLinkSkeleton, voronoiDualGraph] using
      C.blockBoundary_adjacent (C.boundaryCycleOfBlock.edge_mem i)⟩

def blockCycleChain (e : ActualEdge C.centers) : ZMod 2 :=
  ∑ i : Fin C.boundaryCycleOfBlock.length, if C.blockCycleEdge i = e then 1 else 0

theorem blockCycleEdge_incidence (v : Fin C.siteCount)
    (i : Fin C.boundaryCycleOfBlock.length) :
    incidence (@actualEdgeSrc C.siteCount C.centers)
        (@actualEdgeDst C.siteCount C.centers) v (C.blockCycleEdge i) =
      (if v = C.boundaryCycleOfBlock.vertex i then 1 else 0) +
        (if v = C.boundaryCycleOfBlock.vertex
          (finRotate C.boundaryCycleOfBlock.length i) then 1 else 0) := by
  unfold incidence
  simp only [actualEdge_mem]
  have hne := (C.blockBoundary_adjacent (C.boundaryCycleOfBlock.edge_mem i)).1
  simp only [blockCycleEdge, Sym2.mem_iff]
  by_cases hleft : v = C.boundaryCycleOfBlock.vertex i <;>
    by_cases hright : v = C.boundaryCycleOfBlock.vertex
      (finRotate C.boundaryCycleOfBlock.length i) <;>
    simp only [hleft, hright, hne, Ne.symm hne, or_true, or_false,
      ite_true, ite_false, add_zero, zero_add]

theorem blockCycleChain_closed :
    (incidence (@actualEdgeSrc C.siteCount C.centers)
      (@actualEdgeDst C.siteCount C.centers)).mulVecLin C.blockCycleChain = 0 := by
  funext v
  have hsum : ((incidence (@actualEdgeSrc C.siteCount C.centers)
      (@actualEdgeDst C.siteCount C.centers)).mulVecLin C.blockCycleChain) v =
      ∑ i : Fin C.boundaryCycleOfBlock.length,
        incidence (@actualEdgeSrc C.siteCount C.centers)
          (@actualEdgeDst C.siteCount C.centers) v (C.blockCycleEdge i) := by
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, blockCycleChain]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp
  change ((incidence (@actualEdgeSrc C.siteCount C.centers)
    (@actualEdgeDst C.siteCount C.centers)).mulVecLin C.blockCycleChain) v = 0
  rw [hsum]
  simp_rw [C.blockCycleEdge_incidence]
  rw [Finset.sum_add_distrib]
  have hrotate := Equiv.sum_comp (finRotate C.boundaryCycleOfBlock.length)
    (fun i => if v = C.boundaryCycleOfBlock.vertex i then (1 : ZMod 2) else 0)
  rw [hrotate]
  let a : ZMod 2 := ∑ i : Fin C.boundaryCycleOfBlock.length,
    if v = C.boundaryCycleOfBlock.vertex i then 1 else 0
  change a + a = 0
  calc
    a + a = a + -a := congrArg (a + ·) (ZMod.neg_eq_self_mod_two a).symm
    _ = 0 := add_neg_cancel a

theorem blockCycle_unique_actual_filling :
    ∃! coeff : C.Face → ZMod 2,
      (∑ f, coeff f • actualEdgeFaceBoundary f) = C.blockCycleChain :=
  C.actualCycle_existsUnique_filling C.blockCycleChain C.blockCycleChain_closed



end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
