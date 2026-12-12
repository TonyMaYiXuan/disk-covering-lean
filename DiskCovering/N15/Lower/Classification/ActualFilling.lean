module

public import DiskCovering.N15.Lower.Classification.DirectedBoundary
public import DiskCovering.Geometry.UnitDiskVoronoi.FiniteFilling

@[expose] public section

/-!
Unique F₂ filling on the complete actual N15 Voronoi skeleton.

The reused face-boundary independence and closedness lemmas are genuinely
cardinality-polymorphic.  The boundary lower bound of eleven centers is not
used: this fifteen-disk case supplies connectivity and Euler directly from its
Connectivity and Euler are instead supplied by this same real N15 cover.
-/

namespace DiskCovering.N15.Lower.Classification

open Geometry.UnitDiskVoronoi
open Geometry.FiniteComplex.FiniteCycleFilling
open scoped BigOperators Classical

noncomputable section

namespace ActualBoundaryData

variable {ρ : ℝ} (D : ActualBoundaryData ρ)

abbrev Skeleton := Geometry.UnitDiskVoronoi.actualLinkSkeleton D.prepared.center
abbrev ActualEdge := Geometry.UnitDiskVoronoi.ActualEdge D.prepared.center

abbrev edgeBoundary := @Geometry.UnitDiskVoronoi.actualEdgeFaceBoundary D.prepared.m D.prepared.center
abbrev edgeSource := @Geometry.UnitDiskVoronoi.actualEdgeSrc D.prepared.m D.prepared.center
abbrev edgeTarget := @Geometry.UnitDiskVoronoi.actualEdgeDst D.prepared.m D.prepared.center

theorem actualEdge_labelConnected : LabelConnected D.edgeSource D.edgeTarget := by
  intro label hedge u v
  have hstep (a b : Fin D.prepared.m) (h : D.Skeleton.Adj a b) : label a = label b := by
    let e : D.ActualEdge := ⟨s(a, b), by simpa only [SimpleGraph.mem_edgeSet] using h⟩
    have he : s(D.edgeSource e, D.edgeTarget e) = s(a, b) := Geometry.UnitDiskVoronoi.actualEdge_endpoints e
    rcases Sym2.eq_iff.mp he with ⟨hsrc, hdst⟩ | ⟨hsrc, hdst⟩
    · simpa only [hsrc, hdst] using hedge e
    · simpa only [hsrc, hdst] using (hedge e).symm
  have : NeZero D.prepared.m := ⟨Nat.ne_of_gt D.prepared.positive⟩
  have hreach := voronoiDualGraph_reachable D.prepared.center D.prepared.normalized u v
  induction hreach with
  | refl => rfl
  | tail hpath hadj ih => exact ih.trans (hstep _ _ hadj)

theorem actualFaceBoundary_independent : LinearIndependent (ZMod 2) D.edgeBoundary :=
  Geometry.UnitDiskVoronoi.actualFaceBoundary_independent D.prepared.general_position.injective
    D.prepared.general_position.no_three D.prepared.general_position.no_four
    D.prepared.general_position.no_boundary_three

theorem actualFaceBoundary_closed (f : D.ActualFace) :
    (incidence D.edgeSource D.edgeTarget).mulVecLin (D.edgeBoundary f) = 0 :=
  Geometry.UnitDiskVoronoi.actualFaceBoundary_closed D.prepared.general_position.no_three f

theorem actualSkeleton_euler :
    Fintype.card D.ActualFace + Fintype.card (Fin D.prepared.m) =
      Fintype.card D.ActualEdge + 1 := by
  have h := D.actual_euler
  change (D.prepared.m : ℤ) - ((voronoiEdges D.prepared.center).card : ℤ) +
    ((voronoiFaces D.prepared.center).card : ℤ) = 1 at h
  have hE := Geometry.UnitDiskVoronoi.actualLink_skeleton_edge_card D.prepared.center
  have hF := Geometry.UnitDiskVoronoi.actualLink_face_card D.prepared.center
  simp only [Nat.card_eq_fintype_card] at hE
  rw [hE, hF]
  simp only [Fintype.card_fin]
  omega

/-- Every closed edge chain of the actual prepared cover has one unique
filling by the same complete actual three-owner face set. -/
theorem actualCycle_existsUnique_filling
    (cycle : D.ActualEdge → ZMod 2)
    (hcycle : (incidence D.edgeSource D.edgeTarget).mulVecLin cycle = 0) :
    ∃! coeff : D.ActualFace → ZMod 2,
      (∑ f, coeff f • D.edgeBoundary f) = cycle := by
  classical
  have : Nonempty (Fin D.prepared.m) := ⟨⟨0, D.prepared.positive⟩⟩
  apply existsUnique_cycle_filling D.edgeSource D.edgeTarget
    Geometry.UnitDiskVoronoi.actualEdge_ne D.actualEdge_labelConnected D.edgeBoundary
    D.actualFaceBoundary_independent D.actualFaceBoundary_closed
    D.actualSkeleton_euler cycle hcycle

end ActualBoundaryData

end
end DiskCovering.N15.Lower.Classification
