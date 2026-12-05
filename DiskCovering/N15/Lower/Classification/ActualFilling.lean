module

public import DiskCovering.N15.Lower.Classification.DirectedBoundary
public import DiskCovering.Geometry.UnitDiskVoronoi.FiniteFilling

@[expose] public section

/-!
Unique F₂ filling on the complete actual N15 Voronoi skeleton.

The reused face-boundary independence and closedness lemmas are genuinely
cardinality-polymorphic.  The N16 `CyclicBoundaryOwnerWalk16` record is not
used: it contains a different radius and a boundary lower bound of eleven.
Connectivity and Euler are instead supplied by this same real N15 cover.
-/

namespace DiskCovering.N15.Classification

open DiskCovering.UnitDiskVoronoi
open DiskCovering.FiniteCycleFilling
open scoped BigOperators Classical

noncomputable section

namespace ActualBoundaryData

variable {ρ : ℝ} (D : ActualBoundaryData ρ)

abbrev Skeleton := UnitDiskVoronoi.actualLinkSkeleton D.prepared.center
abbrev ActualEdge := UnitDiskVoronoi.ActualEdge D.prepared.center

abbrev edgeBoundary := @UnitDiskVoronoi.actualEdgeFaceBoundary D.prepared.m D.prepared.center
abbrev edgeSource := @UnitDiskVoronoi.actualEdgeSrc D.prepared.m D.prepared.center
abbrev edgeTarget := @UnitDiskVoronoi.actualEdgeDst D.prepared.m D.prepared.center

theorem actualEdge_labelConnected : LabelConnected D.edgeSource D.edgeTarget := by
  intro label hedge u v
  have hstep (a b : Fin D.prepared.m) (h : D.Skeleton.Adj a b) : label a = label b := by
    let e : D.ActualEdge := ⟨s(a, b), by simpa only [SimpleGraph.mem_edgeSet] using h⟩
    have he : s(D.edgeSource e, D.edgeTarget e) = s(a, b) := UnitDiskVoronoi.actualEdge_endpoints e
    rcases Sym2.eq_iff.mp he with ⟨hsrc, hdst⟩ | ⟨hsrc, hdst⟩
    · simpa only [hsrc, hdst] using hedge e
    · simpa only [hsrc, hdst] using (hedge e).symm
  have : NeZero D.prepared.m := ⟨Nat.ne_of_gt D.prepared.positive⟩
  have hreach := voronoiDualGraph_reachable D.prepared.center D.prepared.normalized u v
  induction hreach with
  | refl => rfl
  | tail hpath hadj ih => exact ih.trans (hstep _ _ hadj)

theorem actualFaceBoundary_independent : LinearIndependent (ZMod 2) D.edgeBoundary :=
  UnitDiskVoronoi.actualFaceBoundary_independent D.prepared.general_position.injective
    D.prepared.general_position.no_three D.prepared.general_position.no_four
    D.prepared.general_position.no_boundary_three

theorem actualFaceBoundary_closed (f : D.ActualFace) :
    (incidence D.edgeSource D.edgeTarget).mulVecLin (D.edgeBoundary f) = 0 :=
  UnitDiskVoronoi.actualFaceBoundary_closed D.prepared.general_position.no_three f

theorem actualSkeleton_euler :
    Fintype.card D.ActualFace + Fintype.card (Fin D.prepared.m) =
      Fintype.card D.ActualEdge + 1 := by
  have h := D.actual_euler
  change (D.prepared.m : ℤ) - ((voronoiEdges D.prepared.center).card : ℤ) +
    ((voronoiFaces D.prepared.center).card : ℤ) = 1 at h
  have hE := UnitDiskVoronoi.actualLink_skeleton_edge_card D.prepared.center
  have hF := UnitDiskVoronoi.actualLink_face_card D.prepared.center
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
    UnitDiskVoronoi.actualEdge_ne D.actualEdge_labelConnected D.edgeBoundary
    D.actualFaceBoundary_independent D.actualFaceBoundary_closed
    D.actualSkeleton_euler cycle hcycle

end ActualBoundaryData

end
end DiskCovering.N15.Classification
