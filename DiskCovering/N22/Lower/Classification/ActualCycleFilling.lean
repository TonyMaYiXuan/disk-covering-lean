module

public import DiskCovering.Geometry.UnitDiskVoronoi.FaceChains
public import DiskCovering.N22.Lower.Classification.ActualSkeleton
public import DiskCovering.N22.Lower.Classification.StarAngles

@[expose] public section

/-! Every closed edge chain in the real restricted Voronoi skeleton has a
unique filling by actual faces.  This is obtained from the proved Euler
count and the proved free-edge property; the filling is not certificate data.
-/

namespace DiskCovering.N22.Lower.Classification
open Geometry.Basic (length)

open Geometry.UnitDiskVoronoi Geometry.FiniteComplex.FiniteLinkEuler Geometry.FiniteComplex.FiniteCycleFilling Geometry.Rod.FiniteDirectedCycles Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section

export Geometry.UnitDiskVoronoi (ActualEdge actualEdgeSrc actualEdgeDst actualEdge_endpoints actualEdge_adj actualEdge_ne actualEdge_mem actualEdgeFaceBoundary actualFaceBoundary_independent actualFace_local_edge_card actualFaceBoundary_closed)

namespace StrictVoronoiCover

variable (D : StrictVoronoiCover)

theorem actualEdge_labelConnected :
    LabelConnected (@actualEdgeSrc D.m D.center) (@actualEdgeDst D.m D.center) := by
  intro label hedge u v
  have hstep (a b : Fin D.m) (h : (actualLinkSkeleton D.center).Adj a b) :
      label a=label b := by
    let e : ActualEdge D.center :=
      ⟨s(a,b), by simpa only [SimpleGraph.mem_edgeSet] using h⟩
    have heq : s(actualEdgeSrc e, actualEdgeDst e)=s(a,b) := actualEdge_endpoints e
    rcases Sym2.eq_iff.mp heq with ⟨hsrc,hdst⟩ | ⟨hsrc,hdst⟩
    · simpa only [hsrc,hdst] using hedge e
    · simpa only [hsrc,hdst] using (hedge e).symm
  let : NeZero D.m := ⟨ne_of_gt D.positive⟩
  have hreach := voronoiDualGraph_reachable D.center D.base.normalized u v
  induction hreach with
  | refl => rfl
  | tail hpath hadj ih => exact ih.trans (hstep _ _ hadj)

theorem actualCycle_existsUnique_filling
    (cycle : ActualEdge D.center → ZMod 2)
    (hcycle : (incidence (@actualEdgeSrc D.m D.center)
      (@actualEdgeDst D.m D.center)).mulVecLin cycle=0) :
    ∃! coeff : D.Face → ZMod 2,
      (∑ f, coeff f • actualEdgeFaceBoundary f)=cycle := by
  let : Nonempty (Fin D.m) := ⟨⟨0,D.positive⟩⟩
  apply existsUnique_cycle_filling (@actualEdgeSrc D.m D.center)
    (@actualEdgeDst D.m D.center) actualEdge_ne D.actualEdge_labelConnected
    actualEdgeFaceBoundary
    (actualFaceBoundary_independent D.distinct D.prepared.general_position.no_three
      D.prepared.general_position.no_four D.prepared.general_position.no_boundary_three)
    (actualFaceBoundary_closed D.prepared.general_position.no_three) ?_ cycle hcycle
  have hEuler := D.actualLink_euler
  simp only [Nat.card_eq_fintype_card] at hEuler
  simpa only [add_comm] using hEuler

namespace ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

def skeletonEdge (i : Fin C.cycle.length) : ActualEdge D.center :=
  ⟨s(C.cycle.vertex i,C.cycle.vertex (finRotate C.cycle.length i)),
    by
      rw [SimpleGraph.mem_edgeSet]
      exact (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary_actual_edge D) _ (C.cycle.edge_mem i)⟩

def edgeUnitChain (i : Fin C.cycle.length) : ActualEdge D.center → ZMod 2 :=
  fun e => if e=C.skeletonEdge i then 1 else 0

def edgeChain : ActualEdge D.center → ZMod 2 := ∑ i, C.edgeUnitChain i

theorem edgeUnitChain_incidence (i : Fin C.cycle.length) (v : Fin D.m) :
    ((incidence (@actualEdgeSrc D.m D.center) (@actualEdgeDst D.m D.center)).mulVecLin
      (C.edgeUnitChain i)) v =
    (if v=C.cycle.vertex i then (1 : ZMod 2) else 0)+
      (if v=C.cycle.vertex (finRotate C.cycle.length i) then 1 else 0) := by
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, edgeUnitChain]
  rw [Finset.sum_eq_single (C.skeletonEdge i)]
  · simp only [ite_true, mul_one, incidence]
    have hmem : (v = actualEdgeSrc (C.skeletonEdge i) ∨ v = actualEdgeDst (C.skeletonEdge i)) ↔
        (v = C.cycle.vertex i ∨ v = C.cycle.vertex (finRotate C.cycle.length i)) := by
      rw [actualEdge_mem]
      change v ∈ s(C.cycle.vertex i,C.cycle.vertex (finRotate C.cycle.length i)) ↔ _
      exact Sym2.mem_iff
    simp only [hmem]
    have hne := ((Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary_simple D).1 _ (C.cycle.edge_mem i))
    by_cases hleft : v=C.cycle.vertex i
    · have hright : v≠C.cycle.vertex (finRotate C.cycle.length i) := by
        intro h
        exact hne (hleft.symm.trans h)
      simp only [ite_eq_left hleft, ite_eq_left (Or.inl hleft), ite_eq_right hright, add_zero]
    · by_cases hright : v=C.cycle.vertex (finRotate C.cycle.length i)
      · simp only [ite_eq_right hleft, ite_eq_left hright, ite_eq_left (Or.inr hright), zero_add]
      · simp only [ite_eq_right hleft, ite_eq_right hright,
          ite_eq_right (not_or.mpr ⟨hleft,hright⟩), add_zero]
  · intro e _ he
    simp [he]
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

theorem edgeChain_closed :
    (incidence (@actualEdgeSrc D.m D.center) (@actualEdgeDst D.m D.center)).mulVecLin
      C.edgeChain=0 := by
  rw [edgeChain, map_sum]
  funext v
  simp only [Finset.sum_apply, Pi.zero_apply, C.edgeUnitChain_incidence]
  rw [Finset.sum_add_distrib]
  have hrotate : (∑ i : Fin C.cycle.length,
      if v=C.cycle.vertex (finRotate C.cycle.length i) then (1 : ZMod 2) else 0)=
      ∑ i : Fin C.cycle.length, if v=C.cycle.vertex i then (1 : ZMod 2) else 0 := by
    exact Equiv.sum_comp (finRotate C.cycle.length)
      (fun i => if v=C.cycle.vertex i then (1 : ZMod 2) else 0)
  rw [hrotate]
  let z := ∑ i : Fin C.cycle.length, if v=C.cycle.vertex i then (1 : ZMod 2) else 0
  change z+z=0
  calc
    z+z = z+ -z := congrArg (z+·) (ZMod.neg_eq_self_mod_two z).symm
    _ = 0 := add_neg_cancel z

/-- The unique filling coefficients are attached to the actual face subtype.
No claim that all selected faces are III is hidden in this construction. -/
theorem existsUnique_actual_filling :
    ∃! coeff : D.Face → ZMod 2,
      (∑ f, coeff f • actualEdgeFaceBoundary f)=C.edgeChain :=
  D.actualCycle_existsUnique_filling C.edgeChain C.edgeChain_closed

def fillingCoeff : D.Face → ZMod 2 := Classical.choose C.existsUnique_actual_filling

theorem fillingCoeff_boundary :
    (∑ f, C.fillingCoeff f • actualEdgeFaceBoundary f)=C.edgeChain :=
  (Classical.choose_spec C.existsUnique_actual_filling).1

def fillingFaces : Finset D.Face := Finset.univ.filter (fun f => C.fillingCoeff f=1)

theorem fillingCoeff_zero_or_one (f : D.Face) :
    C.fillingCoeff f=0 ∨ C.fillingCoeff f=1 := by
  have hval := (C.fillingCoeff f).val_lt
  have hcases : (C.fillingCoeff f).val=0 ∨ (C.fillingCoeff f).val=1 := by omega
  rcases hcases with h | h
  · left
    apply ZMod.val_injective
    simpa using h
  · right
    apply ZMod.val_injective
    rw [ZMod.val_one_eq_one_mod]
    exact h

theorem fillingFaces_boundary :
    (∑ f∈C.fillingFaces, actualEdgeFaceBoundary f)=C.edgeChain := by
  rw [← C.fillingCoeff_boundary]
  rw [fillingFaces, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro f _
  rcases C.fillingCoeff_zero_or_one f with h | h <;> simp [h]

end ActualAngularCycle
end StrictVoronoiCover
end
end DiskCovering.N22.Lower.Classification
