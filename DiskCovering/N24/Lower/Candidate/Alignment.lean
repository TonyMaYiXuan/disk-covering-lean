module

public import DiskCovering.N24.Lower.Candidate.Variance
public import DiskCovering.N24.Lower.Candidate.AnchorChart

@[expose] public section

namespace DiskCovering.N24.Lower.Candidate
open Geometry.Basic (Rotation cross vsmul vsub)
open DiskCovering.Energy.Graph (divergence weightedForce)
open scoped BigOperators Matrix
noncomputable section

def nodeForce (z : Vertex → Point) (v : Vertex) : Point :=
  divergence (fun e => (edges e).1) (fun e => (edges e).2)
    (weightedForce edges criticalWeight z) v

theorem scalar_unique (a b : Vertex → ℝ) (ha : ∀ i : Anchor, a (Fin.castAdd 43 i) = b (Fin.castAdd 43 i))
    (hf : ∀ i : Fin 43,
      (∑ v, DiskCovering.Energy.Harmonic.DirichletResponse.laplacian edges criticalWeight (Fin.natAdd 15 i) v * a v) =
       ∑ v, DiskCovering.Energy.Harmonic.DirichletResponse.laplacian edges criticalWeight (Fin.natAdd 15 i) v * b v) : a=b := by
  let x := fun i : Fin 43 => a (Fin.natAdd 15 i)-b (Fin.natAdd 15 i)
  have hzero : groundMatrix.mulVec x = 0 := by
    funext i
    have h := sub_eq_zero.mpr (hf i)
    rw [← Finset.sum_sub_distrib] at h
    simp_rw [← mul_sub] at h
    rw [Fin.sum_univ_add] at h
    simpa [x,groundMatrix,DiskCovering.Energy.Harmonic.DirichletResponse.freeLaplacian,Matrix.mulVec,dotProduct,ha] using h
  have hx := ground_kernel x hzero
  funext v
  refine Fin.addCases ha (fun i => ?_) v
  exact sub_eq_zero.mp (congrFun hx i)

theorem harmonic_unique (a b : Vertex → Point) (ha : ∀ i : Anchor, a (Fin.castAdd 43 i) = b (Fin.castAdd 43 i))
    (hf : ∀ i : Fin 43, nodeForce a (Fin.natAdd 15 i) = nodeForce b (Fin.natAdd 15 i)) : a=b := by
  have hx := scalar_unique (fun i => (a i).1) (fun i => (b i).1) (fun i => congrArg Prod.fst (ha i))
    (fun i => by simpa only [DiskCovering.Energy.Harmonic.DirichletResponse.laplacian_action, nodeForce, divergence, weightedForce, vsmul, vsub] using congrArg Prod.fst (hf i))
  have hy := scalar_unique (fun i => (a i).2) (fun i => (b i).2) (fun i => congrArg Prod.snd (ha i))
    (fun i => by simpa only [DiskCovering.Energy.Harmonic.DirichletResponse.laplacian_action, nodeForce, divergence, weightedForce, vsmul, vsub] using congrArg Prod.snd (hf i))
  funext v
  exact Prod.ext (congrFun hx v) (congrFun hy v)

def seamRotation (a : ℝ) : Rotation :=
  let t := a-AnchorChart.initial (AnchorChart.rootAnchor 0)
  ⟨Real.cos t,Real.sin t,by nlinarith [Real.sin_sq_add_cos_sq t]⟩

def rootGaps := AnchorChart.gap AnchorChart.rootAnchor

theorem align_anchors (a : ℝ) (i : Anchor) :
    harmonic exactResponse (GapChart.lift a rootGaps) (Fin.castAdd 43 i) =
      (seamRotation a).apply (criticalNodes (Fin.castAdd 43 i)) := by
  rw [show harmonic exactResponse (GapChart.lift a rootGaps) (Fin.castAdd 43 i) = _
    from DiskCovering.Energy.Harmonic.DirichletResponse.realization_anchor exactResponse (GapChart.lift a rootGaps) i]
  rw [show criticalNodes (Fin.castAdd 43 i) = AnchorChart.rootAnchor i from by
    rw [← boundary_vertex i]
    exact witness_lookup (boundarySource i)]
  change AnchorChart.circle (GapChart.lift a rootGaps i) =
    (seamRotation a).apply (AnchorChart.rootAnchor i)
  rw [←AnchorChart.actual_angles]
  have he : GapChart.lift a rootGaps i = (a-AnchorChart.initial (AnchorChart.rootAnchor 0)) +
      AnchorChart.rootAngle i := by unfold AnchorChart.rootAngle GapChart.lift rootGaps; ring
  rw [he]
  apply Prod.ext <;> simp only [AnchorChart.circle,seamRotation,Geometry.Basic.Rotation.apply,Real.cos_add,Real.sin_add]

def FreeEquilibrium : Prop := ∀ i : Fin 43, nodeForce criticalNodes (Fin.natAdd 15 i) = (0,0)

def BoundaryEquilibrium : Prop := ∀ i : Anchor, cross (criticalNodes (Fin.castAdd 43 i))
    (nodeForce criticalNodes (Fin.castAdd 43 i)) = 0

theorem align_network (free : FreeEquilibrium) (a : ℝ) :
    harmonic exactResponse (GapChart.lift a rootGaps) = fun v => (seamRotation a).apply (criticalNodes v) := by
  apply harmonic_unique _ _ (align_anchors a)
  intro i
  have hf := free_reaction response_equation (GapChart.lift a rootGaps) i
  have hq := DiskCovering.Energy.Graph.Stationarity.weightedDivergence_rotation (seamRotation a) edges criticalWeight criticalNodes (Fin.natAdd 15 i)
  change nodeForce _ _ = (seamRotation a).apply (nodeForce criticalNodes (Fin.natAdd 15 i)) at hq
  rw [show nodeForce (harmonic exactResponse (GapChart.lift a rootGaps)) (Fin.natAdd 15 i) = (0,0) from hf,hq,free]
  simp [Geometry.Basic.Rotation.apply]

theorem root_tangent (free : FreeEquilibrium) (boundary : BoundaryEquilibrium) (a : ℝ) :
    TangentialBalance exactResponse (GapChart.lift a rootGaps) := by
  intro i
  let θ := GapChart.lift a rootGaps
  let v := Fin.castAdd 43 i
  change cross (AnchorChart.circle (θ i)) (nodeForce (harmonic exactResponse θ) v) = 0
  have ha : AnchorChart.circle (θ i) = (seamRotation a).apply (criticalNodes v) := by
    exact (DiskCovering.Energy.Harmonic.DirichletResponse.realization_anchor exactResponse θ i).symm.trans (align_anchors a i)
  have hq := DiskCovering.Energy.Graph.Stationarity.weightedDivergence_rotation (seamRotation a) edges criticalWeight criticalNodes v
  change nodeForce _ v = _ at hq
  rw [ha,align_network free a,hq,DiskCovering.Energy.Graph.Stationarity.rotation_cross]
  exact boundary i

theorem physical_radius_lower (free : FreeEquilibrium) (boundary : BoundaryEquilibrium)
    (whole : WholeSimplex exactResponse) {ρ : ℝ} (z : Physical ρ) : radius ≤ ρ :=
  sharpLower_of_exactResponse whole z rootGaps (seamRotation (z.turn 0))
    (fun i => (AnchorChart.root_gaps.1 i).2) AnchorChart.root_gaps.2
    (congrFun (align_network free _)) (root_tangent free boundary _)

end
end DiskCovering.N24.Lower.Candidate
