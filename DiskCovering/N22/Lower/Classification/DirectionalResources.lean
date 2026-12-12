module

public import DiskCovering.N22.Lower.Classification.ActualCapacity
public import DiskCovering.N22.Lower.Geometry.DirectionalMeasure
public import DiskCovering.Geometry.Rod.AngularSegment
public import DiskCovering.Geometry.Wheel.RelativeLiftAngle

@[expose] public section

/-! Actual owner-direction measures for radial endpoint pricing.
The union may be disconnected and the owner's supported edges need not be
consecutive.  The common G cap and every endpoint bound apply to this same
set and hence can safely be combined. -/

namespace DiskCovering.N22.Lower.Classification
open DiskCovering.Geometry.Basic (blend length vsmul)

open scoped BigOperators
open Set DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.VectorAngle DiskCovering.Geometry.Wheel.RelativeBoundaryAngle
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

def edgeDirections (i : Fin C.cycle.length) : Set ℝ :=
  {u | u ∈ Icc (0 : ℝ) 1 ∧ ∃ t «λ» : ℝ,
    0 ≤ t ∧ t ≤ 1 ∧ 0 < «λ» ∧
      blend t (C.edgeStart i) (C.edgeEnd i)=vsmul «λ» (boundaryPoint u)}

def ownerDirections (j : Fin C.K) : Set ℝ :=
  ⋃ i ∈ C.supportFiber j, C.edgeDirections i

def edgeWidth (i : Fin C.cycle.length) : ℝ :=
  DiskCovering.N22.Lower.Geometry.DirectionalMeasure.width (C.edgeDirections i)

def ownerWidth (j : Fin C.K) : ℝ :=
  DiskCovering.N22.Lower.Geometry.DirectionalMeasure.width (C.ownerDirections j)

theorem edgeDirections_subset (i : Fin C.cycle.length) :
    C.edgeDirections i ⊆ Icc (0 : ℝ) 1 := fun _ h => h.1

theorem ownerDirections_subset (j : Fin C.K) :
    C.ownerDirections j ⊆ Icc (0 : ℝ) 1 := by
  intro u hu
  obtain ⟨i, hi⟩ := mem_iUnion.mp hu
  obtain ⟨_, h⟩ := mem_iUnion.mp hi
  exact h.1

theorem one_le_sum_ownerWidth : 1 ≤ ∑ j, C.ownerWidth j := by
  apply DiskCovering.N22.Lower.Geometry.DirectionalMeasure.one_le_sum_widths C.ownerDirections C.ownerDirections_subset
  intro u hu
  obtain ⟨i,t,«λ»,ht0,ht1,«hλ»,hp⟩ :=
    C.covers_every_direction (boundaryPoint u) (boundaryPoint_sqNorm u)
  obtain ⟨j,hj⟩ := C.support_owner_used i
  refine ⟨j,mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨?_,?_⟩⟩⟩
  · exact (C.mem_supportFiber i j).2 hj.symm
  · exact ⟨hu,t,«λ»,ht0,ht1,«hλ»,hp⟩

theorem ownerWidth_nonneg (j : Fin C.K) : 0 ≤ C.ownerWidth j :=
  DiskCovering.N22.Lower.Geometry.DirectionalMeasure.width_nonneg _

theorem ownerWidth_le_sum_edges (j : Fin C.K) :
    C.ownerWidth j ≤ ∑ i ∈ C.supportFiber j, C.edgeWidth i :=
  DiskCovering.N22.Lower.Geometry.DirectionalMeasure.width_biUnion_le (C.supportFiber j) C.edgeDirections

theorem ownerWidth_le_sum_bounds (j : Fin C.K) (b : Fin C.cycle.length → ℝ)
    (hb : ∀ i ∈ C.supportFiber j, C.edgeWidth i ≤ b i) :
    C.ownerWidth j ≤ ∑ i ∈ C.supportFiber j, b i :=
  (C.ownerWidth_le_sum_edges j).trans (Finset.sum_le_sum hb)

/-- G bounds the measure of the whole actual union, regardless of how
many separated pieces its supported edges form. -/
theorem ownerWidth_le_repeated (j : Fin C.K) :
    C.ownerWidth j ≤ DiskCovering.N22.Lower.Residual.capacity .repeated ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner j)) := by
  let O := D.center (D.boundary.owner (C.usedOwner j))
  have hR : 0 ≤ 2*DiskCovering.N22.Lower.Residual.U := by norm_num [DiskCovering.N22.Lower.Residual.U]
  have hO : 2*DiskCovering.N22.Lower.Residual.U < length O := D.owner_length_gt_two_U _
  have hwidth : C.ownerWidth j ≤ DiskCovering.Geometry.CentralPatch.DiskRayCone.width O (2*DiskCovering.N22.Lower.Residual.U) := by
    apply DiskCovering.N22.Lower.Geometry.DirectionalMeasure.width_le_cap (C.ownerDirections_subset j)
      (DiskCovering.Geometry.CentralPatch.DiskRayCone.center_mem O) (DiskCovering.Geometry.CentralPatch.DiskRayCone.width_mem hR hO)
    intro u hu
    obtain ⟨i, hi⟩ := mem_iUnion.mp hu
    obtain ⟨hij,hu, t,«λ»,ht0,ht1,«hλ»,hpoint⟩ := mem_iUnion.mp hi
    have howner := (C.mem_supportFiber i j).1 hij
    have heq : C.supportOwnerPoint i=O := by
      dsimp [supportOwnerPoint,O]
      rw [howner]
    have hrods := C.edge_in_owner_disk i
    rw [heq] at hrods
    exact DiskCovering.Geometry.CentralPatch.DiskRayCone.blend_ray_mem hR hO ht0 ht1 «hλ» hpoint hrods.1 hrods.2
  exact hwidth.trans (C.repeated_width_le_capacity (C.usedOwner j))

/-- The actual two endpoint angles give the full width of an edge cone.
Each endpoint is charged one half, even if the oriented edge turns backward. -/
theorem edgeWidth_le_endpoint_angles (i : Fin C.cycle.length) :
    C.edgeWidth i ≤ (angle (C.outsideWitness i) (C.edgeStart i)/Real.pi+
      angle (C.outsideWitness i) (C.edgeEnd i)/Real.pi)/2 := by
  let O := C.outsideWitness i
  let p := C.edgeStart i
  let q := C.edgeEnd i
  let a := DiskCovering.Geometry.CentralPatch.DiskRayCone.phase O
  let A := angle O p
  let B := angle O q
  let W := (A+B)/(2*Real.pi)
  have hR : 0 ≤ DiskCovering.N22.Lower.Residual.U := by norm_num [DiskCovering.N22.Lower.Residual.U]
  have hO : DiskCovering.N22.Lower.Residual.U < length O := C.outside_witness_avoids_origin i
  have hp := DiskCovering.Geometry.Wheel.RelativeLiftAngle.projection_pos_of_disk hR hO (C.outside_witness_rods i).1
  have hq := DiskCovering.Geometry.Wheel.RelativeLiftAngle.projection_pos_of_disk hR hO (C.outside_witness_rods i).2.1
  have hA := DiskCovering.Geometry.Wheel.RelativeLiftAngle.angle_eq_abs_lift (hR.trans_lt hO) hp
  have hB := DiskCovering.Geometry.Wheel.RelativeLiftAngle.angle_eq_abs_lift (hR.trans_lt hO) hq
  have hW : W ∈ Icc (0 : ℝ) 1 := by
    have ha := angle_mem_Icc O p
    have hb := angle_mem_Icc O q
    constructor
    · exact div_nonneg (add_nonneg ha.1 hb.1) (by positivity)
    · apply (div_le_iff₀ (by positivity : 0 < 2*Real.pi)).2
      dsimp [A,B]
      linarith [ha.2,hb.2]
  have hbound : C.edgeWidth i ≤ W := by
    apply DiskCovering.N22.Lower.Geometry.DirectionalMeasure.width_le_cap (C.edgeDirections_subset i)
      (DiskCovering.Geometry.Rod.AngularSegment.segmentCapCenter_mem p q a) hW
    intro u hu
    obtain ⟨_,t,«λ»,ht0,ht1,«hλ»,hpoint⟩ := hu
    apply DiskCovering.Geometry.Rod.AngularSegment.segment_cap hp hq ht0 ht1 «hλ» hpoint
    · exact hA.symm.le
    · exact hB.symm.le
    · have he : A+B=2*Real.pi*W := by
        dsimp [W]
        field_simp
      exact he.le
  convert hbound using 1
  dsimp [W,A,B,O,p,q]
  field_simp

/-- Mixed G/endpoint pricing uses two upper bounds for the same owner's
direction set.  In particular, no consecutivity of a double owner is used. -/
theorem ownerWidth_le_mixed (j : Fin C.K) (b : Fin C.cycle.length → ℝ)
    (hb : ∀ i ∈ C.supportFiber j, C.edgeWidth i ≤ b i)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    C.ownerWidth j ≤ (1-τ)*DiskCovering.N22.Lower.Residual.capacity .repeated ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner j))+
      τ*(∑ i ∈ C.supportFiber j, b i) :=
  DiskCovering.N22.Lower.Geometry.DirectionalMeasure.width_le_convex (C.ownerWidth_le_repeated j)
    (C.ownerWidth_le_sum_bounds j b hb) hτ0 hτ1

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N22.Lower.Classification
