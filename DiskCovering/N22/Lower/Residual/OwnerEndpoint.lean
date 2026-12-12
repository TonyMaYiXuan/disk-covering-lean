module

public import DiskCovering.Energy.SupportCapacity.CircumcircleChordBudget
public import DiskCovering.Energy.Analytic.RadialEndpointCapacity
public import DiskCovering.N22.Lower.Classification.ActualCapacity
public import DiskCovering.N22.Lower.Classification.MarkedDoubleCapacity

@[expose] public section

namespace DiskCovering.N22.Lower.Residual

noncomputable section

/-- The fixed-endpoint E function, with the disk tangency branch included. -/
def endpointE (a d : ℝ) : ℝ :=
  Energy.Analytic.RadialEndpointCapacity.profile (ownerDistance a - 1) d

end

end DiskCovering.N22.Lower.Residual

namespace DiskCovering.N22.Lower.Residual.Classification.StrictVoronoiCover.ActualAngularCycle
open Geometry.Basic (length length_nonneg length_sq sqNorm)

open DiskCovering.N22.Lower.Residual
open DiskCovering.N22.Lower.Classification.StrictVoronoiCover.ActualAngularCycle (edgeStart edgeEnd)
open scoped BigOperators
noncomputable section

variable {D : DiskCovering.N22.Lower.Classification.StrictVoronoiCover} (C : D.ActualAngularCycle)

/-- A radius bound on either endpoint of the actual outside face controls its
angle about that very face's witness. Lengths are normalized by the common U. -/
theorem endpointE_bound (i : Fin C.cycle.length) {x : Point} {d : ℝ}
    (hx : x = C.edgeStart i ∨ x = C.edgeEnd i) (hd : 0 < d)
    (hxd : length x ≤ U * d) :
    Geometry.Basic.VectorAngle.angle (C.outsideWitness i) x / Real.pi ≤
      endpointE ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner) d := by
  have hT := D.ownerDistance_ge_five_halves (C.support i).owner
  have hrod : sqDist x (C.outsideWitness i) ≤ U ^ 2 := by
    rcases hx with rfl | rfl
    · exact (C.outside_witness_rods i).1
    · exact (C.outside_witness_rods i).2.1
  exact Energy.Analytic.RadialEndpointCapacity.endpoint (by norm_num [U]) (by linarith) hd
    (C.outside_witness_length_lower i) hxd hrod

/-- Both ends of an edge use the same witness and the same owner's arc. -/
theorem signedAngle_le_endpointE_pair (i : Fin C.cycle.length) {d e : ℝ}
    (hd : 0 < d) (he : 0 < e) (hx : length (C.edgeStart i) ≤ U * d)
    (hy : length (C.edgeEnd i) ≤ U * e) :
    Geometry.Rod.AngularHolonomy.signedAngle (C.edgeStart i) (C.edgeEnd i) / (2 * Real.pi) ≤
      (endpointE ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner) d +
       endpointE ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner) e) / 2 := by
  have hf := endpointE_bound C i (Or.inl rfl) hd hx
  have hg := endpointE_bound C i (Or.inr rfl) he hy
  have htriangle := InnerProductGeometry.angle_le_angle_add_angle
    (Geometry.Basic.AngleIncrement.pointComplex (C.edgeStart i))
    (Geometry.Basic.AngleIncrement.pointComplex (C.outsideWitness i))
    (Geometry.Basic.AngleIncrement.pointComplex (C.edgeEnd i))
  simp only [← Energy.SupportCapacity.CircumcircleChordBudget.angle_eq_inner] at htriangle
  rw [Geometry.Basic.VectorAngle.angle_symm (C.edgeStart i) (C.outsideWitness i)] at htriangle
  have hsum := (Geometry.Rod.AngularHolonomy.signedAngle_bounds (C.edgeStart i) (C.edgeEnd i)).2.trans
    htriangle
  have h := div_le_div_of_nonneg_right hsum Real.pi_pos.le
  rw [add_div] at h
  calc
    _ = (Geometry.Rod.AngularHolonomy.signedAngle (C.edgeStart i) (C.edgeEnd i) / Real.pi) / 2 := by ring
    _ ≤ _ := by linarith

/-- The genuine winding lower bound and the E capacities at the original
endpoints.  A vertex shared by two edges uses the same normalized radius. -/
theorem actual_endpointE_sum (d : Fin C.cycle.length → ℝ)
    (hd : ∀ i, 0 < d i)
    (hbound : ∀ i, length (D.center (C.cycle.vertex i)) ≤ U * d i) :
    1 ≤ ∑ i : Fin C.cycle.length,
      (endpointE ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner) (d i) +
       endpointE ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner) (d (finRotate C.cycle.length i))) / 2 := by
  have hw := C.origin_angular_lower_explicit
  have hpi : 0 < 2 * Real.pi := by positivity
  calc
    1 ≤ (∑ i : Fin C.cycle.length, Geometry.Rod.AngularHolonomy.signedAngle (C.edgeStart i) (C.edgeEnd i)) /
        (2 * Real.pi) := (le_div_iff₀ hpi).mpr (by simpa [edgeStart, edgeEnd] using hw)
    _ = ∑ i : Fin C.cycle.length, Geometry.Rod.AngularHolonomy.signedAngle (C.edgeStart i)
        (C.edgeEnd i) / (2 * Real.pi) := by rw [Finset.sum_div]
    _ ≤ _ := Finset.sum_le_sum (fun i _ => signedAngle_le_endpointE_pair C i
      (hd i) (hd _) (hbound i) (hbound _))

/-- The two extreme lens branches can use this common bound. The first
entry retains the endpoint radius. The second entry uses the same marked
face witness and the normalized radius of the same boundary owner. -/
theorem marked_endpoint_disk_lens (i : Fin C.cycle.length) {x : Point} {d : ℝ}
    (hmarked : D.originSite ∈ (C.support i).outside.val)
    (hx : x = C.edgeStart i ∨ x = C.edgeEnd i) (hd : 0 < d)
    (hxd : length x ≤ U * d) :
    Geometry.Basic.VectorAngle.angle (C.supportOwnerPoint i) x / Real.pi ≤
      min (Energy.Analytic.RadialEndpointCapacity.profile (ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner) / 2)
          (d / 2)) (capacity .markedDouble ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner)) := by
  let o := (C.support i).owner
  let f := (C.support i).outside
  have ho : D.boundary.owner o ∈ f.val := by
    dsimp only [f, o]
    rw [(C.support i).outside_eq]
    simp
  have hu : 0 < U := by norm_num [U]
  have hT := D.ownerDistance_ge_eleven_quarters o
  have hOwner := D.ownerDistance_mul_le_length o
  change U * ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o) ≤ length (C.supportOwnerPoint i) at hOwner
  have hw : length (C.outsideWitness i) ≤ 2 * U := D.origin_face_witness_length f hmarked
  have hrod : sqDist x (C.outsideWitness i) ≤ U ^ 2 := by
    rcases hx with rfl | rfl
    · exact (C.outside_witness_rods i).1
    · exact (C.outside_witness_rods i).2.1
  have hball : sqDist x (C.supportOwnerPoint i) ≤ (2 * U) ^ 2 := by
    rcases hx with rfl | rfl
    · exact (C.edge_in_owner_disk i).1
    · exact (C.edge_in_owner_disk i).2
  apply le_min
  · apply Energy.Analytic.RadialEndpointCapacity.endpoint (show 0 < 2 * U by positivity)
      (show 1 < ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o) / 2 by linarith) (show 0 < d / 2 by positivity)
      _ _ hball
    · linarith
    · linarith
  · have hw0 : sqNorm (C.outsideWitness i) ≤ 4 * U ^ 2 := by
      rw [← length_sq]
      nlinarith [length_nonneg (C.outsideWitness i)]
    have hxpos := Geometry.Rod.AngularWitness.endpoint_length_pos hu.le (C.outside_witness_avoids_origin i)
      hrod
    have h := Geometry.CentralPatch.MarkedLensCone.physical_lens_angle hu hT (D.ownerDistance_le_length o)
      (D.origin_face_owner_length f o hmarked ho) hw0 (D.witness_rod_U f ho) hrod hxpos
    rwa [DiskCovering.N22.Lower.Classification.StrictVoronoiCover.markedDouble_aperture] at h

end

end DiskCovering.N22.Lower.Residual.Classification.StrictVoronoiCover.ActualAngularCycle
