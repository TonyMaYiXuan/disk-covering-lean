module

public import DiskCovering.N22.Lower.Classification.OwnerRadius
public import DiskCovering.N22.Lower.Classification.OriginRoles
public import DiskCovering.Geometry.CentralPatch.MarkedLensTransport

@[expose] public section

/-!
The M cone belongs to the actual common owner of the two marked faces.
Every witness and every segment point remains tied to its original face.
No third nonincident edge is admitted by the cap theorem.
-/

namespace DiskCovering.N22.Lower.Classification
open Root (halfAngle)
open Geometry.Basic (blend length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsmul vsub)

open Geometry.UnitDiskVoronoi Geometry.CentralPatch.DiskRayCone
noncomputable section

namespace StrictVoronoiCover

variable (D : StrictVoronoiCover)

theorem origin_face_witness_length (f : D.Face)
    (hc : D.originSite ∈ f.val) : length (D.witness f) ≤ 2*DiskCovering.N22.Lower.Residual.U := by
  have hu : 0 < DiskCovering.N22.Lower.Residual.U := by norm_num [DiskCovering.N22.Lower.Residual.U]
  have hx : length (D.center D.originSite) ≤ DiskCovering.N22.Lower.Residual.U := by
    have h := D.originSite_length
    exact h.trans D.rho_lt_U.le
  have hd : length (vsub (D.witness f) (D.center D.originSite)) ≤ DiskCovering.N22.Lower.Residual.U :=
    length_le_of_sq_le hu.le (D.witness_rod_U f hc)
  have ht := length_vsub_triangle (D.witness f) (D.center D.originSite) (0,0)
  simp only [Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero] at ht
  linarith

theorem origin_face_owner_length (f : D.Face) (o : Fin D.B)
    (hc : D.originSite ∈ f.val) (ho : D.boundary.owner o ∈ f.val) :
    length (D.center (D.boundary.owner o)) ≤ 3*DiskCovering.N22.Lower.Residual.U := by
  have hu : 0 < DiskCovering.N22.Lower.Residual.U := by norm_num [DiskCovering.N22.Lower.Residual.U]
  have hw := D.origin_face_witness_length f hc
  have hd : length (vsub (D.witness f) (D.center (D.boundary.owner o))) ≤ DiskCovering.N22.Lower.Residual.U :=
    length_le_of_sq_le hu.le (D.witness_rod_U f ho)
  have ht := length_vsub_triangle (D.center (D.boundary.owner o)) (D.witness f) (0,0)
  rw [length_vsub_swap (D.center (D.boundary.owner o)) (D.witness f)] at ht
  simp only [Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero] at ht
  linarith

theorem markedDouble_aperture (a : ℝ) :
    Geometry.CentralPatch.MarkedLensCone.aperture (DiskCovering.N22.Lower.Residual.ownerDistance a)=
      DiskCovering.N22.Lower.Residual.capacity .markedDouble a := by
  dsimp [Geometry.CentralPatch.MarkedLensCone.aperture,Geometry.CentralPatch.MarkedLensCone.halfAngle,DiskCovering.N22.Lower.Residual.capacity]
  field_simp [Real.pi_ne_zero]

/-- Any point in a true marked face's covering ball uses the one owner
direction and M width.  Different actual faces may have different witnesses.
-/
theorem marked_face_ray_cap (f : D.Face) (o : Fin D.B)
    (hc : D.originSite ∈ f.val) (ho : D.boundary.owner o ∈ f.val)
    {p : Point} {scale t : ℝ}
    (hp : sqDist p (D.witness f) ≤ DiskCovering.N22.Lower.Residual.U^2)
    (hscale : 0 < scale) (hray : p=vsmul scale (boundaryPoint t)) :
    Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap (Geometry.CentralPatch.DiskRayCone.center (D.center (D.boundary.owner o)))
      (DiskCovering.N22.Lower.Residual.capacity .markedDouble ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o)) t := by
  have hu : 0 < DiskCovering.N22.Lower.Residual.U := by norm_num [DiskCovering.N22.Lower.Residual.U]
  have hw := D.origin_face_witness_length f hc
  have hwsq : sqNorm (D.witness f) ≤ 4*DiskCovering.N22.Lower.Residual.U^2 := by
    rw [← length_sq]
    nlinarith [length_nonneg (D.witness f)]
  have hh := Geometry.CentralPatch.MarkedLensCone.physical_lens_cap hu
    (D.ownerDistance_ge_eleven_quarters o) (D.ownerDistance_le_length o)
    (D.origin_face_owner_length f o hc ho) hwsq (D.witness_rod_U f ho) hp hscale hray
  rwa [markedDouble_aperture] at hh

namespace ActualAngularCycle

variable {D} (C : D.ActualAngularCycle)

theorem marked_edge_ray_cap (i : Fin C.cycle.length)
    (hi : D.originSite ∈ (C.support i).outside.val)
    {a scale t : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hscale : 0 < scale)
    (hray : blend a (D.center (C.cycle.vertex i))
      (D.center (C.cycle.vertex (finRotate C.cycle.length i)))=
        vsmul scale (boundaryPoint t)) :
    Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap
      (Geometry.CentralPatch.DiskRayCone.center (D.center (D.boundary.owner (C.support i).owner)))
      (DiskCovering.N22.Lower.Residual.capacity .markedDouble ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner)) t := by
  let S := C.support i
  have ho : D.boundary.owner S.owner ∈ S.outside.val := by rw [S.outside_eq]; simp
  have hleft : C.cycle.vertex i ∈ S.outside.val := by rw [S.outside_eq]; simp
  have hright : C.cycle.vertex (finRotate C.cycle.length i) ∈ S.outside.val := by
    rw [S.outside_eq]
    simp
  have hs (p q : Point) : sqDist p q=sqDist q p := by dsimp [sqDist]; ring
  have hp : sqDist (D.center (C.cycle.vertex i)) (D.witness S.outside) ≤ DiskCovering.N22.Lower.Residual.U^2 := by
    rw [hs]
    exact D.witness_rod_U S.outside hleft
  have hq : sqDist (D.center (C.cycle.vertex (finRotate C.cycle.length i)))
      (D.witness S.outside) ≤ DiskCovering.N22.Lower.Residual.U^2 := by
    rw [hs]
    exact D.witness_rod_U S.outside hright
  exact D.marked_face_ray_cap S.outside S.owner hi ho
    (Geometry.CentralPatch.DiskRayCone.blend_in_disk ha0 ha1 hp hq) hscale hray

end ActualAngularCycle
end StrictVoronoiCover
end
end DiskCovering.N22.Lower.Classification
