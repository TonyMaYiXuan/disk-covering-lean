module

public import DiskCovering.N22.Lower.Classification.MarkedDoubleCapacity

@[expose] public section

/-!
The marked lens estimate for any actual site whose length is at most U.
It is not restricted to the chosen nearest-origin site.  This distinction
is needed to exclude every small vertex of a D1/D3 cycle, rather than just
the one distinguished origin-covering label.
-/

namespace DiskCovering.N22.Classification

open UnitDiskVoronoi
noncomputable section

namespace StrictVoronoiCover

variable (D : StrictVoronoiCover)

theorem small_face_witness_length (f : D.Face) (x : Fin D.m)
    (hx : length (D.center x) ≤ Residual.U) (hc : x ∈ f.val) :
    length (D.witness f) ≤ 2*Residual.U := by
  have hu : 0 ≤ Residual.U := by norm_num [Residual.U]
  have hd : length (vsub (D.witness f) (D.center x)) ≤ Residual.U :=
    length_le_of_sq_le hu (D.witness_rod_U f hc)
  have ht := length_vsub_triangle (D.witness f) (D.center x) (0,0)
  rw [TwoLayerBoundaryCount.length_vsub_zero, TwoLayerBoundaryCount.length_vsub_zero] at ht
  linarith

theorem small_face_owner_length (f : D.Face) (o : Fin D.B) (x : Fin D.m)
    (hx : length (D.center x) ≤ Residual.U)
    (hc : x ∈ f.val) (ho : D.boundary.owner o ∈ f.val) :
    length (D.center (D.boundary.owner o)) ≤ 3*Residual.U := by
  have hu : 0 ≤ Residual.U := by norm_num [Residual.U]
  have hw := D.small_face_witness_length f x hx hc
  have hd : length (vsub (D.witness f) (D.center (D.boundary.owner o))) ≤ Residual.U :=
    length_le_of_sq_le hu (D.witness_rod_U f ho)
  have ht := length_vsub_triangle (D.center (D.boundary.owner o)) (D.witness f) (0,0)
  rw [length_vsub_swap (D.center (D.boundary.owner o)) (D.witness f)] at ht
  rw [TwoLayerBoundaryCount.length_vsub_zero, TwoLayerBoundaryCount.length_vsub_zero] at ht
  linarith

theorem ownerDistance_le_three_of_small_face (f : D.Face) (o : Fin D.B)
    (x : Fin D.m) (hx : length (D.center x) ≤ Residual.U)
    (hc : x ∈ f.val) (ho : D.boundary.owner o ∈ f.val) :
    Residual.ownerDistance (D.arc o) ≤ 3 := by
  have hl := D.ownerDistance_mul_le_length o
  have hu := D.small_face_owner_length f o x hx hc ho
  have hU : 0 < Residual.U := by norm_num [Residual.U]
  nlinarith

theorem small_face_ray_cap (f : D.Face) (o : Fin D.B) (x : Fin D.m)
    (hx : length (D.center x) ≤ Residual.U)
    (hc : x ∈ f.val) (ho : D.boundary.owner o ∈ f.val)
    {p : Point} {«λ» t : ℝ}
    (hp : sqDist p (D.witness f) ≤ Residual.U^2)
    («hλ» : 0 < «λ») (hray : p=vsmul «λ» (boundaryPoint t)) :
    FiniteCircularCaps.PeriodicCap (DiskRayCone.center (D.center (D.boundary.owner o)))
      (Residual.capacity .markedDouble (D.arc o)) t := by
  have hU : 0 < Residual.U := by norm_num [Residual.U]
  have hw := D.small_face_witness_length f x hx hc
  have hwsq : sqNorm (D.witness f) ≤ 4*Residual.U^2 := by
    rw [← length_sq]
    nlinarith [length_nonneg (D.witness f)]
  have h := MarkedLensCone.physical_lens_cap hU
    (D.ownerDistance_ge_eleven_quarters o) (D.ownerDistance_le_length o)
    (D.small_face_owner_length f o x hx hc ho) hwsq (D.witness_rod_U f ho) hp «hλ» hray
  rwa [markedDouble_aperture] at h

namespace ActualAngularCycle

variable {D} (C : D.ActualAngularCycle)

theorem small_edge_ray_cap (i : Fin C.cycle.length) (x : Fin D.m)
    (hx : length (D.center x) ≤ Residual.U)
    (hi : x ∈ (C.support i).outside.val)
    {a «λ» t : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) («hλ» : 0 < «λ»)
    (hray : blend a (D.center (C.cycle.vertex i))
      (D.center (C.cycle.vertex (finRotate C.cycle.length i)))=
        vsmul «λ» (boundaryPoint t)) :
    FiniteCircularCaps.PeriodicCap
      (DiskRayCone.center (D.center (D.boundary.owner (C.support i).owner)))
      (Residual.capacity .markedDouble (D.arc (C.support i).owner)) t := by
  let S := C.support i
  have ho : D.boundary.owner S.owner ∈ S.outside.val := by rw [S.outside_eq]; simp
  have hleft : C.cycle.vertex i ∈ S.outside.val := by rw [S.outside_eq]; simp
  have hright : C.cycle.vertex (finRotate C.cycle.length i) ∈ S.outside.val := by
    rw [S.outside_eq]
    simp
  have hswap (p q : Point) : sqDist p q=sqDist q p := by dsimp [sqDist]; ring
  have hp : sqDist (D.center (C.cycle.vertex i)) (D.witness S.outside) ≤ Residual.U^2 := by
    rw [hswap]
    exact D.witness_rod_U S.outside hleft
  have hq : sqDist (D.center (C.cycle.vertex (finRotate C.cycle.length i)))
      (D.witness S.outside) ≤ Residual.U^2 := by
    rw [hswap]
    exact D.witness_rod_U S.outside hright
  exact D.small_face_ray_cap S.outside S.owner x hx hi ho
    (DiskRayCone.blend_in_disk ha0 ha1 hp hq) «hλ» hray

end ActualAngularCycle
end StrictVoronoiCover
end
end DiskCovering.N22.Classification
