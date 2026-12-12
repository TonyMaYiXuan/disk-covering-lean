module

public import DiskCovering.N22.Lower.Residual.CapacityLens
public import DiskCovering.N22.Lower.Residual.BallEndpoint
public import DiskCovering.N22.Lower.Residual.NetAngleTransport

@[expose] public section

namespace DiskCovering.N22.Lower.Residual.LensCalculus
open Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq length_vsub_triangle sqNorm vsmul vsub)

noncomputable section

private theorem sqDist_swap (p q : Point) : sqDist p q = sqDist q p := by
  unfold sqDist
  ring

/-- Quadratic interpolation of the two real witness rods produces a ball
centered on the same owner's ray. No boundary point of the lens is assumed
to be an actual Voronoi witness. -/
theorem actual_rim_bound {O w y : Point} {t d : ℝ}
    (ht : t ∈ Set.Icc (11/4 : ℝ) 3) (hd : 0 < d) (hd3 : d ^ 2 < 3)
    (hcut : 10 < t ^ 2 + d ^ 2) (howner : U * t ≤ length O)
    (hw0 : length w ≤ 2 * U) (hwo : sqDist w O ≤ U ^ 2)
    (hyw : sqDist y w ≤ U ^ 2) (hy : 0 < length y) (hD : length y ≤ U * d) :
    Geometry.Basic.VectorAngle.angle O y / Real.pi ≤ (beta t + beta d) / Real.pi := by
  obtain ⟨v, s, hv, hv1, hs, hrad, hsat, hcos⟩ := rim_disk ht hd hd3 hcut
  have hu : 0 < U := by norm_num [U]
  have ht0 : 0 < t := by linarith [ht.1]
  have hO : 0 < length O := lt_of_lt_of_le (mul_pos hu ht0) howner
  let c := vsmul v O
  have hmix : sqDist c w = (1 - v) * sqNorm w + v * sqDist w O -
      v * (1 - v) * sqNorm O := by
    dsimp [c, vsmul, sqDist, sqNorm]
    ring
  have hwN : sqNorm w ≤ 4 * U ^ 2 := by
    rw [← length_sq]
    nlinarith [length_nonneg w]
  have hON : (U * t) ^ 2 ≤ sqNorm O := by
    rw [← length_sq]
    nlinarith [mul_pos hu ht0]
  have hsq : sqDist c w ≤ (s * U) ^ 2 := by
    rw [hmix]
    calc
      _ ≤ (1-v) * (4 * U ^ 2) + v * U ^ 2 - v * (1-v) * (U * t) ^ 2 :=
        sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left hwN (sub_nonneg.mpr hv1))
          (mul_le_mul_of_nonneg_left hwo hv.le))
          (mul_le_mul_of_nonneg_left hON (mul_nonneg hv.le (sub_nonneg.mpr hv1)))
      _ = ((1-v) * 4 + v - v * (1-v) * t ^ 2) * U ^ 2 := by ring
      _ = _ := by rw [hrad]; ring
  have hcw : length (vsub c w) ≤ s * U := length_le_of_sq_le (mul_nonneg hs hu.le) hsq
  have hwy : length (vsub w y) ≤ U := by
    apply length_le_of_sq_le hu.le
    change sqDist w y ≤ U ^ 2
    rwa [sqDist_swap]
  have hcy := (length_vsub_triangle c w y).trans (add_le_add hcw hwy)
  have hcySq : sqDist c y ≤ ((1 + s) * U) ^ 2 := by
    change sqNorm (vsub c y) ≤ _
    rw [← length_sq]
    nlinarith [length_nonneg (vsub c y), mul_nonneg hs hu.le]
  have hR : 0 < (v * t) * U := by positivity
  have hcenter : (v * t) * U ≤ length c := by
    rw [show length c = v * length O from Geometry.Wheel.RelativeLiftAngle.length_smul hv.le O]
    nlinarith [mul_le_mul_of_nonneg_left howner hv.le]
  have hsat' : (d * U) ^ 2 ≤ ((v * t) * U) ^ 2 - ((1 + s) * U) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hsat (sq_nonneg U)]
  have hθ : 0 ≤ beta t + beta d ∧ beta t + beta d ≤ Real.pi := by
    have hbt : beta t ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr (by positivity)
    have hbd : beta d ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr (by positivity)
    exact ⟨add_nonneg (Real.arccos_nonneg _) (Real.arccos_nonneg _), by linarith⟩
  have hθcos : Real.cos (beta t + beta d) =
      DiskCovering.N22.Lower.Residual.BallEndpoint.cosLaw ((v * t) * U) ((1 + s) * U) (d * U) := by
    rw [hcos, DiskCovering.N22.Lower.Residual.BallEndpoint.cosLaw]
    field_simp [hv.ne', ht0.ne', hu.ne', hd.ne']
  have h := DiskCovering.N22.Lower.Residual.BallEndpoint.endpoint_angle_le_cosine hR hcenter hy (by simpa [mul_comm] using hD)
    hcySq hsat' hθ hθcos.le
  have hscale := Geometry.Wheel.RelativeLiftAngle.angle_smul hv (by norm_num : (0:ℝ) < 1) hO hy
  have hyone : vsmul 1 y = y := by cases y; simp [vsmul]
  rw [hyone] at hscale
  change Geometry.Basic.VectorAngle.angle c y = Geometry.Basic.VectorAngle.angle O y at hscale
  rw [hscale] at h
  exact div_le_div_of_nonneg_right h Real.pi_pos.le

end

end DiskCovering.N22.Lower.Residual.LensCalculus

namespace DiskCovering.N22.Lower.Residual.Classification.StrictVoronoiCover.ActualAngularCycle
open Geometry.Basic (length length_le_of_sq_le length_vsub_swap length_vsub_triangle vsub)

open DiskCovering.N22.Lower.Residual Residual.LensCalculus
open DiskCovering.N22.Lower.Classification.StrictVoronoiCover.ActualAngularCycle (supportOwnerPoint)
noncomputable section

variable {D : DiskCovering.N22.Lower.Classification.StrictVoronoiCover} (C : D.ActualAngularCycle)

/-- A marked endpoint on either side of a genuine face satisfies the
three-branch N bound and belongs to its full feasible responsibility domain. -/
theorem actual_endpointN (i : Fin C.cycle.length) {y : Point} {d : ℝ}
    (hmarked : D.originSite ∈ (C.support i).outside.val)
    (hy : y = C.edgeStart i ∨ y = C.edgeEnd i) (hd : 0 < d)
    (hD : length y ≤ U * d) :
    (Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner ∈ Residual.LensCalculus.domain d ∧
    Geometry.Basic.VectorAngle.angle (C.supportOwnerPoint i) y / Real.pi ≤
      endpointN ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner) d := by
  let o := (C.support i).owner
  let f := (C.support i).outside
  let t := ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o)
  have ho : D.boundary.owner o ∈ f.val := by
    dsimp only [f, o]
    rw [(C.support i).outside_eq]
    simp
  have hu : 0 < U := by norm_num [U]
  have ht : t ∈ Set.Icc (11/4 : ℝ) 3 := ⟨D.ownerDistance_ge_eleven_quarters o,
    D.ownerDistance_le_three_of_origin_face o f _ ho hmarked D.originSite_sq⟩
  have hlower : U * t ≤ length (C.supportOwnerPoint i) := D.ownerDistance_mul_le_length o
  have hrod : sqDist y (C.outsideWitness i) ≤ U ^ 2 := by
    rcases hy with rfl | rfl
    · exact (C.outside_witness_rods i).1
    · exact (C.outside_witness_rods i).2.1
  have hball : sqDist y (C.supportOwnerPoint i) ≤ (2 * U) ^ 2 := by
    rcases hy with rfl | rfl
    · exact (C.edge_in_owner_disk i).1
    · exact (C.edge_in_owner_disk i).2
  have hfar : length (vsub (C.supportOwnerPoint i) y) ≤ 2 * U := by
    rw [length_vsub_swap]
    exact length_le_of_sq_le (by positivity) hball
  have htr := length_vsub_triangle (C.supportOwnerPoint i) y (0,0)
  simp only [Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero] at htr
  have htD : t ≤ d + 2 := by
    apply (mul_le_mul_iff_right₀ hu).mp
    nlinarith
  have hdom : (Energy.Analytic.RadialStrictVoronoiCover.arc D) o ∈ Residual.LensCalculus.domain d :=
    ⟨⟨D.physical_capacity_domain o, ht.2⟩, ht.1, htD⟩
  refine ⟨hdom, ?_⟩
  have hboth := marked_endpoint_disk_lens C i hmarked hy hd hD
  by_cases hlarge : 3 ≤ d ^ 2
  · rw [endpointN, ite_eq_left hlarge]
    exact hboth.trans (min_le_right _ _)
  rw [endpointN, ite_eq_right hlarge]
  by_cases hcut : t ^ 2 + d ^ 2 ≤ 10
  · rw [ite_eq_left hcut]
    have hbody : ¬(t / 2) ^ 2 ≤ (d / 2) ^ 2 + 1 := by nlinarith [ht.1]
    have hb := hboth.trans (min_le_left _ _)
    change _ ≤ (if (t / 2) ^ 2 ≤ (d / 2) ^ 2 + 1 then Energy.Analytic.TriangleCapacity.cap (t / 2)
      else Energy.Analytic.TriangleCapacity.e (t / 2) (d / 2)) at hb
    rwa [ite_eq_right hbody] at hb
  · rw [ite_eq_right hcut]
    exact actual_rim_bound ht hd (lt_of_not_ge hlarge) (lt_of_not_ge hcut)
      hlower (D.origin_face_witness_length f hmarked) (D.witness_rod_U f ho) hrod
      (Geometry.Rod.AngularWitness.endpoint_length_pos hu.le (C.outside_witness_avoids_origin i) hrod) hD

/-- The N budget of two incident edges supported by one owner. The angle
increments telescope at the shared vertex even if one is negative. -/
theorem two_edge_endpointN (i j : Fin C.cycle.length) {d e : ℝ}
    (ho : (C.support j).owner = (C.support i).owner)
    (hshared : C.edgeStart j = C.edgeEnd i)
    (hi : D.originSite ∈ (C.support i).outside.val)
    (hj : D.originSite ∈ (C.support j).outside.val)
    (hd : 0 < d) (he : 0 < e)
    (hx : length (C.edgeStart i) ≤ U * d) (hy : length (C.edgeEnd j) ≤ U * e) :
    (Geometry.Rod.AngularHolonomy.signedAngle (C.edgeStart i) (C.edgeEnd i) +
      Geometry.Rod.AngularHolonomy.signedAngle (C.edgeStart j) (C.edgeEnd j)) / (2 * Real.pi) ≤
      (endpointN ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner) d +
        endpointN ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner) e) / 2 := by
  have hO : C.supportOwnerPoint j = C.supportOwnerPoint i := by
    unfold supportOwnerPoint
    rw [ho]
  have hleft := (actual_endpointN C i hi (Or.inl rfl) hd hx).2
  have hright := (actual_endpointN C j hj (Or.inr rfl) he hy).2
  rw [hO, ho] at hright
  have hdis := (C.edge_in_owner_disk j).2
  rw [hO] at hdis
  have htel := Residual.NetAngleTransport.two_step_disk_div_pi
    (by norm_num [U] : 0 ≤ 2 * U) (D.owner_length_gt_two_U (C.support i).owner)
    (C.edge_in_owner_disk i).1 (C.edge_in_owner_disk i).2 hdis
  rw [hshared]
  exact htel.trans (div_le_div_of_nonneg_right (add_le_add hleft hright) (by norm_num))

/-- Applying a fixed radius-strip tangent to an actual marked endpoint
requires only a regular reference point; the evaluated point may be a
physical endpoint or a switching point. -/
theorem endpointN_support (i : Fin C.cycle.length) {y : Point} {d a : ℝ}
    (hmarked : D.originSite ∈ (C.support i).outside.val)
    (hy : y = C.edgeStart i ∨ y = C.edgeEnd i) (hd : 0 < d) (hD : length y ≤ U * d)
    (ha : a ∈ Residual.LensCalculus.domain d) (hint : a ∈ interior (Residual.MarkedCalculus.physical U))
    (hT : ownerDistance a < 3) (hstrict : ownerDistance a < d + 2) :
    Geometry.Basic.VectorAngle.angle (C.supportOwnerPoint i) y / Real.pi ≤
      endpointN a d + Residual.LensCalculus.first a d * ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner - a) := by
  have hg := actual_endpointN C i hmarked hy hd hD
  exact hg.2.trans (Residual.LensCalculus.le_tangent hd ha hg.1 hint hT hstrict)

theorem endpointE_support (i : Fin C.cycle.length) {y : Point} {d a : ℝ}
    (hy : y = C.edgeStart i ∨ y = C.edgeEnd i) (hd : 0 < d) (hD : length y ≤ U * d)
    (hint : a ∈ interior (Energy.SupportCapacity.physicalDomain U)) (hstrict : Residual.EndpointCalculus.R a < d + 1) :
    Geometry.Basic.VectorAngle.angle (C.outsideWitness i) y / Real.pi ≤
      endpointE a d + Residual.EndpointCalculus.first a d * ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner - a) := by
  have hu : 0 < U := by norm_num [U]
  have hrod : sqDist (C.outsideWitness i) y ≤ U ^ 2 := by
    have hswap : sqDist (C.outsideWitness i) y = sqDist y (C.outsideWitness i) := by
      unfold sqDist
      ring
    rw [hswap]
    rcases hy with rfl | rfl
    · exact (C.outside_witness_rods i).1
    · exact (C.outside_witness_rods i).2.1
  have hlen := Residual.BallEndpoint.endpoint_radius_lower hu.le (C.outside_witness_length_lower i) hrod
  have hfeas : (Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner ∈ Residual.EndpointCalculus.domain d := by
    refine ⟨D.physical_capacity_domain _, ?_⟩
    apply (mul_le_mul_iff_right₀ hu).mp
    dsimp [Residual.EndpointCalculus.R]
    nlinarith
  exact (endpointE_bound C i hy hd hD).trans (Residual.EndpointCalculus.le_tangent hd hint hstrict hfeas)

end

end DiskCovering.N22.Lower.Residual.Classification.StrictVoronoiCover.ActualAngularCycle
