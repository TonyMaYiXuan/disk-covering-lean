module

public import DiskCovering.N27.Lower.Classification.PhysicalPrices

@[expose] public section

namespace DiskCovering.N27.Classification.ActualCompetitor

open UnitDiskVoronoi TwoLayerBoundaryCount CentralPatchBoundary

noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

private theorem distance_swap (p q : Point) : sqDist p q = sqDist q p := by
  unfold sqDist
  ring

def supportWitness (D : Data C.centers C.block) (i : Fin D.size) : Point :=
  C.faceWitness (D.outsideFace i)

theorem supportWitness_radial_lower (D : Data C.centers C.block) (i : Fin D.size) :
    C.ownerRadial (C.boundarySupportOwner D i) - upperRadius ≤
      length (C.supportWitness D i) := by
  have hrod := (C.boundarySupport_three_rods D i).1
  have hlength := length_le_radius_of_sqDist_le C.radius_nonneg hrod
  change length (vsub (C.supportWitness D i) (C.centers (D.support i))) ≤
    C.coveringRadius at hlength
  have htriangle := length_vsub_triangle
    (C.centers (C.ownerEnumeration (C.boundarySupportOwner D i)))
    (C.supportWitness D i) (0, 0)
  rw [length_vsub_zero, length_vsub_zero,
    length_vsub_swap (C.centers (C.ownerEnumeration (C.boundarySupportOwner D i)))
      (C.supportWitness D i)] at htriangle
  rw [C.boundarySupportOwner_label D i] at htriangle
  change length (C.centers (D.support i)) ≤
    length (vsub (C.supportWitness D i) (C.centers (D.support i))) +
      length (C.supportWitness D i) at htriangle
  change length (C.centers (C.ownerEnumeration (C.boundarySupportOwner D i))) -
    upperRadius ≤ length (C.supportWitness D i)
  rw [C.boundarySupportOwner_label D i]
  linarith [C.below_upper]

/-- Each real supported shell segment is contained in the exact periodic
direction cap of its original face-witness disk. -/
theorem support_single_ray_cap (D : Data C.centers C.block) (i : Fin D.size)
    {t scale turn : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hscale : 0 < scale)
    (hray : blend t (C.centers (D.vertex i))
      (C.centers (D.vertex (finRotate D.size i))) = vsmul scale (boundaryPoint turn)) :
    FiniteCircularCaps.PeriodicCap (DiskRayCone.center (C.supportWitness D i))
      (C.singleSupportCapacity (C.boundarySupportOwner D i) / Real.pi) turn := by
  have hrod := C.boundarySupport_three_rods D i
  have hfirst : sqDist (C.centers (D.vertex i)) (C.supportWitness D i) ≤
      C.coveringRadius ^ 2 := by
    simpa [supportWitness, distance_swap] using hrod.2.1
  have hsecond : sqDist (C.centers (D.vertex (finRotate D.size i)))
      (C.supportWitness D i) ≤ C.coveringRadius ^ 2 := by
    simpa [supportWitness, distance_swap] using hrod.2.2
  have hrad : C.coveringRadius ^ 2 ≤ upperRadius ^ 2 := by
    nlinarith [C.radius_nonneg, C.below_upper, upperRadius_pos]
  have hseg : sqDist (blend t (C.centers (D.vertex i))
      (C.centers (D.vertex (finRotate D.size i)))) (C.supportWitness D i) ≤ upperRadius ^ 2 :=
    (DiskRayCone.blend_in_disk ht0 ht1 hfirst hsecond).trans hrad
  have hd := (C.ownerRadial_mem (C.boundarySupportOwner D i)).1
  have hw := C.supportWitness_radial_lower D i
  have hden : 0 < C.ownerRadial (C.boundarySupportOwner D i) - upperRadius := by
    linarith [upperRadius_lt_quarter]
  have hfar : upperRadius < length (C.supportWitness D i) := by
    linarith [upperRadius_lt_quarter]
  apply DiskRayCone.periodicCap_mono ?_
    (DiskRayCone.ray_mem_of_rep upperRadius_pos.le hfar hscale hray hseg)
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  apply Real.arcsin_le_arcsin
  apply (div_le_div_iff₀ (upperRadius_pos.trans hfar) hden).2
  nlinarith [upperRadius_pos]

/-- Every segment assigned to one owner lies in the one common cap centered
at that original owner, even when its supported edges are nonconsecutive. -/
theorem support_multiple_ray_cap (D : Data C.centers C.block) (i : Fin D.size)
    {t scale turn : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hscale : 0 < scale)
    (hray : blend t (C.centers (D.vertex i))
      (C.centers (D.vertex (finRotate D.size i))) = vsmul scale (boundaryPoint turn)) :
    FiniteCircularCaps.PeriodicCap
      (DiskRayCone.center (C.centers (D.support i)))
      (C.multipleSupportCapacity (C.boundarySupportOwner D i) / Real.pi) turn := by
  have hrod := C.boundarySupport_three_rods D i
  have hfirst : sqDist (C.centers (D.vertex i)) (C.supportWitness D i) ≤
      C.coveringRadius ^ 2 := by
    simpa [supportWitness, distance_swap] using hrod.2.1
  have hsecond : sqDist (C.centers (D.vertex (finRotate D.size i)))
      (C.supportWitness D i) ≤ C.coveringRadius ^ 2 := by
    simpa [supportWitness, distance_swap] using hrod.2.2
  have hseg := DiskRayCone.blend_in_disk ht0 ht1 hfirst hsecond
  have howner : sqDist (C.centers (D.support i)) (C.supportWitness D i) ≤
      C.coveringRadius ^ 2 := by
    rw [distance_swap]
    exact hrod.1
  have hdist := TwoDiskFiveCycle.same_disk_sqDist_le hseg howner
  have hrad : 4 * C.coveringRadius ^ 2 ≤ (2 * upperRadius) ^ 2 := by
    nlinarith [C.radius_nonneg, C.below_upper, upperRadius_pos]
  have hfar : 2 * upperRadius < length (C.centers (D.support i)) := by
    have h := (C.ownerRadial_mem (C.boundarySupportOwner D i)).1
    dsimp [ownerRadial] at h
    rw [C.boundarySupportOwner_label D i] at h
    linarith [upperRadius_lt_quarter]
  have hcap := DiskRayCone.ray_mem_of_rep (by linarith [upperRadius_pos] : 0 ≤ 2 * upperRadius)
    hfar hscale hray (hdist.trans hrad)
  convert hcap using 1
  dsimp [DiskRayCone.width, DiskRayCone.aperture, multipleSupportCapacity,
    SupportPrices.multipleCapacity, ownerRadial]
  rw [C.boundarySupportOwner_label D i]

end
end DiskCovering.N27.Classification.ActualCompetitor
