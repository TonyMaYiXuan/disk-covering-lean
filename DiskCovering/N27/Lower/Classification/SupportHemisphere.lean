module

public import DiskCovering.N27.Lower.Classification.ActualPhaseNetwork
public import DiskCovering.N27.Lower.Classification.ActualShellRays
public import DiskCovering.N27.Lower.Classification.ActualSupportCaps

@[expose] public section

/-! Actual support anchors cannot all lie in a closed semicircle.
This excludes the long-jump alternative AFTER a cyclic support lift has
been constructed, including B17's delta=12 / six-owner complement.
No support ordering, annulus, or Jordan theorem is assumed here. -/
namespace DiskCovering.N27.Classification.ActualCompetitor

open UnitDiskVoronoi CentralPatchBoundary TwoLayerBoundaryCount
open ActualPhaseNetwork
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R) (D : Data C.centers C.block)

private theorem distance_swap (p q : Point) : sqDist p q = sqDist q p := by
  unfold sqDist
  ring

/-- Every point of a supported shell edge is within three original rods
of the chosen original responsibility switch of that same owner. -/
theorem shell_segment_anchor_distance (j : Fin D.size) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    length (vsub (blend t (C.centers (D.vertex j))
      (C.centers (D.vertex (finRotate D.size j))))
      (ActualPhaseNetwork.anchor C (C.supportCycleIndex D j))) ≤ 3*C.coveringRadius := by
  let p := blend t (C.centers (D.vertex j)) (C.centers (D.vertex (finRotate D.size j)))
  let w := C.faceWitness (D.outsideFace j)
  let o := C.centers (D.support j)
  let q := ActualPhaseNetwork.anchor C (C.supportCycleIndex D j)
  obtain ⟨hwo, hwa, hwb⟩ := C.boundarySupport_three_rods D j
  have hpw : sqDist p w ≤ C.coveringRadius^2 :=
    DiskRayCone.blend_in_disk ht0 ht1
      (by simpa only [w, distance_swap] using hwa)
      (by simpa only [w, distance_swap] using hwb)
  have how : sqDist o w ≤ C.coveringRadius^2 := by
    simpa only [o, w, distance_swap] using hwo
  have hpo : sqDist p o ≤ (2*C.coveringRadius)^2 := by
    have h := TwoDiskFiveCycle.same_disk_sqDist_le hpw how
    nlinarith only [h]
  have hqo : sqDist q o ≤ C.coveringRadius^2 := by
    have h := (ActualPhaseNetwork.anchor_two_rods C D (C.supportCycleIndex D j)).1
    simpa only [ActualPhaseNetwork.center, Function.comp_apply,
      ActualPhaseNetwork.site_owner, C.supportCycleIndex_label, q, o] using h
  have hlpo := length_le_radius_of_sqDist_le (by linarith [C.radius_nonneg] :
    0 ≤ 2*C.coveringRadius) hpo
  have hloq := length_le_radius_of_sqDist_le C.radius_nonneg
    (show sqDist o q ≤ C.coveringRadius^2 by rw [distance_swap]; exact hqo)
  have htriangle := length_vsub_triangle p o q
  change length (vsub p q) ≤ 3*C.coveringRadius
  linarith only [hlpo, hloq, htriangle]

/-- Use the missed ray to rule out a closed hemisphere of ORIGINAL
support anchors. Equality in the hemisphere condition is retained. -/
theorem support_anchors_not_in_closed_hemisphere (u : Point) (hu : sqNorm u = 1)
    (hall : ∀ j : Fin D.size,
      dot (ActualPhaseNetwork.anchor C (C.supportCycleIndex D j)) u ≤ 0) : False := by
  obtain ⟨j, t, ht0, ht1, s, hs, hp⟩ := C.actualShell_ray_hit D u hu
  let q := ActualPhaseNetwork.anchor C (C.supportCycleIndex D j)
  have hq : sqNorm q = 1 := ActualPhaseNetwork.anchor_unit C _
  have hdot : dot q u ≤ 0 := hall j
  have hlen := C.shell_segment_anchor_distance D j ht0 ht1
  rw [hp] at hlen
  have hid : sqDist (vsmul s u) q = s^2*sqNorm u-2*s*dot q u+sqNorm q := by
    unfold sqDist vsmul sqNorm dot
    ring
  have hlower : 1 ≤ sqDist (vsmul s u) q := by
    rw [hid, hu, hq]
    nlinarith [sq_nonneg s, mul_nonpos_of_nonneg_of_nonpos hs.le hdot]
  have hsquare : length (vsub (vsmul s u) q)^2 = sqDist (vsmul s u) q :=
    length_sq _
  have hnonneg := length_nonneg (vsub (vsmul s u) q)
  have hsmall : 3*C.coveringRadius < 1 := by
    linarith [C.below_upper, upperRadius_lt_quarter]
  change length (vsub (vsmul s u) q) ≤ 3*C.coveringRadius at hlen
  nlinarith [C.radius_nonneg]

theorem exists_support_anchor_positive (u : Point) (hu : sqNorm u = 1) :
    ∃ j : Fin D.size,
      0 < dot (ActualPhaseNetwork.anchor C (C.supportCycleIndex D j)) u := by
  classical
  by_contra h
  apply C.support_anchors_not_in_closed_hemisphere D u hu
  intro j
  exact le_of_not_gt (fun hj => h ⟨j, hj⟩)

end
end DiskCovering.N27.Classification.ActualCompetitor
