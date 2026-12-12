module

public import DiskCovering.N23.Lower.Classification.InternalOwnerLens
public import DiskCovering.N23.Lower.Classification.R1TwoThreeFanExclusion
public import DiskCovering.N23.Lower.Geometry.FanBandSound
public import DiskCovering.N23.Lower.Geometry.NormalFanPhase

@[expose] public section

/-! The radius bands are attached to an original shallow center. Both
normal endpoints retain their original root face, owner arc and chord
phase. The internal lens is the original middle OOI fan-face witness. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (U U_pos upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_vsub_swap length_vsub_triangle)

open DiskCovering.Geometry.UnitDiskVoronoi Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open scoped BigOperators Classical
noncomputable section

variable (D : StrictVoronoiCover) (S : OriginStar D)

include S in
theorem wheel_radius_mem (hz : D.centralDeep.card = 1)
    (hm : D.rootDegree = D.centralShell.card) (i : Fin D.centralBoundary.size) :
    length (D.center (D.centralBoundary.vertex i))/U ∈ Set.Icc (1 : ℝ) 3 := by
  have hfar := DiskCovering.Geometry.CentralPatch.CentralBarrier.shell_far D.covering (Finset.mem_inter.mp (D.centralBoundary.vertex_mem i)).2
  have hroot : D.centralRoot.val ∈ (D.centralBoundary.insideFace i).val := by
    rw [D.wheel_insideFace_vertices hz hm]
    simp
  have hi : D.centralBoundary.vertex i ∈ (D.centralBoundary.insideFace i).val := by
    rw [D.wheel_insideFace_vertices hz hm]
    simp
  have hchord := D.face_edge_length (D.centralBoundary.insideFace i) hi hroot
  have hnear : length (D.center D.centralRoot.val) ≤ D.rho := by
    rw [← r1_origin_eq_centralRoot D S hz]
    exact S.near
  have ht := length_vsub_triangle (D.center (D.centralBoundary.vertex i))
    (D.center D.centralRoot.val) (0,0)
  rw [length_vsub_zero,length_vsub_zero] at ht
  refine ⟨(le_div_iff₀ U_pos).mpr ?_, (div_le_iff₀ U_pos).mpr ?_⟩
  · have hU : U < (1/4 : ℝ) := by norm_num [U, upperRadiusQ]
    nlinarith only [hfar,D.rho_lt,hU]
  · linarith only [ht,hchord,hnear,D.rho_lt]

theorem three_step_arc_decomposition (hq : D.outsideCentral.card = 0)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i = 3) :
    (Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (previous D.centralBoundary i)) +
      (Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i) + D.threeStepInternalArc hq i hi = D.threeFanArc hq i := by
  have hsum : D.threeFanArc hq i =
      ∑ k : Fin 4, (Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.threeStepOwner hq i hi k) := by
    rw [threeFanArc,fanOwners,Finset.sum_image
      (fun _ _ _ _ h => D.fanOwner_injective hq i h)]
    exact (Equiv.sum_comp (finCongr (show 4 = D.fanLength i+1 by omega))
      (fun k => (Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.fanOwner hq i k))).symm
  have hfirst : D.threeStepOwner hq i hi 0 =
      D.supportOwner (previous D.centralBoundary i) := by
    exact D.fanOwner_first hq i
  have hlast : D.threeStepOwner hq i hi 3 = D.supportOwner i := by
    have he : (Fin.cast (show 4 = D.fanLength i+1 by omega) (3 : Fin 4)) =
        Fin.last (D.fanLength i) := by apply Fin.ext; simp only [Fin.val_cast,Fin.val_last]; omega
    dsimp only [threeStepOwner]
    rw [he,D.fanOwner_last]
  rw [hsum]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change _ = (Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.threeStepOwner hq i hi 0) +
    ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.threeStepOwner hq i hi 1) +
    ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.threeStepOwner hq i hi 2) + (Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.threeStepOwner hq i hi 3)))
  rw [hfirst,hlast]
  unfold threeStepInternalArc
  ring

theorem three_step_internal_physical (hq : D.outsideCentral.card = 0)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i = 3) :
    D.threeStepInternalArc hq i hi/2 ∈ physicalDomain U := by
  have ha := D.physical_arc (D.threeStepOwner hq i hi 1)
  have hb := D.physical_arc (D.threeStepOwner hq i hi 2)
  change 0 ≤ _ ∧ _ ≤ maxArc U
  change 0 ≤ _ ∧ _ ≤ maxArc U at ha hb
  unfold threeStepInternalArc
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

theorem actual_three_fan_band {d : DiskCovering.N23.Lower.Geometry.FanBandCertificate.Certificate}
    (hd : DiskCovering.N23.Lower.Geometry.FanBandCertificate.check d = true)
    (hB : D.B = 14) (hq : D.outsideCentral.card = 0) (hc : D.capCount = 0)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i = 3)
    (hu : length (D.center (D.centralBoundary.vertex i))/U ≤ (d.upper : ℝ)) :
    D.threeFanArc hq i ≤ (d.span : ℝ) ∧
      D.threeStepInternalArc hq i hi ≤ (d.inside : ℝ) := by
  have hfar := DiskCovering.Geometry.CentralPatch.CentralBarrier.shell_far D.covering (Finset.mem_inter.mp (D.centralBoundary.vertex_mem i)).2
  exact DiskCovering.N23.Lower.Geometry.FanBandCertificate.bounds hd
    (D.b14_three_fan_shallow_quadratic hB hq hc i hi)
    ⟨D.threeFanArc_nonneg hq i,(D.threeFanArc_lt_half hq i hi).le⟩
    (by linarith [D.rho_quarter]) hu (D.three_step_internal_physical hq i hi)
    (fun hlarge => (D.three_step_internal_lens hB hq hc i hi hlarge).2)

theorem original_rim_chord_phase (hz : D.centralDeep.card = 1)
    (hm : D.rootDegree = D.centralShell.card) (i : Fin D.centralBoundary.size) :
    Real.sin (Real.pi*edgePhase D S (wheelNormalFace D S hz hm i).val) =
      edgeLength (D.center (D.centralBoundary.vertex i))
        (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)))/(2*U) := by
  have hi : D.centralBoundary.vertex i ∈ (D.centralBoundary.outsideFace i).val := by
    rw [D.support_face_vertices]
    simp
  have hn : D.centralBoundary.vertex (finRotate D.centralBoundary.size i) ∈
      (D.centralBoundary.outsideFace i).val := by
    rw [D.support_face_vertices]
    simp
  have hl := D.face_edge_length (D.centralBoundary.outsideFace i) hi hn
  rw [wheelNormalFace_phase]
  exact DiskCovering.N23.Lower.Geometry.NNGeometry.phase_sine U_pos (hl.trans (by linarith only [D.rho_lt]))

theorem normal_endpoint_band_ratio {d : DiskCovering.N23.Lower.Geometry.FanBandCertificate.Certificate}
    (hd : DiskCovering.N23.Lower.Geometry.FanBandCertificate.check d = true)
    (hz : D.centralDeep.card = 1) (hm : D.rootDegree = D.centralShell.card)
    (i : Fin D.centralBoundary.size)
    (hl : (d.lower : ℝ) ≤ length (D.center (D.centralBoundary.vertex i))/U) :
    (d.ratio : ℝ)*edgeView D S
        (wheelNormalFace D S hz hm (previous D.centralBoundary i)).val ≤
      edgePhase D S (wheelNormalFace D S hz hm (previous D.centralBoundary i)).val ∧
    (d.ratio : ℝ)*edgeView D S (wheelNormalFace D S hz hm i).val ≤
      edgePhase D S (wheelNormalFace D S hz hm i).val := by
  have hgate := DiskCovering.N23.Lower.Geometry.FanBandCertificate.ratio_gate hd
  have hrad : U*(d.lower : ℝ) ≤ length (D.center (D.centralBoundary.vertex i)) := by
    have h := (le_div_iff₀ U_pos).mp hl
    simpa only [mul_comm] using h
  have hright := normal_capacity D S (wheelNormalFace D S hz hm i)
  rw [wheelNormalFace_index,wheelNormalFace_view] at hright
  have right := DiskCovering.N23.Lower.Geometry.NormalFanPhase.actual_ratio
    (D.physical_arc (D.supportOwner i))
    (edgePhase_mem D S (wheelNormalFace D S hz hm i).val)
    hright (D.original_rim_chord_phase S hz hm i) hrad hgate.1.le hgate.2.1 hgate.2.2
  have hleft := normal_capacity D S
    (wheelNormalFace D S hz hm (previous D.centralBoundary i))
  have hnext : finRotate D.centralBoundary.size (previous D.centralBoundary i) = i :=
    (finRotate D.centralBoundary.size).apply_symm_apply i
  rw [wheelNormalFace_index,wheelNormalFace_view,hnext] at hleft
  have hswap : viewShare (D.center (D.centralBoundary.vertex (previous D.centralBoundary i)))
      (D.center (D.centralBoundary.vertex i)) =
      viewShare (D.center (D.centralBoundary.vertex i))
        (D.center (D.centralBoundary.vertex (previous D.centralBoundary i))) := by
    unfold viewShare
    rw [DiskCovering.Geometry.Basic.VectorAngle.angle_symm]
  rw [hswap] at hleft
  have hphase := D.original_rim_chord_phase S hz hm (previous D.centralBoundary i)
  rw [hnext,edgeLength,length_vsub_swap] at hphase
  have left := DiskCovering.N23.Lower.Geometry.NormalFanPhase.actual_ratio
    (D.physical_arc (D.supportOwner (previous D.centralBoundary i)))
    (edgePhase_mem D S (wheelNormalFace D S hz hm (previous D.centralBoundary i)).val)
    hleft hphase hrad hgate.1.le hgate.2.1 hgate.2.2
  rw [wheelNormalFace_view,wheelNormalFace_view,hnext,hswap]
  exact ⟨left,right⟩

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
