module

public import DiskCovering.N23.Lower.Geometry.NormalFanPhase
public import DiskCovering.N23.Lower.Geometry.NNGeometry
public import DiskCovering.Energy.SupportCapacity.SupportCircleCapacity

@[expose] public section

/-! A merged original NN path keeps the product of its two endpoint
radii. Its phase lower bound follows from the half-angle chord identity
and the original common-owner disk; no two independent normal maxima
are substituted for the signed merged path. -/
namespace DiskCovering.N23.Lower.Geometry.MergedFanPhase
open Root (U U_pos)
open DiskCovering.Geometry.Basic (length length_nonneg)

open DiskCovering.Geometry.UnitDiskVoronoi Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
noncomputable section

theorem mean_phase_sine {A B : Point} {t : ℝ} (ht : 0 ≤ t)
    (hproduct : U^2*t^2 ≤ length A*length B)
    (hchord : edgeLength A B ≤ 4*U) :
    t*Real.sin (Real.pi*viewShare A B)/2 ≤
      Real.sin (Real.pi*DiskCovering.N23.Lower.Geometry.NNGeometry.mergedPhase U A B) := by
  let θ := Real.pi*viewShare A B
  have hangle : 2*θ = DiskCovering.Geometry.Basic.VectorAngle.angle A B := by
    unfold θ viewShare
    field_simp [Real.pi_ne_zero]
  have hv : viewShare A B ∈ Set.Icc (0 : ℝ) (1/2) := by
    unfold viewShare
    have h := DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc A B
    constructor
    · exact div_nonneg h.1 (by positivity)
    · apply (div_le_iff₀ (by positivity : 0 < 2*Real.pi)).mpr
      linarith only [h.2]
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le hv.1)
    (by dsimp only [θ]; nlinarith only [hv.2,Real.pi_pos])
  have hc := DiskCovering.N23.Lower.Geometry.EarChordDistance.chord_square A B
  have htcos := Real.cos_two_mul θ
  have hcircle := Real.sin_sq_add_cos_sq θ
  have hid : (edgeLength A B)^2 = (length A-length B)^2+
      4*length A*length B*(Real.sin θ)^2 := by
    rw [← hangle] at hc
    nlinarith only [hc,htcos,hcircle]
  have hp := mul_le_mul_of_nonneg_right hproduct
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg (Real.sin θ)))
  have hsquare : (2*U*t*Real.sin θ)^2 ≤ (edgeLength A B)^2 := by
    nlinarith only [hp,hid,sq_nonneg (length A-length B)]
  have hl : 2*U*t*Real.sin θ ≤ edgeLength A B :=
    (sq_le_sq₀ (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) U_pos.le) ht) hsin)
      (length_nonneg _)).mp hsquare
  have hphase := DiskCovering.N23.Lower.Geometry.NNGeometry.phase_sine (mul_pos (by norm_num : (0 : ℝ) < 2) U_pos)
    (show edgeLength A B ≤ 2*(2*U) by linarith only [hchord])
  change Real.sin (Real.pi*DiskCovering.N23.Lower.Geometry.NNGeometry.mergedPhase U A B) =
    edgeLength A B/(2*(2*U)) at hphase
  rw [hphase]
  apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) (mul_pos (by norm_num : (0 : ℝ) < 2) U_pos))).mpr
  change t*Real.sin θ/2*(2*(2*U)) ≤ edgeLength A B
  nlinarith only [hl]

theorem common_owner_view {O A B : Point} {V : ℝ}
    (hO : 3*U ≤ length O)
    (hA : sqDist O A ≤ (2*U)^2) (hB : sqDist O B ≤ (2*U)^2)
    (hV : V ∈ Set.Icc (0 : ℝ) (1/2))
    (hgate : (2/3 : ℝ) ≤ Real.sin (Real.pi*V)) : viewShare A B ≤ V := by
  have h := disk_view_bound (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) U_pos.le)
    (show 2*U < 3*U by linarith only [U_pos]) hO hA hB
  have he : (2*U)/(3*U) = (2/3 : ℝ) := by field_simp [U_pos.ne']
  rw [he] at h
  have hs := Real.arcsin_le_arcsin hgate
  rw [Real.arcsin_sin (by nlinarith only [hV.1,Real.pi_pos])
    (by nlinarith only [hV.2,Real.pi_pos])] at hs
  have hd := div_le_div_of_nonneg_right hs Real.pi_pos.le
  rw [mul_div_cancel_left₀ V Real.pi_ne_zero] at hd
  exact h.trans hd

theorem actual_ratio {O A B : Point} {q t V : ℝ}
    (hq : 0 ≤ q) (hqt : q ≤ t) (hV : V ∈ Set.Ioc (0 : ℝ) (1/3))
    (hgate : (t ≤ 2 ∧ Real.sin (q*Real.pi*V/2) ≤
      t*Real.sin (Real.pi*V)/2) ∨ 2 ≤ t)
    (hviewGate : (2/3 : ℝ) ≤ Real.sin (Real.pi*V))
    (hO : 3*U ≤ length O)
    (hA : sqDist O A ≤ (2*U)^2) (hB : sqDist O B ≤ (2*U)^2)
    (hproduct : U^2*t^2 ≤ length A*length B) :
    q*viewShare A B ≤ 2*DiskCovering.N23.Lower.Geometry.NNGeometry.mergedPhase U A B := by
  have ht : 0 ≤ t := hq.trans hqt
  have hchord := edgeLength_le_of_common_disk (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) U_pos.le) hA hB
  have hv : viewShare A B ∈ Set.Icc (0 : ℝ) V :=
    ⟨div_nonneg (DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc A B).1 (by positivity),
      common_owner_view hO hA hB ⟨hV.1.le,by linarith only [hV.2]⟩ hviewGate⟩
  exact DiskCovering.N23.Lower.Geometry.NormalFanPhase.window_radius_ratio hq hqt hV hgate hv
    (DiskCovering.N23.Lower.Geometry.NNGeometry.phase_mem (mul_pos (by norm_num : (0 : ℝ) < 2) U_pos) A B)
    (mean_phase_sine ht hproduct (by linarith only [hchord]))

end
end DiskCovering.N23.Lower.Geometry.MergedFanPhase
