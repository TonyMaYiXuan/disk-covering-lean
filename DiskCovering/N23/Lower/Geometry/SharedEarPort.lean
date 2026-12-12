module

public import DiskCovering.N23.Lower.Geometry.SharedEarPhase

@[expose] public section

/-! The two ports of one actual short ear retain their original root
endpoints, original tip and original outside witnesses. The radial cone
can be charged to either the tip or one endpoint without splitting the
physical chord phase into independent variables. -/
namespace DiskCovering.N23.Lower.Geometry.SharedEarPort
open Root (U U_pos)
open DiskCovering.Geometry.Basic (dot_comm length sqDist_eq)

open Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.N23.Lower.Geometry.SharedEarShadow DiskCovering.Geometry.Basic.VectorAngle
noncomputable section

def original (A H W : Point) (p : ℝ) : ℝ :=
  (Real.arcsin (U*Real.sin (Real.pi*p)/length A)+angle A W+angle W H)/(4*Real.pi)

def radialAngle (A : Point) : ℝ := Real.arcsin (U/length A)/Real.pi

theorem ratio_cancel (a : ℝ) :
    U/(U*(radialT U a-1)) = 1/(radialT U a-1) := by
  simpa only [mul_one] using (mul_div_mul_left 1 (radialT U a-1) U_pos.ne')

theorem expanded_ratio (a p : ℝ) :
    (U+U*Real.sin (Real.pi*p))/(U*(radialT U a-1)) =
      (1+Real.sin (Real.pi*p))/(radialT U a-1) := by
  simpa only [mul_add, mul_one] using
    (mul_div_mul_left (1 + Real.sin (Real.pi*p)) (radialT U a - 1) U_pos.ne')

theorem witness_angle {X W : Point} {a : ℝ}
    (ha : a ∈ physicalDomain U) (hw : U*(radialT U a-1) ≤ length W)
    (hX : sqDist W X ≤ U^2) : angle W X ≤ Real.pi*normal a := by
  have hT := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1
  have hd : U < U*(radialT U a-1) := by nlinarith only [hT,U_pos]
  have hh := disk_center_view_bound U_pos.le hd hw hX
  have hangle := (div_le_div_iff_of_pos_right (by positivity : 0 < 2*Real.pi)).mp hh
  rw [ratio_cancel] at hangle
  convert hangle using 1
  simp only [normal, basicCapacity, Energy.SupportCapacity.BasicKind.shift, Energy.SupportCapacity.BasicKind.span, Nat.cast_one, profile]
  field_simp [Real.pi_ne_zero]

theorem combined_aperture {A W : Point} {a p : ℝ}
    (ha : a ∈ physicalDomain U) (hp : p ∈ Set.Icc (0 : ℝ) (1/2))
    (hw : U*(radialT U a-1) ≤ length W) (hA : sqDist W A ≤ U^2) :
    Real.arcsin (U*Real.sin (Real.pi*p)/length A)+angle A W ≤
      Real.arcsin ((1+Real.sin (Real.pi*p))/(radialT U a-1)) := by
  have hT := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1
  have hd : 2*U < U*(radialT U a-1) := by nlinarith only [hT,U_pos]
  have hs : 0 ≤ Real.sin (Real.pi*p) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hp.1)
      (by nlinarith only [hp.2,Real.pi_pos])
  have hcone := DiskCovering.N23.Lower.Geometry.DiskConeInclusion.angle_add_aperture_le_of_le U_pos (hd.trans_le hw)
    (mul_nonneg U_pos.le hs) (mul_le_of_le_one_right U_pos.le (Real.sin_le_one _)) hA
  rw [angle_symm W A] at hcone
  have hm := Real.arcsin_le_arcsin
    (div_le_div_of_nonneg_left (add_nonneg U_pos.le (mul_nonneg U_pos.le hs))
      (show 0 < U*(radialT U a-1) by nlinarith only [U_pos,hd]) hw)
  rw [expanded_ratio] at hm
  linarith only [hcone,hm]

theorem phase_bound {A H W : Point} {a p : ℝ}
    (ha : a ∈ physicalDomain U) (hp : p ∈ Set.Icc (0 : ℝ) (1/2))
    (hw : U*(radialT U a-1) ≤ length W)
    (hA : sqDist W A ≤ U^2) (hH : sqDist W H ≤ U^2) :
    original A H W p ≤ DiskCovering.N23.Lower.Geometry.SharedEarPhase.phasePort a p := by
  have hc := combined_aperture ha hp hw hA
  have hh := witness_angle ha hw hH
  unfold original DiskCovering.N23.Lower.Geometry.SharedEarPhase.phasePort
  apply (div_le_iff₀ (show 0 < 4*Real.pi by positivity)).mpr
  field_simp [Real.pi_ne_zero]
  linarith only [hc,hh]

theorem tip_bound {A H W : Point} {a p : ℝ}
    (ha : a ∈ physicalDomain U) (hp : p ∈ Set.Icc (0 : ℝ) (1/2))
    (hw : U*(radialT U a-1) ≤ length W)
    (hA : sqDist W A ≤ U^2) (hH : sqDist W H ≤ U^2)
    (hHrad : U < length H) :
    original A H W p ≤ DiskCovering.N23.Lower.Geometry.SharedEarPhase.phasePort a p+(radialAngle H-normal a)/4 := by
  have hc := combined_aperture ha hp hw hA
  have hswap : sqDist H W = sqDist W H := by
    rw [sqDist_eq, sqDist_eq, dot_comm H W]
    ring
  have hh := disk_center_view_bound U_pos.le hHrad (le_refl (length H))
    (show sqDist H W ≤ U^2 by rwa [hswap])
  have hangle := (div_le_div_iff_of_pos_right (by positivity : 0 < 2*Real.pi)).mp hh
  rw [angle_symm H W] at hangle
  unfold original DiskCovering.N23.Lower.Geometry.SharedEarPhase.phasePort radialAngle
  apply (div_le_iff₀ (show 0 < 4*Real.pi by positivity)).mpr
  field_simp [Real.pi_ne_zero]
  linarith only [hc,hangle]

theorem endpoint_bound {A H W : Point} {a p : ℝ}
    (ha : a ∈ physicalDomain U) (hp : p ∈ Set.Icc (0 : ℝ) (1/2))
    (hw : U*(radialT U a-1) ≤ length W)
    (hA : sqDist W A ≤ U^2) (hH : sqDist W H ≤ U^2)
    (hArad : U < length A) :
    original A H W p ≤ normal a/2+Real.sin (Real.pi*p)*radialAngle A/4 := by
  have hAp : 0 < length A := U_pos.trans hArad
  have hratio : U/length A ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(div_pos U_pos hAp).le,(div_le_one hAp).mpr hArad.le⟩
  have hsin : Real.sin (Real.pi*p) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hp.1)
      (by nlinarith only [hp.2,Real.pi_pos]),Real.sin_le_one _⟩
  have hm := DiskCovering.N23.Lower.Geometry.SharedEarPhase.arcsin_mix
    (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num) hratio hsin
  simp only [mul_zero,zero_add,Real.arcsin_zero] at hm
  have he : Real.sin (Real.pi*p)*(U/length A) = U*Real.sin (Real.pi*p)/length A := by ring
  rw [he] at hm
  have h₀ := witness_angle ha hw hA
  have h₁ := witness_angle ha hw hH
  rw [angle_symm W A] at h₀
  unfold original radialAngle
  apply (div_le_iff₀ (show 0 < 4*Real.pi by positivity)).mpr
  field_simp [Real.pi_ne_zero]
  linarith only [hm,h₀,h₁]

theorem ear_view_bound {A H B W₀ W₁ : Point} {p : ℝ}
    (_hp : p ∈ Set.Icc (0 : ℝ) (1/2)) (hArad : U < length A) (hBrad : U < length B)
    (hAB : edgeLength A B ≤ 2*U*Real.sin (Real.pi*p)) :
    viewShare A B ≤ original A H W₀ p+original B H W₁ p := by
  have hAp : 0 < length A := U_pos.trans hArad
  have hBp : 0 < length B := U_pos.trans hBrad
  have hhalf : edgeLength A B/2 ≤ U*Real.sin (Real.pi*p) := by linarith only [hAB]
  have hu : U*Real.sin (Real.pi*p) ≤ U := mul_le_of_le_one_right U_pos.le (Real.sin_le_one _)
  have hchord := angle_le_arcsin_endpoints hAp hBp
    (hhalf.trans (hu.trans hArad.le)) (hhalf.trans (hu.trans hBrad.le))
  have h₀ := Real.arcsin_le_arcsin (div_le_div_of_nonneg_right hhalf hAp.le)
  have h₁ := Real.arcsin_le_arcsin (div_le_div_of_nonneg_right hhalf hBp.le)
  have hpath₀ := DiskCovering.N23.Lower.Geometry.DiskConeInclusion.angle_triangle A B W₀
  have hpath₁ := DiskCovering.N23.Lower.Geometry.DiskConeInclusion.angle_triangle W₀ B H
  have hpath₂ := DiskCovering.N23.Lower.Geometry.DiskConeInclusion.angle_triangle H B W₁
  rw [angle_symm H W₁,angle_symm W₁ B] at hpath₂
  have htwice : 2*angle A B ≤
      Real.arcsin (U*Real.sin (Real.pi*p)/length A)+angle A W₀+angle W₀ H+
      Real.arcsin (U*Real.sin (Real.pi*p)/length B)+angle B W₁+angle W₁ H := by
    linarith only [hchord,h₀,h₁,hpath₀,hpath₁,hpath₂]
  unfold original viewShare
  have hh := div_le_div_of_nonneg_right htwice (show 0 ≤ 4*Real.pi by positivity)
  convert hh using 1 <;> field_simp [Real.pi_ne_zero] <;> ring

theorem mixed_tip {A H W : Point} {a p ω : ℝ}
    (ha : a ∈ physicalDomain U) (hp : p ∈ Set.Icc (0 : ℝ) (1/2))
    (hω : ω ∈ Set.Icc (0 : ℝ) 1)
    (hw : U*(radialT U a-1) ≤ length W)
    (hA : sqDist W A ≤ U^2) (hH : sqDist W H ≤ U^2)
    (hHrad : U < length H) :
    original A H W p ≤ port a-ω*normal a/4+ω*radialAngle H/4-
      (1-Real.sin (Real.pi*p))*DiskCovering.N23.Lower.Geometry.SharedEarPhase.loss a := by
  have h₀ := mul_le_mul_of_nonneg_left (phase_bound ha hp hw hA hH) (sub_nonneg.mpr hω.2)
  have h₁ := mul_le_mul_of_nonneg_left (tip_bound ha hp hw hA hH hHrad) hω.1
  have hl := DiskCovering.N23.Lower.Geometry.SharedEarPhase.phasePort_le ha hp
  nlinarith only [h₀,h₁,hl]

theorem mixed_endpoint {A H W : Point} {a p ω : ℝ}
    (ha : a ∈ physicalDomain U) (hp : p ∈ Set.Icc (0 : ℝ) (1/2))
    (hω : ω ∈ Set.Icc (0 : ℝ) 1)
    (hw : U*(radialT U a-1) ≤ length W)
    (hA : sqDist W A ≤ U^2) (hH : sqDist W H ≤ U^2)
    (hArad : U < length A) :
    original A H W p ≤ port a-ω*normal a/4+ω*radialAngle A/4-
      (1-Real.sin (Real.pi*p))*((1-ω)*DiskCovering.N23.Lower.Geometry.SharedEarPhase.loss a+ω*radialAngle A/4)-
      ω*(wide a-2*normal a)/4 := by
  have h₀ := mul_le_mul_of_nonneg_left (phase_bound ha hp hw hA hH) (sub_nonneg.mpr hω.2)
  have h₁ := mul_le_mul_of_nonneg_left (endpoint_bound ha hp hw hA hH hArad) hω.1
  have hl := mul_le_mul_of_nonneg_left (DiskCovering.N23.Lower.Geometry.SharedEarPhase.phasePort_le ha hp) (sub_nonneg.mpr hω.2)
  simp only [port,DiskCovering.N23.Lower.Geometry.SharedEarPhase.loss] at h₀ h₁ hl ⊢
  nlinarith only [h₀,h₁,hl]

end
end DiskCovering.N23.Lower.Geometry.SharedEarPort
