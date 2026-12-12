module

public import DiskCovering.N23.Lower.Geometry.DiskConeInclusion
public import DiskCovering.N23.Lower.Geometry.EarCurvature

@[expose] public section

/-! The normal and short-ear shadows retain the two original outside
Voronoi witnesses. The ear estimate uses the common chord at the same
time as the path through those witnesses and the same original ear. -/

namespace DiskCovering.N23.Lower.Geometry.SharedEarShadow
open Root (U U_pos)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le)

open Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.Geometry.Basic.VectorAngle
noncomputable section

abbrev normal := basicCapacity .F U

abbrev wide := basicCapacity .C U

def port (a : ℝ) : ℝ := (wide a+normal a)/4

theorem shared_ear_angle_of_half_chord {A H B W₀ W₁ : Point} {r t d₀ d₁ : ℝ}
    (hr : 0 < r) (hd₀ : 2*r < d₀) (hd₁ : 2*r < d₁)
    (ht : 0 ≤ t) (htr : t ≤ r)
    (hw₀ : d₀ ≤ length W₀) (hw₁ : d₁ ≤ length W₁)
    (hA : sqDist W₀ A ≤ r^2) (hH₀ : sqDist W₀ H ≤ r^2)
    (hH₁ : sqDist W₁ H ≤ r^2) (hB : sqDist W₁ B ≤ r^2)
    (hAB : edgeLength A B ≤ 2*t) :
    viewShare A B ≤
      (Real.arcsin ((r+t)/d₀)+Real.arcsin (r/d₀)+
        Real.arcsin ((r+t)/d₁)+Real.arcsin (r/d₁))/(4*Real.pi) := by
  have hW₀ : 2*r < length W₀ := hd₀.trans_le hw₀
  have hW₁ : 2*r < length W₁ := hd₁.trans_le hw₁
  have hAnear := length_lower_of_near (le_refl (length W₀))
    (length_le_of_sq_le hr.le hA)
  have hBnear := length_lower_of_near (le_refl (length W₁))
    (length_le_of_sq_le hr.le hB)
  have hAf : r < length A := by linarith only [hAnear,hW₀]
  have hBf : r < length B := by linarith only [hBnear,hW₁]
  have hAp : 0 < length A := hr.trans hAf
  have hBp : 0 < length B := hr.trans hBf
  have hhalf : edgeLength A B/2 ≤ t := by linarith only [hAB]
  have hchord := angle_le_arcsin_endpoints hAp hBp
    (hhalf.trans (htr.trans hAf.le)) (hhalf.trans (htr.trans hBf.le))
  have hca := Real.arcsin_le_arcsin
    (div_le_div_of_nonneg_right hhalf hAp.le)
  have hcb := Real.arcsin_le_arcsin
    (div_le_div_of_nonneg_right hhalf hBp.le)
  have hchord' : angle A B ≤ Real.arcsin (t/length A)+
      Real.arcsin (t/length B) := hchord.trans (add_le_add hca hcb)
  have hc₀ := DiskCovering.N23.Lower.Geometry.DiskConeInclusion.angle_add_aperture_le_of_le hr hW₀ ht htr hA
  have hc₁ := DiskCovering.N23.Lower.Geometry.DiskConeInclusion.angle_add_aperture_le_of_le hr hW₁ ht htr hB
  have h₀ := Real.arcsin_le_arcsin
    (div_le_div_of_nonneg_left (show 0 ≤ r+t by positivity)
      (show 0 < d₀ by linarith only [hr,hd₀]) hw₀)
  have h₁ := Real.arcsin_le_arcsin
    (div_le_div_of_nonneg_left (show 0 ≤ r+t by positivity)
      (show 0 < d₁ by linarith only [hr,hd₁]) hw₁)
  have hm₀ : angle W₀ H ≤ Real.arcsin (r/d₀) := by
    have hh := disk_center_view_bound hr.le
      (show r < d₀ by linarith only [hr,hd₀]) hw₀ hH₀
    exact (div_le_div_iff_of_pos_right (by positivity : 0 < 2*Real.pi)).mp hh
  have hm₁ : angle H W₁ ≤ Real.arcsin (r/d₁) := by
    rw [angle_symm H W₁]
    have hh := disk_center_view_bound hr.le
      (show r < d₁ by linarith only [hr,hd₁]) hw₁ hH₁
    exact (div_le_div_iff_of_pos_right (by positivity : 0 < 2*Real.pi)).mp hh
  have hp₀ := DiskCovering.N23.Lower.Geometry.DiskConeInclusion.angle_triangle A B W₀
  have hp₁ := DiskCovering.N23.Lower.Geometry.DiskConeInclusion.angle_triangle W₀ B H
  have hp₂ := DiskCovering.N23.Lower.Geometry.DiskConeInclusion.angle_triangle H B W₁
  rw [angle_symm W₀ A] at hc₀
  have hdouble : 2*angle A B ≤
      Real.arcsin ((r+t)/d₀)+Real.arcsin (r/d₀)+
        Real.arcsin ((r+t)/d₁)+Real.arcsin (r/d₁) := by
    linarith only [hchord',hc₀,hc₁,h₀,h₁,hm₀,hm₁,hp₀,hp₁,hp₂]
  have h := div_le_div_of_nonneg_right hdouble
    (by positivity : 0 ≤ 4*Real.pi)
  have hshare : 2*angle A B/(4*Real.pi) = viewShare A B := by
    unfold viewShare
    field_simp [Real.pi_ne_zero]; ring
  rwa [hshare] at h

theorem shared_ear_angle {A H B W₀ W₁ : Point} {r d₀ d₁ : ℝ}
    (hr : 0 < r) (hd₀ : 2*r < d₀) (hd₁ : 2*r < d₁)
    (hw₀ : d₀ ≤ length W₀) (hw₁ : d₁ ≤ length W₁)
    (hA : sqDist W₀ A ≤ r^2) (hH₀ : sqDist W₀ H ≤ r^2)
    (hH₁ : sqDist W₁ H ≤ r^2) (hB : sqDist W₁ B ≤ r^2)
    (hAB : edgeLength A B ≤ 2*r) :
    viewShare A B ≤
      (Real.arcsin (2*r/d₀)+Real.arcsin (r/d₀)+
        Real.arcsin (2*r/d₁)+Real.arcsin (r/d₁))/(4*Real.pi) := by
  have h := shared_ear_angle_of_half_chord hr hd₀ hd₁ hr.le (le_refl r)
    hw₀ hw₁ hA hH₀ hH₁ hB hAB
  simpa only [two_mul] using h

private theorem witness_ratio (c a : ℝ) :
    c*U/(U*(radialT U a-1)) = c/(radialT U a-1) := by
  rw [mul_comm c U, mul_div_mul_left _ _ U_pos.ne']

theorem normal_bound {A B W : Point} {a : ℝ}
    (ha : a ∈ physicalDomain U)
    (hw : U*(radialT U a-1) ≤ length W)
    (hA : sqDist W A ≤ U^2) (hB : sqDist W B ≤ U^2) :
    viewShare A B ≤ normal a := by
  have hT := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1
  have hd : U < U*(radialT U a-1) := by nlinarith only [hT,U_pos]
  have h := disk_view_bound U_pos.le hd hw hA hB
  have he : U/(U*(radialT U a-1)) = 1/(radialT U a-1) := by
    simpa only [one_mul] using witness_ratio 1 a
  simpa only [he,normal,basicCapacity,Energy.SupportCapacity.BasicKind.shift,Energy.SupportCapacity.BasicKind.span,Nat.cast_one,profile] using h

theorem short_ear_bound {A H B W₀ W₁ : Point} {a b : ℝ}
    (ha : a ∈ physicalDomain U) (hb : b ∈ physicalDomain U)
    (hw₀ : U*(radialT U a-1) ≤ length W₀)
    (hw₁ : U*(radialT U b-1) ≤ length W₁)
    (hA : sqDist W₀ A ≤ U^2) (hH₀ : sqDist W₀ H ≤ U^2)
    (hH₁ : sqDist W₁ H ≤ U^2) (hB : sqDist W₁ B ≤ U^2)
    (hAB : edgeLength A B ≤ 2*U) :
    viewShare A B ≤ port a+port b := by
  have hTa := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1
  have hTb := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial hb).2.2.1
  have h := shared_ear_angle U_pos
    (show 2*U < U*(radialT U a-1) by nlinarith only [hTa,U_pos])
    (show 2*U < U*(radialT U b-1) by nlinarith only [hTb,U_pos])
    hw₀ hw₁ hA hH₀ hH₁ hB hAB
  have h1a : U/(U*(radialT U a-1)) = 1/(radialT U a-1) := by
    simpa only [one_mul] using witness_ratio 1 a
  have h1b : U/(U*(radialT U b-1)) = 1/(radialT U b-1) := by
    simpa only [one_mul] using witness_ratio 1 b
  rw [witness_ratio 2 a,witness_ratio 2 b,h1a,h1b] at h
  simp only [port,wide,normal,basicCapacity,Energy.SupportCapacity.BasicKind.shift,Energy.SupportCapacity.BasicKind.span,
    Nat.cast_one,Nat.cast_ofNat,profile]
  convert h using 1; field_simp [Real.pi_ne_zero]; ring

end
end DiskCovering.N23.Lower.Geometry.SharedEarShadow
