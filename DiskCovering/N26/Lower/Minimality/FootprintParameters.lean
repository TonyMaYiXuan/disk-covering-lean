module

public import DiskCovering.N26.Lower.Minimality.EndpointPrices
public import DiskCovering.N26.Lower.Minimality.OwnerTurns
public import DiskCovering.Energy.SupportCapacity.UnitCircleFootprint
public import DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open Geometry.Basic (length length_nonneg length_sq sqNorm)

open DiskCovering.N26.Lower.Minimality.EndpointPrices Energy.SupportCapacity.UnitCircleFootprint Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization
open Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
noncomputable section

private theorem cap_inverse : (q:ℝ) = 1/workingUpper := by norm_num [q,workingUpper]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem parameter_cos_check : Exact.Interval.RationalTrig.checkCosRadian (27/20) 0 (22/100) = true := by
  decide +kernel

/-- The aperture and the endpoint coordinates refer to the same actual site's norm. -/
private theorem site_parameter_domain {p : Point} {Y : ℝ} (hfar : 1-workingUpper ≤ length p)
    (hp1 : length p ≤ 1) (hY : Y∈Set.Icc (0:ℝ) Real.pi)
    (cosY : Real.cos Y ≤ (1+workingUpper^2-(length p)^2)/(2*workingUpper)) :
    ∃ y ∈ Set.Icc (0:ℝ) Y, footprint y = halfAngle workingUpper p ∧
      (length p / workingUpper) * Real.cos (footprint y) = (q:ℝ)-Real.cos y ∧
      (length p / workingUpper) * Real.sin (footprint y) = Real.sin y := by
  have hU := workingUpper_pos
  have hU1 : workingUpper < 1 := by norm_num [workingUpper]
  have hp : 0 < length p := by linarith
  have hnear : |length p-1| ≤ workingUpper := abs_le.mpr ⟨by linarith,by linarith⟩
  let c := (1+workingUpper^2-(length p)^2)/(2*workingUpper)
  have hcl : 0 ≤ c := by
    apply div_nonneg _ (by positivity)
    nlinarith only [mul_self_le_mul_self (length_nonneg _) hp1,sq_nonneg workingUpper]
  have hcu : c ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0<2*workingUpper)).2
    have hs := mul_self_le_mul_self (by linarith : 0 ≤ 1-workingUpper) hfar
    nlinarith
  let y := Real.arccos c
  have hy := Real.arccos_nonneg c
  have hcy : Real.cos y = c := Real.cos_arccos (by linarith only [hcl]) hcu
  have hy1 : y ≤ Y := by
    have hh := Real.arccos_le_arccos cosY
    rwa [Real.arccos_cos hY.1 hY.2] at hh
  let β := halfAngle workingUpper p
  have hβ := angle_mem hU.le hU1 hp hnear
  have hcb := cosine_bounds hU.le hU1 hp hnear
  have hcβ : Real.cos β = cosine workingUpper p := Real.cos_arccos (by linarith [hcb.1]) hcb.2
  have hcos : (length p / workingUpper) * Real.cos β = (q:ℝ)-Real.cos y := by
    rw [hcβ,hcy,cap_inverse]
    dsimp [cosine,c]
    field_simp [hp.ne',hU.ne']; ring
  have hnorm : (length p/workingUpper)^2 =
      ((q:ℝ)-Real.cos y)^2 + (Real.sin y)^2 := by
    have hcircle := Real.sin_sq_add_cos_sq y
    rw [hcy] at hcircle ⊢
    have hsin : (Real.sin y)^2=1-c^2 := by linarith
    rw [hsin,cap_inverse]
    dsimp [c]
    field_simp [hU.ne']; ring
  have hsyn : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy (Real.arccos_le_pi _)
  have hsb : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ.1
    (by linarith [hβ.2,Real.pi_pos])
  have hsin : (length p / workingUpper) * Real.sin β = Real.sin y := by
    have hbSquared := congrArg (fun x : ℝ => (length p/workingUpper)^2*x) (Real.sin_sq_add_cos_sq β)
    have hcSquared := congrArg (fun x : ℝ => x^2) hcos
    have he : ((length p/workingUpper)*Real.sin β)^2 = (Real.sin y)^2 := by
      nlinarith only [hcSquared,hbSquared,hnorm]
    calc
      _ = Real.sqrt (((length p/workingUpper)*Real.sin β)^2) :=
        (Real.sqrt_sq (mul_nonneg (div_nonneg hp.le hU.le) hsb)).symm
      _ = _ := by rw [he,Real.sqrt_sq hsyn]
  have hcospos : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1,Real.pi_pos],hβ.2⟩
  have hscale := div_pos hp hU
  have hφ : footprint y = β := by
    unfold footprint
    calc
      _ = Real.arctan (Real.tan β) := by
        rw [← hcos,← hsin,Real.tan_eq_sin_div_cos]
        congr 1
        field_simp [hscale.ne',hcospos.ne']
      _ = β := Real.arctan_tan (by linarith [hβ.1,Real.pi_pos]) hβ.2
  exact ⟨y,⟨hy,hy1⟩,hφ,by rwa [hφ],by rwa [hφ]⟩

/-- The aperture and the endpoint coordinates refer to the same actual site's norm. -/
theorem site_footprint_parameter {p : Point} (hfar : 1-workingUpper ≤ length p)
    (hwall : sqNorm p < 1-workingUpper^2) :
    ∃ y ∈ Set.Icc (0:ℝ) (27/20), footprint y = halfAngle workingUpper p ∧
      (length p / workingUpper) * Real.cos (footprint y) = (q:ℝ)-Real.cos y ∧
      (length p / workingUpper) * Real.sin (footprint y) = Real.sin y := by
  have hs : (length p)^2 < 1-workingUpper^2 := by rwa [length_sq]
  have hp1 : length p ≤ 1 := by
    by_contra! hp
    nlinarith only [hs,mul_self_lt_mul_self (by norm_num : (0:ℝ)≤1) hp,sq_nonneg workingUpper]
  apply site_parameter_domain hfar hp1 ⟨by norm_num,by linarith [Real.pi_gt_three]⟩
  have hc := (Exact.Interval.RationalTrig.cosRadianBounds_sound _ _ _ parameter_cos_check).2
  push_cast at hc
  apply (le_div_iff₀ (by positivity : 0<2*workingUpper)).2
  have hfactor : 0 ≤ 2 * workingUpper := by positivity
  calc
    _ ≤ (22 / 100 : ℝ) * (2 * workingUpper) := mul_le_mul_of_nonneg_right hc hfactor
    _ ≤ workingUpper * (2 * workingUpper) :=
      mul_le_mul_of_nonneg_right (by norm_num [workingUpper]) hfactor
    _ ≤ _ := by nlinarith only [hs]

/-- The complete physical radial interval of an unmodified source below U.
This bound only requires ordinary unit-disk containment. -/
theorem site_footprint_large {p : Point} (hfar : 1-workingUpper ≤ length p)
    (hp : length p ≤ 1) :
    ∃ y∈Set.Icc (0:ℝ) (3/2), footprint y=halfAngle workingUpper p ∧
      (length p/workingUpper)*Real.cos (footprint y)=(q:ℝ)-Real.cos y ∧
      (length p/workingUpper)*Real.sin (footprint y)=Real.sin y := by
  apply site_parameter_domain hfar hp ⟨by norm_num,by linarith [Real.pi_gt_three]⟩
  have check : Exact.Interval.RationalTrig.checkCosRadian (3/2) 0 (8/100)=true := by decide +kernel
  have hc := (Exact.Interval.RationalTrig.cosRadianBounds_sound _ _ _ check).2
  push_cast at hc
  apply (le_div_iff₀ (by positivity : 0<2*workingUpper)).2
  have hs := mul_self_le_mul_self (length_nonneg _) hp
  nlinarith only [hs,mul_le_mul_of_nonneg_right hc workingUpper_pos.le,
    show (16/100:ℝ)*workingUpper ≤ workingUpper^2 by norm_num [workingUpper]]

theorem owner_footprint_parameter {n : ℕ} {c : Fin n → Point}
    (C : BoundaryCycle c) (h : NormalizedCover c workingUpper) (i : Fin C.count) :
    ∃ y ∈ Set.Icc (0:ℝ) (27/20), footprint y = halfAngle workingUpper (c (C.owner i)) ∧
      (length (c (C.owner i)) / workingUpper) * Real.cos (footprint y) = (q:ℝ)-Real.cos y ∧
      (length (c (C.owner i)) / workingUpper) * Real.sin (footprint y) = Real.sin y :=
  site_footprint_parameter (Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far h.covering
    ((C.owner_range (C.owner i)).2 ⟨i,rfl⟩)) (h.radial_wall _)

/-- Endpoint shoelace and squared chord obtained when the two full footprints just meet. -/
theorem touching_endpoint_identities {u v y z : ℝ}
    (hc₁ : u*Real.cos (footprint y) = (q:ℝ)-Real.cos y)
    (hs₁ : u*Real.sin (footprint y) = Real.sin y)
    (hc₂ : v*Real.cos (footprint z) = (q:ℝ)-Real.cos z)
    (hs₂ : v*Real.sin (footprint z) = Real.sin z) :
    u*v*Real.sin (footprint y+footprint z) / 2 =
        ((q:ℝ)*(Real.sin y+Real.sin z)-Real.sin (y+z))/2 ∧
    u^2+v^2-2*u*v*Real.cos (footprint y+footprint z) = 2-2*Real.cos (y+z) := by
  have h₁ : u^2 = ((q:ℝ)-Real.cos y)^2+(Real.sin y)^2 := by
    rw [← hc₁,← hs₁]
    nlinarith only [congrArg (fun x : ℝ => u^2*x) (Real.sin_sq_add_cos_sq (footprint y))]
  have h₂ : v^2 = ((q:ℝ)-Real.cos z)^2+(Real.sin z)^2 := by
    rw [← hc₂,← hs₂]
    nlinarith only [congrArg (fun x : ℝ => v^2*x) (Real.sin_sq_add_cos_sq (footprint z))]
  constructor
  · calc
      _ = ((u * Real.sin (footprint y)) * (v * Real.cos (footprint z)) +
          (u * Real.cos (footprint y)) * (v * Real.sin (footprint z))) / 2 := by
        rw [Real.sin_add]
        ring
      _ = _ := by
        rw [hs₁,hc₂,hc₁,hs₂,Real.sin_add]
        ring
  · simp only [Real.cos_add]
    rw [h₁,h₂]
    have hu := congrArg₂ (fun x w : ℝ => x*w) hc₁ hc₂
    have hv := congrArg₂ (fun x w : ℝ => x*w) hs₁ hs₂
    nlinarith only [hu,hv,Real.sin_sq_add_cos_sq y,Real.sin_sq_add_cos_sq z]

end
end DiskCovering.N26.Lower.Minimality
