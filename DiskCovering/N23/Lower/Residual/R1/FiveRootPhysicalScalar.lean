module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSound
public import DiskCovering.N23.Lower.Geometry.SharedEarTriangleSplit
public import DiskCovering.Energy.SupportCapacity.SupportCapacityThirdRadial

@[expose] public section

/-! Bind the fixed comparison functions back to the original physical
arc a. The inverse cosine is a proved identity for radialT U a, and
the interval endpoints follow from its exact radial equation. -/

namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPhysicalScalar
open Root (U U_lt_third U_pos gapCap upperRadiusQ)

open Energy.SupportCapacity DiskCovering.N23.Lower.Residual.R1.FiveRootPeakSource DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSound
noncomputable section

theorem comparisonScale_eq : (comparisonScale : ℝ)=1/U := by
  norm_num [comparisonScale,U,upperRadiusQ]

theorem mass_eq : (DiskCovering.N23.Lower.Geometry.EarCurvatureData.massQ : ℝ)=
    (comparisonScale : ℝ)^2-1 := by
  norm_num [DiskCovering.N23.Lower.Geometry.EarCurvatureData.massQ,comparisonScale,upperRadiusQ]

theorem radial_domain {a : ℝ} (ha : a ∈ physicalDomain U) :
    radialT U a ∈ Set.Icc (lowerEndpoint : ℝ)
      (Real.sqrt ((comparisonScale : ℝ)^2-1)) := by
  have h := DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha
  have hT : 0 ≤ radialT U a := by linarith only [h.2.2.1]
  have hprod : 0 ≤ 2*radialT U a*radialK U a := by
    exact mul_nonneg (by positivity) h.2.2.2.1
  have hsq : (Real.sqrt ((comparisonScale : ℝ)^2-1))^2=
      (comparisonScale : ℝ)^2-1 :=
    Real.sq_sqrt (by norm_num [comparisonScale])
  constructor
  · have he : (lowerEndpoint : ℝ)=1/U-1 := by
      simp only [lowerEndpoint,Rat.cast_sub,Rat.cast_one,comparisonScale_eq]
    simpa only [he] using h.1
  · apply nonneg_le_of_sq_le hT (Real.sqrt_nonneg _)
    rw [hsq]
    have hmass := h.2.2.2.2.2
    rw [mass_eq] at hmass
    linarith only [hmass,hprod]

theorem alpha_radial {a : ℝ} (ha : a ∈ physicalDomain U) :
    alpha (radialT U a)=Real.pi*a := by
  have h := DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha
  have hT : radialT U a ≠ 0 := by linarith only [h.2.2.1]
  have hmass := h.2.2.2.2.2
  rw [mass_eq] at hmass
  have hcos : Real.cos (Real.pi*a)=U*(radialT U a+radialK U a) := by
    unfold radialT radialK outerRadius
    field_simp [U_pos.ne']
    ring
  have hnum : (comparisonScale : ℝ)^2+(radialT U a)^2-1=
      2*radialT U a*(radialT U a+radialK U a) := by nlinarith only [hmass]
  have harg : ((comparisonScale : ℝ)^2+(radialT U a)^2-1)/
      (2*(comparisonScale : ℝ)*radialT U a)=Real.cos (Real.pi*a) := by
    rw [hnum,hcos,comparisonScale_eq]
    field_simp [U_pos.ne',hT]
  unfold alpha
  rw [harg]
  have hθ := Energy.SupportCapacity.ThirdRadius.angle_bounds U_pos U_lt_third ha
  exact Real.arccos_cos hθ.1 (by linarith only [hθ.2.2,Real.pi_pos])

theorem combined_identity {s z b c : ℝ}
    (hz : z ∈ physicalDomain U) (hb : b ∈ physicalDomain U) (hc : c ∈ physicalDomain U) :
    (constantPrice : ℝ)+near s (radialT U z)+
      (far s (radialT U b)+far s (radialT U c))/2=
      2*(222/1000+19767/100000)-(123/100)*(1-7*(gapCap : ℝ))+
      (123/100)*(z+b+c)+
      DiskCovering.N23.Lower.Geometry.SharedEarTriangleSplit.capacity s (radialT U z) b c := by
  simp only [near,far,alpha_radial hz,alpha_radial hb,alpha_radial hc]
  unfold DiskCovering.N23.Lower.Geometry.SharedEarTriangleSplit.capacity DiskCovering.N23.Lower.Geometry.SharedEarTriangleSplit.triangleAngle
    DiskCovering.N23.Lower.Geometry.SharedOwnerLens.ratio lengthRoot
  norm_num only [constantPrice,price,gapCap,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,
    Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat]
  field_simp [Real.pi_ne_zero]
  ring

end
end DiskCovering.N23.Lower.Residual.R1.FiveRootPhysicalScalar
