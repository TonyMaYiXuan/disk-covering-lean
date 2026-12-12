module

public import DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneSource
public import DiskCovering.N23.Lower.Residual.R1.CappedScalarSound
public import DiskCovering.N23.Lower.Geometry.VariableShadowSound
public import DiskCovering.N23.Lower.Geometry.SharedEarJointSound

@[expose] public section

/-! Each two-arc bound is derived from global one-variable or genuine
joint supporting lines. No real inequality is stored in its finite
certificate and no endpoint of an arc replaces the original arc. -/
namespace DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneSound
open Root (U U_lt_third gapCap)

open DiskCovering.Exact.Interval Energy.SupportCapacity DiskCovering.N23.Lower.Geometry DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneSource
noncomputable section

def value (d : Certificate) (z b : ℝ) : ℝ :=
  DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.value d.left z+DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.value d.right b+
    (variableWeight d : ℝ)*DiskCovering.N23.Lower.Geometry.VariableShadow.value d.variable.span z+
      DiskCovering.N23.Lower.Geometry.SharedEarJoint.value d.joint.shift z b/2

theorem sound {d : Certificate} (hd : check d=true) {z b : ℝ}
    (hz : z∈physicalDomain U) (hb : b∈physicalDomain U) : value d z b≤(d.bound : ℝ) := by
  rcases parts hd with ⟨hl,hr,hv,hj,hgate⟩
  obtain ⟨bl,sl,hbl,hsl,hvl⟩ := DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.sum_line hl hz
  obtain ⟨br,sr,hbr,hsr,hvr⟩ := DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.sum_line hr hb
  have hVanchor := Energy.SupportCapacity.TangentCertificate.anchor_mem_third
    (DiskCovering.N23.Lower.Geometry.VariableShadowCertificate.base_checked hv) U_lt_third
  have hVt := DiskCovering.N23.Lower.Geometry.VariableShadow.tangent (DiskCovering.N23.Lower.Geometry.VariableShadowCertificate.span_mem hv) hVanchor hz
  have hVv := DiskCovering.N23.Lower.Geometry.VariableShadowCertificate.value_upper hv
  have hVs : Contains (variableSlope d)
      (DiskCovering.N23.Lower.Geometry.VariableShadow.first d.variable.span d.variable.base.anchor) := by
    simpa only [variableSlope,Rat.cast_neg,Rat.cast_one,mul_neg_one,neg_neg] using
      scaleBounds_contains (DiskCovering.N23.Lower.Geometry.VariableShadowCertificate.negativeSlope_sound hv) (-1)
  have hVi := subBounds_contains (pointBounds_contains d.variable.value)
    (scaleBounds_contains hVs d.variable.base.anchor)
  have hJp := DiskCovering.N23.Lower.Geometry.SharedEarJointCertificate.check_parts hj
  have hLa := Energy.SupportCapacity.TangentCertificate.anchor_mem_third hJp.1 U_lt_third
  have hRa := Energy.SupportCapacity.TangentCertificate.anchor_mem_third hJp.2.1 U_lt_third
  rcases hJp.2.2.2 with ⟨hshift,hleft,hright,_,_,_,_,hdenL,hdenR,_,_⟩
  have hshiftR : (d.joint.shift : ℝ) ≤ 3/2 := by
    have hcast := (Rat.cast_le (K:=ℝ)).mpr hshift
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg] at hcast ⊢
    exact hcast
  have hJt := DiskCovering.N23.Lower.Geometry.SharedEarJoint.le_tangent hshiftR
    ⟨by exact_mod_cast hleft,hLa.2⟩ ⟨by exact_mod_cast hright,hRa.2⟩ hz hb
  have hJv := DiskCovering.N23.Lower.Geometry.SharedEarJointSound.value_upper hj
  have hJsL : Contains (jointLeft d)
      (DiskCovering.N23.Lower.Geometry.SharedEarJoint.firstLeft d.joint.shift d.joint.left.anchor d.joint.right.anchor) := by
    simpa only [jointLeft,DiskCovering.N23.Lower.Geometry.SharedEarJoint.firstLeft,Rat.cast_neg,Rat.cast_one,mul_neg_one,neg_neg] using
      scaleBounds_contains (DiskCovering.N23.Lower.Geometry.SharedEarJointSound.partial_contains hj d.joint.left hJp.1 hdenL) (-1)
  have hJsR : Contains (jointRight d)
      (DiskCovering.N23.Lower.Geometry.SharedEarJoint.firstRight d.joint.shift d.joint.left.anchor d.joint.right.anchor) := by
    simpa only [jointRight,DiskCovering.N23.Lower.Geometry.SharedEarJoint.firstRight,Rat.cast_neg,Rat.cast_one,mul_neg_one,neg_neg] using
      scaleBounds_contains (DiskCovering.N23.Lower.Geometry.SharedEarJointSound.partial_contains hj d.joint.right hJp.2.1 hdenR) (-1)
  have hJi := subBounds_contains (subBounds_contains (pointBounds_contains d.joint.value)
    (scaleBounds_contains hJsL d.joint.left.anchor)) (scaleBounds_contains hJsR d.joint.right.anchor)
  have hw : (0 : ℝ)≤(variableWeight d : ℝ) := by
    cases hc : d.close <;> norm_num [variableWeight,hc]
  have hV := mul_le_mul_of_nonneg_left (hVt.trans (add_le_add_left hVv _)) hw
  have hJtotal : DiskCovering.N23.Lower.Geometry.SharedEarJoint.value d.joint.shift z b≤(d.joint.value : ℝ)+
      DiskCovering.N23.Lower.Geometry.SharedEarJoint.firstLeft d.joint.shift d.joint.left.anchor d.joint.right.anchor*
        (z-(d.joint.left.anchor : ℝ))+
      DiskCovering.N23.Lower.Geometry.SharedEarJoint.firstRight d.joint.shift d.joint.left.anchor d.joint.right.anchor*
        (b-(d.joint.right.anchor : ℝ)) := by linarith only [hJt,hJv]
  have hJ := div_le_div_of_nonneg_right hJtotal (by norm_num : (0 : ℝ)≤2)
  have hI := addBounds_contains (addBounds_contains hbl hbr)
    (addBounds_contains (scaleBounds_contains hVi (variableWeight d))
      (scaleBounds_contains hJi (1/2)))
  have hSL := addBounds_contains hsl
    (addBounds_contains (scaleBounds_contains hVs (variableWeight d)) (scaleBounds_contains hJsL (1/2)))
  have hSR := addBounds_contains hsr (scaleBounds_contains hJsR (1/2))
  have hzBox : Contains ⟨0,gapCap⟩ z :=
    ⟨by simpa only [Rat.cast_zero] using hz.1,hz.2.trans DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap⟩
  have hbBox : Contains ⟨0,gapCap⟩ b :=
    ⟨by simpa only [Rat.cast_zero] using hb.1,hb.2.trans DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap⟩
  have hL := (mulBounds_contains hSL hzBox).2
  have hR := (mulBounds_contains hSR hbBox).2
  have hIupper := hI.2
  have hg : ((intercept d).hi : ℝ)+((mulBounds (slopeLeft d) ⟨0,gapCap⟩).hi : ℝ)+
      ((mulBounds (slopeRight d) ⟨0,gapCap⟩).hi : ℝ)≤(d.bound : ℝ) := by exact_mod_cast hgate
  norm_num only [Rat.cast_neg,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat,neg_mul,one_mul,neg_neg] at hIupper hL hR
  change (bl+br)+(((d.variable.value : ℝ)-
      DiskCovering.N23.Lower.Geometry.VariableShadow.first d.variable.span d.variable.base.anchor*(d.variable.base.anchor : ℝ))*
      (variableWeight d : ℝ)+
      (((d.joint.value : ℝ)-
        DiskCovering.N23.Lower.Geometry.SharedEarJoint.firstLeft d.joint.shift d.joint.left.anchor d.joint.right.anchor*
          (d.joint.left.anchor : ℝ))-
        DiskCovering.N23.Lower.Geometry.SharedEarJoint.firstRight d.joint.shift d.joint.left.anchor d.joint.right.anchor*
          (d.joint.right.anchor : ℝ))*(1/2))≤((intercept d).hi : ℝ) at hIupper
  change (sl+(DiskCovering.N23.Lower.Geometry.VariableShadow.first d.variable.span d.variable.base.anchor*(variableWeight d : ℝ)+
      DiskCovering.N23.Lower.Geometry.SharedEarJoint.firstLeft d.joint.shift d.joint.left.anchor d.joint.right.anchor*(1/2)))*z≤
      ((mulBounds (slopeLeft d) ⟨0,gapCap⟩).hi : ℝ) at hL
  change (sr+DiskCovering.N23.Lower.Geometry.SharedEarJoint.firstRight d.joint.shift d.joint.left.anchor d.joint.right.anchor*(1/2))*b≤
      ((mulBounds (slopeRight d) ⟨0,gapCap⟩).hi : ℝ) at hR
  unfold value
  nlinarith only [hvl,hvr,hV,hJ,hIupper,hL,hR,hg]

end
end DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneSound
