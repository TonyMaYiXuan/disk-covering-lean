module

public import DiskCovering.N23.Lower.Geometry.SharedShadowCapCheck
public import DiskCovering.N23.Lower.Geometry.CapAllowanceTangent
public import DiskCovering.N23.Lower.Geometry.ShadowTangentSound

@[expose] public section

/-! Full-domain one-selected-endpoint prices for a normal or an actual
short-ear port. All cap and shadow terms use the same physical arc. -/
namespace DiskCovering.N23.Lower.Geometry.SharedShadowCapPrice
open Root (U gapCap)

open Energy.SupportCapacity DiskCovering.N23.Lower.Geometry.SharedEarShadow
open DiskCovering.N23.Lower.Geometry.SharedShadowCapData DiskCovering.N23.Lower.Geometry.SharedShadowCapCheck
noncomputable section

theorem normal_allowance {a : ℝ} (ha : a ∈ physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal a+DiskCovering.N23.Lower.Geometry.OneCapEnvelope.allowance a ≤ (31081/100000 : ℝ) := by
  have hn := DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound normal_checked concaveOn_normal
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hd := DiskCovering.N23.Lower.Geometry.CapAllowanceTangent.affine_bound normalCap_checked normal_allowance_gate
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have he : (normal.price : ℝ)+(normalAllowancePrice : ℝ) = 0 := by
    exact_mod_cast normal_gate.1
  have hc : (normal.intercept : ℝ)+(normalAllowanceCost : ℝ) ≤ (31081/100000 : ℝ) := by
    have hcast := (Rat.cast_le (K:=ℝ)).mpr normal_gate.2
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow] at hcast ⊢
    exact hcast
  change DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal a ≤ (normal.intercept : ℝ)-(normal.price : ℝ)*a at hn
  have hp := congrArg (fun p : ℝ => p*a) he
  linarith only [hn,hd,hp,hc]

theorem port_allowance {a : ℝ} (ha : a ∈ physicalDomain U) :
    port a+DiskCovering.N23.Lower.Geometry.OneCapEnvelope.allowance a ≤ (187/625 : ℝ) := by
  have hn := DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound portNormal_checked concaveOn_normal
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hw := DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound portWide_checked concaveOn_wide
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hd := DiskCovering.N23.Lower.Geometry.CapAllowanceTangent.affine_bound portCap_checked port_allowance_gate
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have he : ((portNormal.price : ℝ)+(portWide.price : ℝ))/4+
      (portAllowancePrice : ℝ) = 0 := by
    exact_mod_cast port_gate.1
  have hc : ((portNormal.intercept : ℝ)+(portWide.intercept : ℝ))/4+
      (portAllowanceCost : ℝ) ≤ (187/625 : ℝ) := by
    have hcast := (Rat.cast_le (K:=ℝ)).mpr port_gate.2
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow] at hcast ⊢
    exact hcast
  change DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal a ≤
    (portNormal.intercept : ℝ)-(portNormal.price : ℝ)*a at hn
  change DiskCovering.N23.Lower.Geometry.SharedEarShadow.wide a ≤
    (portWide.intercept : ℝ)-(portWide.price : ℝ)*a at hw
  have hp := congrArg (fun p : ℝ => p*a) he
  rw [add_mul, div_mul_eq_mul_div] at hp
  unfold port
  nlinarith only [hn,hw,hd,hp,hc]

theorem normal_budget :
    4*(2063/10000 : ℝ)+2*(73/400)+31081/100000-1+6*(gapCap : ℝ) < 1 := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr budgets.1
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow] at hcast ⊢
  exact hcast

theorem port_budget :
    5*(2063/10000 : ℝ)+73/400+187/625-1+6*(gapCap : ℝ) < 1 := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr budgets.2
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow] at hcast ⊢
  exact hcast

end
end DiskCovering.N23.Lower.Geometry.SharedShadowCapPrice
