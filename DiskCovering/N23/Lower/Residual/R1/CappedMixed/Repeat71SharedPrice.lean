module

public import DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat71SharedCheck
public import DiskCovering.N23.Lower.Residual.R1.CappedScalarSound
public import DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound

@[expose] public section

/-! Whole-domain consumers of the supplied scalar comparisons. -/
namespace DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat71SharedPrice
open Root (U)
open Energy.SupportCapacity DiskCovering.N23.Lower.Residual.R1.CappedScalarSource DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat71SharedData DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat71SharedCheck
noncomputable section

theorem N0_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    (pricedEnvelope .E U (38 / 625) a)+((77 / 50) : ℝ)*a ≤ (N0Bound : ℝ) := by
  have h := DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.sound N0_checked ha
  convert h using 1
  simp [DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.value,DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.atomValue,N0,N0Atom0,N0Atom1,N0Atom2,N0Atom3,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

theorem far0_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    (((8 / 25) : ℝ)*(DiskCovering.N23.Lower.Geometry.SharedEarPhase.exactPort (19 / 100) (8 / 125) a)+((17 / 25) : ℝ)*DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal a)+((77 / 50) : ℝ)*a ≤ (far0Bound : ℝ) := by
  have h := DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.sound far0_checked ha
  convert h using 1
  simp [DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.value,DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.atomValue,far0,far0Atom0,far0Atom1,far0Atom2,far0Atom3,far0Atom4,far0Atom5,far0Atom6,far0Atom7,far0Atom8,far0Atom9,far0Atom10,far0Atom11,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,DiskCovering.N23.Lower.Geometry.SharedEarPhase.exactPort,DiskCovering.N23.Lower.Geometry.SharedEarShadow.port,DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal,basicCapacity,Energy.SupportCapacity.BasicKind.shift,Energy.SupportCapacity.BasicKind.span,DiskCovering.N23.Lower.Geometry.SharedEarShadow.wide]
  ring

theorem shared1_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    (((8 / 25) : ℝ)*((1 : ℝ)*(pricedEnvelope .E U (19 / 100) a)+(1 : ℝ)*(DiskCovering.N23.Lower.Geometry.SharedEarPhase.exactPort (19 / 100) (8 / 125) a))+((17 / 25) : ℝ)*basicCapacity .G U a)+((77 / 50) : ℝ)*DiskCovering.N23.Lower.Geometry.OneCapEnvelope.allowance a ≤ (shared1Bound : ℝ) := by
  have h := DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.sound shared1_checked ha
  convert h using 1
  simp [DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.value,DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.atomValue,shared1,shared1Atom0,shared1Atom1,shared1Atom2,shared1Atom3,shared1Atom4,shared1Atom5,shared1Atom6,shared1Atom7,shared1Atom8,shared1Atom9,shared1Atom10,shared1Atom11,shared1Atom12,shared1Atom13,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,DiskCovering.N23.Lower.Geometry.SharedEarPhase.exactPort,DiskCovering.N23.Lower.Geometry.SharedEarShadow.port,DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal,basicCapacity,Energy.SupportCapacity.BasicKind.shift,Energy.SupportCapacity.BasicKind.span,DiskCovering.N23.Lower.Geometry.SharedEarShadow.wide]
  ring

theorem budget10 : (5*N0Bound+1*far0Bound+1*shared1Bound+(-39960059989 / 50000000000) : ℝ) < (4999 / 5000) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat71SharedCheck.budget10
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast ⊢
  exact hcast

end
end DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat71SharedPrice
