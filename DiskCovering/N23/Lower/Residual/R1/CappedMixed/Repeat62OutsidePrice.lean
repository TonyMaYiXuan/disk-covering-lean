module

public import DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat62OutsideCheck
public import DiskCovering.N23.Lower.Residual.R1.CappedScalarSound
public import DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound

@[expose] public section

/-! Whole-domain consumers of the supplied scalar comparisons. -/
namespace DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat62OutsidePrice
open Root (U)
open Energy.SupportCapacity DiskCovering.N23.Lower.Residual.R1.CappedScalarSource DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat62OutsideData DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat62OutsideCheck
noncomputable section

theorem N0_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    (pricedEnvelope .E U (2 / 25) a)+((39 / 20) : ℝ)*a ≤ (N0Bound : ℝ) := by
  have h := DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.sound N0_checked ha
  convert h using 1
  simp [DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.value,DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.atomValue,N0,N0Atom0,N0Atom1,N0Atom2,N0Atom3,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

theorem far0_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    ((1 : ℝ)*(DiskCovering.N23.Lower.Geometry.SharedEarPhase.exactPort (2 / 25) (8 / 125) a)+(0 : ℝ)*DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal a)+((39 / 20) : ℝ)*a ≤ (far0Bound : ℝ) := by
  have h := DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.sound far0_checked ha
  convert h using 1
  simp [DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.value,DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.atomValue,far0,far0Atom0,far0Atom1,far0Atom2,far0Atom3,far0Atom4,far0Atom5,far0Atom6,far0Atom7,far0Atom8,far0Atom9,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,DiskCovering.N23.Lower.Geometry.SharedEarPhase.exactPort,DiskCovering.N23.Lower.Geometry.SharedEarShadow.port,DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal,basicCapacity,Energy.SupportCapacity.BasicKind.shift,Energy.SupportCapacity.BasicKind.span,DiskCovering.N23.Lower.Geometry.SharedEarShadow.wide]
  ring

theorem shared0_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    ((1 : ℝ)*((0 : ℝ)*(pricedEnvelope .E U (2 / 25) a)+(2 : ℝ)*(DiskCovering.N23.Lower.Geometry.SharedEarPhase.exactPort (2 / 25) (8 / 125) a))+(0 : ℝ)*basicCapacity .G U a)+((39 / 20) : ℝ)*a ≤ (shared0Bound : ℝ) := by
  have h := DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.sound shared0_checked ha
  convert h using 1
  simp [DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.value,DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.atomValue,shared0,shared0Atom0,shared0Atom1,shared0Atom2,shared0Atom3,shared0Atom4,shared0Atom5,shared0Atom6,shared0Atom7,shared0Atom8,shared0Atom9,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,DiskCovering.N23.Lower.Geometry.SharedEarPhase.exactPort,DiskCovering.N23.Lower.Geometry.SharedEarShadow.port,DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal,basicCapacity,Energy.SupportCapacity.BasicKind.shift,Energy.SupportCapacity.BasicKind.span,DiskCovering.N23.Lower.Geometry.SharedEarShadow.wide]
  ring

theorem N1_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    (pricedEnvelope .E U (2 / 25) a)+((39 / 20) : ℝ)*DiskCovering.N23.Lower.Geometry.OneCapEnvelope.allowance a ≤ (N1Bound : ℝ) := by
  have h := DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.sound N1_checked ha
  convert h using 1
  simp [DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.value,DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.atomValue,N1,N1Atom0,N1Atom1,N1Atom2,N1Atom3,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

theorem far1_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    ((1 : ℝ)*(DiskCovering.N23.Lower.Geometry.SharedEarPhase.exactPort (2 / 25) (8 / 125) a)+(0 : ℝ)*DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal a)+((39 / 20) : ℝ)*DiskCovering.N23.Lower.Geometry.OneCapEnvelope.allowance a ≤ (far1Bound : ℝ) := by
  have h := DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.sound far1_checked ha
  convert h using 1
  simp [DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.value,DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.atomValue,far1,far1Atom0,far1Atom1,far1Atom2,far1Atom3,far1Atom4,far1Atom5,far1Atom6,far1Atom7,far1Atom8,far1Atom9,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,DiskCovering.N23.Lower.Geometry.SharedEarPhase.exactPort,DiskCovering.N23.Lower.Geometry.SharedEarShadow.port,DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal,basicCapacity,Energy.SupportCapacity.BasicKind.shift,Energy.SupportCapacity.BasicKind.span,DiskCovering.N23.Lower.Geometry.SharedEarShadow.wide]
  ring

theorem N2_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    (pricedEnvelope .E U (2 / 25) a)+((39 / 20) : ℝ)*DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound.cap a ≤ (N2Bound : ℝ) := by
  have h := DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.sound N2_checked ha
  convert h using 1
  simp [DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.value,DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.atomValue,N2,N2Atom0,N2Atom1,N2Atom2,N2Atom3,N2Atom4,N2Atom5,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound.cap,basicCapacity,Energy.SupportCapacity.BasicKind.shift,Energy.SupportCapacity.BasicKind.span]
  ring

theorem far2_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    ((1 : ℝ)*(DiskCovering.N23.Lower.Geometry.SharedEarPhase.exactPort (2 / 25) (8 / 125) a)+(0 : ℝ)*DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal a)+((39 / 20) : ℝ)*DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound.cap a ≤ (far2Bound : ℝ) := by
  have h := DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.sound far2_checked ha
  convert h using 1
  simp [DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.value,DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.atomValue,far2,far2Atom0,far2Atom1,far2Atom2,far2Atom3,far2Atom4,far2Atom5,far2Atom6,far2Atom7,far2Atom8,far2Atom9,far2Atom10,far2Atom11,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,DiskCovering.N23.Lower.Geometry.SharedEarPhase.exactPort,DiskCovering.N23.Lower.Geometry.SharedEarShadow.port,DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal,DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound.cap,basicCapacity,Energy.SupportCapacity.BasicKind.shift,Energy.SupportCapacity.BasicKind.span, DiskCovering.N23.Lower.Geometry.SharedEarShadow.wide]
  ring

theorem budget0 : (4*N0Bound+2*far0Bound+1*shared0Bound+(-20943991423 / 25000000000) : ℝ) < (4999 / 5000) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat62OutsideCheck.budget0
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast ⊢
  exact hcast

theorem budget11 : (1*N1Bound+3*N0Bound+2*far0Bound+1*shared0Bound+(-20118991423 / 20000000000) : ℝ) < (4999 / 5000) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat62OutsideCheck.budget11
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast ⊢
  exact hcast

theorem budget12 : (4*N0Bound+1*far1Bound+1*far0Bound+1*shared0Bound+(-20118991423 / 20000000000) : ℝ) < (4999 / 5000) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat62OutsideCheck.budget12
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast ⊢
  exact hcast

theorem budget23 : (2*N2Bound+2*N0Bound+2*far0Bound+1*shared0Bound+(-42456974269 / 50000000000) : ℝ) < (4999 / 5000) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat62OutsideCheck.budget23
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast ⊢
  exact hcast

theorem budget24 : (1*N2Bound+3*N0Bound+1*far2Bound+1*far0Bound+1*shared0Bound+(-42456974269 / 50000000000) : ℝ) < (4999 / 5000) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat62OutsideCheck.budget24
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast ⊢
  exact hcast

theorem budget25 : (4*N0Bound+2*far2Bound+1*shared0Bound+(-42456974269 / 50000000000) : ℝ) < (4999 / 5000) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat62OutsideCheck.budget25
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast ⊢
  exact hcast

end
end DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat62OutsidePrice
