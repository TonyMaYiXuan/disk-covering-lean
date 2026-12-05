module

public import DiskCovering.N23.Lower.R1.CappedMixed.Repeat61OutsideCheck
public import DiskCovering.N23.Lower.R1.CappedScalarSound
public import DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound

@[expose] public section

/-! Whole-domain consumers of the supplied scalar comparisons. -/
namespace DiskCovering.N23.R1.CappedMixed.Repeat61OutsidePrice
open SupportCapacity Geometry CappedScalarSource Repeat61OutsideData Repeat61OutsideCheck
noncomputable section

theorem N0_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    (pricedEnvelope .E U 0 a)+((8 / 5) : ℝ)*a ≤ (N0Bound : ℝ) := by
  have h := CappedScalarSound.sound N0_checked ha
  convert h using 1
  simp [CappedScalarSound.value,CappedScalarSound.atomValue,N0,N0Atom0,N0Atom1,N0Atom2,N0Atom3,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

theorem P0_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    (SharedEarPhase.exactPort 0 (8 / 125) a)+((8 / 5) : ℝ)*a ≤ (P0Bound : ℝ) := by
  have h := CappedScalarSound.sound P0_checked ha
  convert h using 1
  simp [CappedScalarSound.value,CappedScalarSound.atomValue,P0,P0Atom0,P0Atom1,P0Atom2,P0Atom3,P0Atom4,P0Atom5,P0Atom6,P0Atom7,P0Atom8,P0Atom9,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,SharedEarPhase.exactPort,SharedEarShadow.port,SharedEarShadow.normal,basicCapacity,BasicKind.shift,BasicKind.span,SharedEarShadow.wide]
  ring

theorem far0_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    ((0 : ℝ)*(SharedEarPhase.exactPort 0 (8 / 125) a)+(1 : ℝ)*SharedEarShadow.normal a)+((8 / 5) : ℝ)*a ≤ (far0Bound : ℝ) := by
  have h := CappedScalarSound.sound far0_checked ha
  convert h using 1
  simp [CappedScalarSound.value,CappedScalarSound.atomValue,far0,far0Atom0,far0Atom1,far0Atom2,far0Atom3,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,SharedEarPhase.exactPort,SharedEarShadow.port,SharedEarShadow.normal,basicCapacity,BasicKind.shift,BasicKind.span,SharedEarShadow.wide]
  ring

theorem shared0_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    ((0 : ℝ)*((1 : ℝ)*(pricedEnvelope .E U 0 a)+(1 : ℝ)*(SharedEarPhase.exactPort 0 (8 / 125) a))+(1 : ℝ)*basicCapacity .G U a)+((8 / 5) : ℝ)*a ≤ (shared0Bound : ℝ) := by
  have h := CappedScalarSound.sound shared0_checked ha
  convert h using 1
  simp [CappedScalarSound.value,CappedScalarSound.atomValue,shared0,shared0Atom0,shared0Atom1,shared0Atom2,shared0Atom3,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,SharedEarPhase.exactPort,SharedEarShadow.port,SharedEarShadow.normal,basicCapacity,BasicKind.shift,BasicKind.span,SharedEarShadow.wide]
  ring

theorem N1_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    (pricedEnvelope .E U 0 a)+((8 / 5) : ℝ)*OneCapEnvelope.allowance a ≤ (N1Bound : ℝ) := by
  have h := CappedScalarSound.sound N1_checked ha
  convert h using 1
  simp [CappedScalarSound.value,CappedScalarSound.atomValue,N1,N1Atom0,N1Atom1,N1Atom2,N1Atom3,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

theorem P1_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    (SharedEarPhase.exactPort 0 (8 / 125) a)+((8 / 5) : ℝ)*OneCapEnvelope.allowance a ≤ (P1Bound : ℝ) := by
  have h := CappedScalarSound.sound P1_checked ha
  convert h using 1
  simp [CappedScalarSound.value,CappedScalarSound.atomValue,P1,P1Atom0,P1Atom1,P1Atom2,P1Atom3,P1Atom4,P1Atom5,P1Atom6,P1Atom7,P1Atom8,P1Atom9,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,SharedEarPhase.exactPort,SharedEarShadow.port,SharedEarShadow.normal,basicCapacity,BasicKind.shift,BasicKind.span,SharedEarShadow.wide]
  ring

theorem far1_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    ((0 : ℝ)*(SharedEarPhase.exactPort 0 (8 / 125) a)+(1 : ℝ)*SharedEarShadow.normal a)+((8 / 5) : ℝ)*OneCapEnvelope.allowance a ≤ (far1Bound : ℝ) := by
  have h := CappedScalarSound.sound far1_checked ha
  convert h using 1
  simp [CappedScalarSound.value,CappedScalarSound.atomValue,far1,far1Atom0,far1Atom1,far1Atom2,far1Atom3,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,SharedEarPhase.exactPort,SharedEarShadow.port,SharedEarShadow.normal,basicCapacity,BasicKind.shift,BasicKind.span,SharedEarShadow.wide]
  ring

theorem N2_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    (pricedEnvelope .E U 0 a)+((8 / 5) : ℝ)*SharedCapPhasePriceSound.cap a ≤ (N2Bound : ℝ) := by
  have h := CappedScalarSound.sound N2_checked ha
  convert h using 1
  simp [CappedScalarSound.value,CappedScalarSound.atomValue,N2,N2Atom0,N2Atom1,N2Atom2,N2Atom3,N2Atom4,N2Atom5,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,SharedCapPhasePriceSound.cap,basicCapacity,BasicKind.shift,BasicKind.span]
  ring

theorem P2_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    (SharedEarPhase.exactPort 0 (8 / 125) a)+((8 / 5) : ℝ)*SharedCapPhasePriceSound.cap a ≤ (P2Bound : ℝ) := by
  have h := CappedScalarSound.sound P2_checked ha
  convert h using 1
  simp [CappedScalarSound.value,CappedScalarSound.atomValue,P2,P2Atom0,P2Atom1,P2Atom2,P2Atom3,P2Atom4,P2Atom5,P2Atom6,P2Atom7,P2Atom8,P2Atom9,P2Atom10,P2Atom11,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,SharedEarPhase.exactPort,SharedEarShadow.port,SharedEarShadow.normal,SharedCapPhasePriceSound.cap,basicCapacity,BasicKind.shift,BasicKind.span, SharedEarShadow.wide]
  ring

theorem far2_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    ((0 : ℝ)*(SharedEarPhase.exactPort 0 (8 / 125) a)+(1 : ℝ)*SharedEarShadow.normal a)+((8 / 5) : ℝ)*SharedCapPhasePriceSound.cap a ≤ (far2Bound : ℝ) := by
  have h := CappedScalarSound.sound far2_checked ha
  convert h using 1
  simp [CappedScalarSound.value,CappedScalarSound.atomValue,far2,far2Atom0,far2Atom1,far2Atom2,far2Atom3,far2Atom4,far2Atom5,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,SharedEarPhase.exactPort,SharedEarShadow.port,SharedEarShadow.normal,SharedCapPhasePriceSound.cap,basicCapacity,BasicKind.shift,BasicKind.span, SharedEarShadow.wide]
  ring

theorem budget0 : (3*N0Bound+2*P0Bound+1*far0Bound+1*shared0Bound+(-1918768571 / 2343750000) : ℝ) < (4999 / 5000) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr Repeat61OutsideCheck.budget0
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast ⊢
  exact hcast

theorem budget11 : (1*N1Bound+2*N0Bound+2*P0Bound+1*far0Bound+1*shared0Bound+(-597922857 / 625000000) : ℝ) < (4999 / 5000) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr Repeat61OutsideCheck.budget11
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast ⊢
  exact hcast

theorem budget12 : (3*N0Bound+1*P1Bound+1*P0Bound+1*far0Bound+1*shared0Bound+(-597922857 / 625000000) : ℝ) < (4999 / 5000) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr Repeat61OutsideCheck.budget12
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast ⊢
  exact hcast

theorem budget13 : (3*N0Bound+2*P0Bound+1*far1Bound+1*shared0Bound+(-597922857 / 625000000) : ℝ) < (4999 / 5000) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr Repeat61OutsideCheck.budget13
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast ⊢
  exact hcast

theorem budget24 : (2*N2Bound+1*N0Bound+2*P0Bound+1*far0Bound+1*shared0Bound+(-1293768571 / 1562500000) : ℝ) < (4999 / 5000) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr Repeat61OutsideCheck.budget24
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast ⊢
  exact hcast

theorem budget25 : (1*N2Bound+2*N0Bound+1*P2Bound+1*P0Bound+1*far0Bound+1*shared0Bound+(-1293768571 / 1562500000) : ℝ) < (4999 / 5000) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr Repeat61OutsideCheck.budget25
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast ⊢
  exact hcast

theorem budget26 : (1*N2Bound+2*N0Bound+2*P0Bound+1*far2Bound+1*shared0Bound+(-1293768571 / 1562500000) : ℝ) < (4999 / 5000) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr Repeat61OutsideCheck.budget26
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast ⊢
  exact hcast

theorem budget27 : (3*N0Bound+2*P2Bound+1*far0Bound+1*shared0Bound+(-1293768571 / 1562500000) : ℝ) < (4999 / 5000) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr Repeat61OutsideCheck.budget27
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast ⊢
  exact hcast

theorem budget28 : (3*N0Bound+1*P2Bound+1*P0Bound+1*far2Bound+1*shared0Bound+(-1293768571 / 1562500000) : ℝ) < (4999 / 5000) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr Repeat61OutsideCheck.budget28
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast ⊢
  exact hcast

end
end DiskCovering.N23.R1.CappedMixed.Repeat61OutsidePrice
