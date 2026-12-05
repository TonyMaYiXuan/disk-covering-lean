module

public import DiskCovering.N23.Lower.R1.CappedMixed.Repeat61SharedCheck
public import DiskCovering.N23.Lower.R1.CappedScalarSound
public import DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound

@[expose] public section

/-! Whole-domain consumers of the supplied scalar comparisons. -/
namespace DiskCovering.N23.R1.CappedMixed.Repeat61SharedPrice
open SupportCapacity Geometry CappedScalarSource Repeat61SharedData Repeat61SharedCheck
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

theorem shared1_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    ((0 : ℝ)*((1 : ℝ)*(pricedEnvelope .E U 0 a)+(1 : ℝ)*(SharedEarPhase.exactPort 0 (8 / 125) a))+(1 : ℝ)*basicCapacity .G U a)+((8 / 5) : ℝ)*OneCapEnvelope.allowance a ≤ (shared1Bound : ℝ) := by
  have h := CappedScalarSound.sound shared1_checked ha
  convert h using 1
  simp [CappedScalarSound.value,CappedScalarSound.atomValue,shared1,shared1Atom0,shared1Atom1,shared1Atom2,shared1Atom3,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,SharedEarPhase.exactPort,SharedEarShadow.port,SharedEarShadow.normal,basicCapacity,BasicKind.shift,BasicKind.span,SharedEarShadow.wide]
  ring

theorem N2_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    (pricedEnvelope .E U 0 a)+((8 / 5) : ℝ)*SharedCapPhasePriceSound.cap a ≤ (N2Bound : ℝ) := by
  have h := CappedScalarSound.sound N2_checked ha
  convert h using 1
  simp [CappedScalarSound.value,CappedScalarSound.atomValue,N2,N2Atom0,N2Atom1,N2Atom2,N2Atom3,N2Atom4,N2Atom5,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,SharedCapPhasePriceSound.cap,basicCapacity,BasicKind.shift,BasicKind.span]
  ring

theorem shared2_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    ((0 : ℝ)*((1 : ℝ)*(pricedEnvelope .E U 0 a)+(1 : ℝ)*(SharedEarPhase.exactPort 0 (8 / 125) a))+(1 : ℝ)*basicCapacity .G U a)+((8 / 5) : ℝ)*SharedCapPhasePriceSound.cap a ≤ (shared2Bound : ℝ) := by
  have h := CappedScalarSound.sound shared2_checked ha
  convert h using 1
  simp [CappedScalarSound.value,CappedScalarSound.atomValue,shared2,shared2Atom0,shared2Atom1,shared2Atom2,shared2Atom3,shared2Atom4,shared2Atom5,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,SharedEarPhase.exactPort,SharedEarShadow.port,SharedEarShadow.normal,SharedCapPhasePriceSound.cap,basicCapacity,BasicKind.shift,BasicKind.span, SharedEarShadow.wide]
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

theorem budget10 : (3*N0Bound+2*P0Bound+1*far0Bound+1*shared1Bound+(-597922857 / 625000000) : ℝ) < (4999 / 5000) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr Repeat61SharedCheck.budget10
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast ⊢
  exact hcast

theorem budget21 : (1*N2Bound+2*N0Bound+2*P0Bound+1*far0Bound+1*shared2Bound+(-1293768571 / 1562500000) : ℝ) < (4999 / 5000) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr Repeat61SharedCheck.budget21
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast ⊢
  exact hcast

theorem budget22 : (3*N0Bound+1*P2Bound+1*P0Bound+1*far0Bound+1*shared2Bound+(-1293768571 / 1562500000) : ℝ) < (4999 / 5000) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr Repeat61SharedCheck.budget22
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast ⊢
  exact hcast

theorem budget23 : (3*N0Bound+2*P0Bound+1*far2Bound+1*shared2Bound+(-1293768571 / 1562500000) : ℝ) < (4999 / 5000) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr Repeat61SharedCheck.budget23
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast ⊢
  exact hcast

end
end DiskCovering.N23.R1.CappedMixed.Repeat61SharedPrice
