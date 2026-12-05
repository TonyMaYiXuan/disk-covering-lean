module

public import DiskCovering.N23.Lower.R1.CappedMixed.Distinct7Check
public import DiskCovering.N23.Lower.R1.CappedScalarSound
public import DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound

@[expose] public section

/-! Whole-domain consumers of the supplied scalar comparisons. -/
namespace DiskCovering.N23.R1.CappedMixed.Distinct7Price
open SupportCapacity Geometry CappedScalarSource Distinct7Data Distinct7Check
noncomputable section

theorem N0_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    pricedEnvelope .E U (13 / 100) a+((33 / 20) : ℝ)*a ≤ (N0Bound : ℝ) := by
  have h := CappedScalarSound.sound N0_checked ha
  convert h using 1
  simp [CappedScalarSound.value,CappedScalarSound.atomValue,N0,N0Atom0,N0Atom1,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]

theorem P0_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    SharedEarPhase.exactPort (13 / 100) (8 / 125) a+((33 / 20) : ℝ)*a ≤ (P0Bound : ℝ) := by
  have h := CappedScalarSound.sound P0_checked ha
  convert h using 1
  simp [CappedScalarSound.value,CappedScalarSound.atomValue,P0,P0Atom0,P0Atom1,P0Atom2,P0Atom3,P0Atom4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,SharedEarPhase.exactPort,SharedEarShadow.port,SharedEarShadow.normal,basicCapacity,BasicKind.shift,BasicKind.span,SharedEarShadow.wide]
  ring

theorem N1_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    pricedEnvelope .E U (13 / 100) a+((33 / 20) : ℝ)*OneCapEnvelope.allowance a ≤ (N1Bound : ℝ) := by
  have h := CappedScalarSound.sound N1_checked ha
  convert h using 1
  simp [CappedScalarSound.value,CappedScalarSound.atomValue,N1,N1Atom0,N1Atom1,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]

theorem P1_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    SharedEarPhase.exactPort (13 / 100) (8 / 125) a+((33 / 20) : ℝ)*OneCapEnvelope.allowance a ≤ (P1Bound : ℝ) := by
  have h := CappedScalarSound.sound P1_checked ha
  convert h using 1
  simp [CappedScalarSound.value,CappedScalarSound.atomValue,P1,P1Atom0,P1Atom1,P1Atom2,P1Atom3,P1Atom4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,SharedEarPhase.exactPort,SharedEarShadow.port,SharedEarShadow.normal,basicCapacity,BasicKind.shift,BasicKind.span,SharedEarShadow.wide]
  ring

theorem N2_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    pricedEnvelope .E U (13 / 100) a+((33 / 20) : ℝ)*SharedCapPhasePriceSound.cap a ≤ (N2Bound : ℝ) := by
  have h := CappedScalarSound.sound N2_checked ha
  convert h using 1
  simp [CappedScalarSound.value,CappedScalarSound.atomValue,N2,N2Atom0,N2Atom1,N2Atom2,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,SharedCapPhasePriceSound.cap,basicCapacity,BasicKind.shift,BasicKind.span]
  ring

theorem P2_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    SharedEarPhase.exactPort (13 / 100) (8 / 125) a+((33 / 20) : ℝ)*SharedCapPhasePriceSound.cap a ≤ (P2Bound : ℝ) := by
  have h := CappedScalarSound.sound P2_checked ha
  convert h using 1
  simp [CappedScalarSound.value,CappedScalarSound.atomValue,P2,P2Atom0,P2Atom1,P2Atom2,P2Atom3,P2Atom4,P2Atom5,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,SharedEarPhase.exactPort,SharedEarShadow.port,SharedEarShadow.normal,SharedCapPhasePriceSound.cap,basicCapacity,BasicKind.shift,BasicKind.span, SharedEarShadow.wide]
  ring

theorem P2small_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    SharedEarPhase.exactPort (13 / 100) (9 / 100) a+((33 / 20) : ℝ)*SharedCapPhasePriceSound.cap a ≤ (P2smallBound : ℝ) := by
  have h := CappedScalarSound.sound P2small_checked ha
  convert h using 1
  simp [CappedScalarSound.value,CappedScalarSound.atomValue,P2small,P2smallAtom0,P2smallAtom1,P2smallAtom2,P2smallAtom3,P2smallAtom4,P2smallAtom5,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,SharedEarPhase.exactPort,SharedEarShadow.port,SharedEarShadow.normal,SharedCapPhasePriceSound.cap,basicCapacity,BasicKind.shift,BasicKind.span, SharedEarShadow.wide]
  ring

theorem P2large_bound {a : ℝ} (ha : a ∈ physicalDomain U) (hlo : ((3 / 50) : ℝ) ≤ a) :
    SharedEarPhase.exactPort (13 / 100) (8 / 125) a+((33 / 20) : ℝ)*SharedCapPhasePriceSound.cap a ≤ (P2largeBound : ℝ) := by
  have hloCast : ((3/50 : ℚ) : ℝ) ≤ a := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using hlo
  have h := CappedScalarSound.soundOn P2large_checked ha hloCast
    (ha.2.trans CapEndpointEnvelope.maxArc_le_gapCap)
  convert h using 1
  simp [CappedScalarSound.value,CappedScalarSound.atomValue,P2large,P2largeAtom0,P2largeAtom1,P2largeAtom2,P2largeAtom3,P2largeAtom4,P2largeAtom5,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,SharedEarPhase.exactPort,SharedEarShadow.port,SharedEarShadow.normal,SharedCapPhasePriceSound.cap,basicCapacity,BasicKind.shift,BasicKind.span, SharedEarShadow.wide]
  ring

theorem budget0_0 : (6*N0Bound+2*P0Bound+(-71694362843 / 100000000000) : ℝ) < (1999 / 2000) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr Distinct7Check.budget0_0
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast ⊢
  exact hcast

theorem budget1_0 : (5*N0Bound+2*P0Bound+1*N1Bound+(-21481454281 / 25000000000) : ℝ) < (1999 / 2000) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr Distinct7Check.budget1_0
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast ⊢
  exact hcast

theorem budget1_1 : (6*N0Bound+1*P0Bound+1*P1Bound+(-21481454281 / 25000000000) : ℝ) < (1999 / 2000) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr Distinct7Check.budget1_1
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast ⊢
  exact hcast

theorem budget2_0 : (4*N0Bound+2*P0Bound+2*N2Bound+(-14531454281 / 20000000000) : ℝ) < (1999 / 2000) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr Distinct7Check.budget2_0
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast ⊢
  exact hcast

theorem budget2_1 : (5*N0Bound+1*P0Bound+1*N2Bound+1*P2Bound+(-14531454281 / 20000000000) : ℝ) < (1999 / 2000) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr Distinct7Check.budget2_1
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast ⊢
  exact hcast

theorem budget2_2_small : (6*N0Bound+2*P2smallBound+(-14531454281 / 20000000000) : ℝ) < (1999 / 2000) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr Distinct7Check.budget2_2_small
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast ⊢
  exact hcast

theorem budget2_2_large : (6*N0Bound+1*P2Bound+1*P2largeBound+(-14531454281 / 20000000000) : ℝ) < (1999 / 2000) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr Distinct7Check.budget2_2_large
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast ⊢
  exact hcast

end
end DiskCovering.N23.R1.CappedMixed.Distinct7Price
