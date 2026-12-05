module

public import DiskCovering.N23.Lower.R1.CappedMixed.Distinct6Check
public import DiskCovering.N23.Lower.R1.CappedScalarSound
public import DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound

@[expose] public section

/-! Whole-domain consumers of the supplied scalar comparisons. -/
namespace DiskCovering.N23.R1.CappedMixed.Distinct6Price
open SupportCapacity Geometry CappedScalarSource Distinct6Data Distinct6Check
noncomputable section

theorem N0_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    pricedEnvelope .E U (2 / 25) a+((8 / 5) : ℝ)*a ≤ (N0Bound : ℝ) := by
  have h := CappedScalarSound.sound N0_checked ha
  convert h using 1
  simp [CappedScalarSound.value,CappedScalarSound.atomValue,N0,N0Atom0,N0Atom1,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]

theorem P0_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    SharedEarPhase.exactPort (2 / 25) (8 / 125) a+((8 / 5) : ℝ)*a ≤ (P0Bound : ℝ) := by
  have h := CappedScalarSound.sound P0_checked ha
  convert h using 1
  simp [CappedScalarSound.value,CappedScalarSound.atomValue,P0,P0Atom0,P0Atom1,P0Atom2,P0Atom3,P0Atom4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,SharedEarPhase.exactPort,SharedEarShadow.port,SharedEarShadow.normal,basicCapacity,BasicKind.shift,BasicKind.span,SharedEarShadow.wide]
  ring

theorem N1_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    pricedEnvelope .E U (2 / 25) a+((8 / 5) : ℝ)*OneCapEnvelope.allowance a ≤ (N1Bound : ℝ) := by
  have h := CappedScalarSound.sound N1_checked ha
  convert h using 1
  simp [CappedScalarSound.value,CappedScalarSound.atomValue,N1,N1Atom0,N1Atom1,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]

theorem P1_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    SharedEarPhase.exactPort (2 / 25) (8 / 125) a+((8 / 5) : ℝ)*OneCapEnvelope.allowance a ≤ (P1Bound : ℝ) := by
  have h := CappedScalarSound.sound P1_checked ha
  convert h using 1
  simp [CappedScalarSound.value,CappedScalarSound.atomValue,P1,P1Atom0,P1Atom1,P1Atom2,P1Atom3,P1Atom4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,SharedEarPhase.exactPort,SharedEarShadow.port,SharedEarShadow.normal,basicCapacity,BasicKind.shift,BasicKind.span,SharedEarShadow.wide]
  ring

theorem N2_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    pricedEnvelope .E U (2 / 25) a+((8 / 5) : ℝ)*SharedCapPhasePriceSound.cap a ≤ (N2Bound : ℝ) := by
  have h := CappedScalarSound.sound N2_checked ha
  convert h using 1
  simp [CappedScalarSound.value,CappedScalarSound.atomValue,N2,N2Atom0,N2Atom1,N2Atom2,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,SharedCapPhasePriceSound.cap,basicCapacity,BasicKind.shift,BasicKind.span]
  ring

theorem P2_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    SharedEarPhase.exactPort (2 / 25) (8 / 125) a+((8 / 5) : ℝ)*SharedCapPhasePriceSound.cap a ≤ (P2Bound : ℝ) := by
  have h := CappedScalarSound.sound P2_checked ha
  convert h using 1
  simp [CappedScalarSound.value,CappedScalarSound.atomValue,P2,P2Atom0,P2Atom1,P2Atom2,P2Atom3,P2Atom4,P2Atom5,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,SharedEarPhase.exactPort,SharedEarShadow.port,SharedEarShadow.normal,SharedCapPhasePriceSound.cap,basicCapacity,BasicKind.shift,BasicKind.span, SharedEarShadow.wide]
  ring

theorem budget0_0 : (4*N0Bound+4*P0Bound+(-7381305713 / 9375000000) : ℝ) < (491 / 500) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr Distinct6Check.budget0_0
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast ⊢
  exact hcast

theorem budget1_0 : (3*N0Bound+4*P0Bound+1*N1Bound+(-722922857 / 781250000) : ℝ) < (491 / 500) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr Distinct6Check.budget1_0
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast ⊢
  exact hcast

theorem budget1_1 : (4*N0Bound+3*P0Bound+1*P1Bound+(-722922857 / 781250000) : ℝ) < (491 / 500) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr Distinct6Check.budget1_1
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast ⊢
  exact hcast

theorem budget2_0 : (2*N0Bound+4*P0Bound+2*N2Bound+(-497922857 / 625000000) : ℝ) < (491 / 500) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr Distinct6Check.budget2_0
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast ⊢
  exact hcast

theorem budget2_1 : (3*N0Bound+3*P0Bound+1*N2Bound+1*P2Bound+(-497922857 / 625000000) : ℝ) < (491 / 500) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr Distinct6Check.budget2_1
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast ⊢
  exact hcast

theorem budget2_2 : (4*N0Bound+2*P0Bound+2*P2Bound+(-497922857 / 625000000) : ℝ) < (491 / 500) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr Distinct6Check.budget2_2
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast ⊢
  exact hcast

end
end DiskCovering.N23.R1.CappedMixed.Distinct6Price
