module

public import DiskCovering.N23.Lower.R1.CappedMixed.SevenNPCommonCheck
public import DiskCovering.N23.Lower.R1.CappedScalarSound
public import DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound

@[expose] public section

/-! Whole-domain consumers of the supplied scalar comparisons. -/
namespace DiskCovering.N23.R1.CappedMixed.SevenNPCommonPrice
open SupportCapacity Geometry CappedScalarSource SevenNPCommonData SevenNPCommonCheck
noncomputable section

theorem normal_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    pricedEnvelope .E U (123/1000) a+(177/100 : ℝ)*a ≤ (normalBound : ℝ) := by
  have h := CappedScalarSound.sound normal_checked ha
  convert h using 1
  simp [CappedScalarSound.value,CappedScalarSound.atomValue,normal,normalAtom0,normalAtom1,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]

theorem endpoint_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    pricedEnvelope .E U (123/1000) a+(177/100 : ℝ)*SharedCapPhasePriceSound.cap a ≤ (endpointBound : ℝ) := by
  have h := CappedScalarSound.sound endpoint_checked ha
  convert h using 1
  simp [CappedScalarSound.value,CappedScalarSound.atomValue,endpoint,endpointAtom0,endpointAtom1,endpointAtom2,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,SharedCapPhasePriceSound.cap,basicCapacity,BasicKind.shift,BasicKind.span]
  ring

theorem phase_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    -(123/1000 : ℝ)/2+SharedEarPhase.phaseMaximum (123/1000) (63/1000) ≤ (phaseBound : ℝ) := by
  have h := CappedScalarSound.sound phase_checked ha
  convert h using 1
  simp [CappedScalarSound.value,CappedScalarSound.atomValue,phase,phaseAtom0,phaseAtom1,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

end
end DiskCovering.N23.R1.CappedMixed.SevenNPCommonPrice
