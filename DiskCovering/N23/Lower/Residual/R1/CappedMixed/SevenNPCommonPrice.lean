module

public import DiskCovering.N23.Lower.Residual.R1.CappedMixed.SevenNPCommonCheck
public import DiskCovering.N23.Lower.Residual.R1.CappedScalarSound
public import DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound

@[expose] public section

/-! Whole-domain consumers of the supplied scalar comparisons. -/
namespace DiskCovering.N23.Lower.Residual.R1.CappedMixed.SevenNPCommonPrice
open Root (U)
open Energy.SupportCapacity DiskCovering.N23.Lower.Residual.R1.CappedScalarSource DiskCovering.N23.Lower.Residual.R1.CappedMixed.SevenNPCommonData DiskCovering.N23.Lower.Residual.R1.CappedMixed.SevenNPCommonCheck
noncomputable section

theorem normal_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    pricedEnvelope .E U (123/1000) a+(177/100 : ℝ)*a ≤ (normalBound : ℝ) := by
  have h := DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.sound normal_checked ha
  convert h using 1
  simp [DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.value,DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.atomValue,normal,normalAtom0,normalAtom1,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]

theorem endpoint_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    pricedEnvelope .E U (123/1000) a+(177/100 : ℝ)*DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound.cap a ≤ (endpointBound : ℝ) := by
  have h := DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.sound endpoint_checked ha
  convert h using 1
  simp [DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.value,DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.atomValue,endpoint,endpointAtom0,endpointAtom1,endpointAtom2,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound.cap,basicCapacity,Energy.SupportCapacity.BasicKind.shift,Energy.SupportCapacity.BasicKind.span]
  ring

theorem phase_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    -(123/1000 : ℝ)/2+DiskCovering.N23.Lower.Geometry.SharedEarPhase.phaseMaximum (123/1000) (63/1000) ≤ (phaseBound : ℝ) := by
  have h := DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.sound phase_checked ha
  convert h using 1
  simp [DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.value,DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.atomValue,phase,phaseAtom0,phaseAtom1,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

end
end DiskCovering.N23.Lower.Residual.R1.CappedMixed.SevenNPCommonPrice
