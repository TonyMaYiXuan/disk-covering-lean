module

public import DiskCovering.N12.Lower.Candidate.ActualInputs
meta import DiskCovering.N12.Lower.Candidate.ActualInputs

@[expose] public section
/-! The actual finite gates for the original candidate input. -/
namespace DiskCovering.N12.Lower.Candidate
open Root (kktBounds)
open scoped BigOperators

theorem intervalChain_pivots : intervalChain.map Prod.fst = pivots := by rfl

theorem initialInterval_checked : ∀ i j, Exact.Interval.CheckSubset
    (edgeBounds stressEdges (fun e => kktBounds (stressWeightIndex e)) i j) (intervalState0 i j) := by native_decide

theorem intervalReplay_checked :
    (networkEncodingCheck && intervalChainCheck intervalState0 intervalChain) = true := by native_decide

theorem networkEncodings_checked : networkEncodingCheck = true :=
  (Bool.and_eq_true_iff.mp intervalReplay_checked).1

theorem intervalChain_checked : intervalChainCheck intervalState0 intervalChain = true :=
  (Bool.and_eq_true_iff.mp intervalReplay_checked).2

theorem finalBounds_eq : finalBounds intervalState0 intervalChain = intervalState18 := by rfl

theorem anchor_conductances_nonneg : ∀ i j : Fin 9,
    0 ≤ (intervalState18 (Fin.castAdd 18 i) (Fin.castAdd 18 j)).lo := by native_decide

theorem cosLower_checked : ∀ d : Fin 4,
    Exact.Interval.RationalTrig.checkCosRadian ((d.val+1)*delta) (cosLower d) 1 = true := by native_decide

theorem hessian_checked : Energy.Graph.GramDomination.check
    (fun i j => ∑ e, lowerCoefficient e * frequency e i * frequency e j) hessianCertificate = true := by native_decide

end DiskCovering.N12.Lower.Candidate
