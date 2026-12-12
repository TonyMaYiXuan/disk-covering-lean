module

public import DiskCovering.N29.Lower.B16.K11.AnchorWindowTable
public import DiskCovering.N29.Lower.B16.K11.AnchorInput
meta import DiskCovering.N29.Lower.B16.K11.AnchorWindowTable
meta import DiskCovering.N29.Lower.B16.K11.AnchorInput

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct

def addressAudit (m : T) : Bool := pairs.all (fun z => addressOK m z.1 z.2)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
/-- Recompute the phase addresses and interval containment for every selected
original word. Each phase row is validated separately, once for the whole bank. -/
theorem window_addresses : ∀ i : Id, (anchored i).isSome = true →
    addressAudit (matrixAt (g i)) = true := by native_decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
theorem phase_support : ∀ k : Fin windows.size,
    DiskCovering.N29.Lower.Exact.CirclePhaseSupport.supported (phaseAt k.val) = true := by native_decide

private theorem address_audit_sound (m : T) (covered : addressAudit m = true) :
    audit m = true := by
  apply List.all_eq_true.mpr
  intro z mem
  change (addressOK m z.1 z.2 && DiskCovering.N29.Lower.Exact.CirclePhaseSupport.supported (phase m z.1 z.2)) = true
  rw [Bool.and_eq_true_iff]
  have good := List.all_eq_true.mp covered z mem
  have bounds := good
  simp only [addressOK, decide_eq_true_eq] at bounds
  refine ⟨good, ?_⟩
  change DiskCovering.N29.Lower.Exact.CirclePhaseSupport.supported (phaseAt (index m z.1 z.2)) = true
  let k : Fin windows.size := ⟨index m z.1 z.2, bounds.1⟩
  simpa only [k, Fin.val_mk] using phase_support k

set_option maxRecDepth 4096 in
theorem all_windows (i : Id) (live : (anchored i).isSome = true) :
    audit (matrixAt (g i)) = true :=
  address_audit_sound (matrixAt (g i)) (window_addresses i live)

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct
