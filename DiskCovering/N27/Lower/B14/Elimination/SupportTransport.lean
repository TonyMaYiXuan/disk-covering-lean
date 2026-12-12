module

public import DiskCovering.N27.Lower.B14.Elimination.Bundle00
meta import DiskCovering.N27.Lower.B14.Elimination.Bundle00
public import DiskCovering.N27.Lower.B14.Elimination.SupportCensusComplete
meta import DiskCovering.N27.Lower.B14.Elimination.SupportCensusComplete

@[expose] public section


/-!
Finite validation of the uniform physical-label map. This checks every
rod for each of the fourteen real representatives and each cycle
relabeling; no table of hundreds of separate transports is needed.
-/
namespace DiskCovering.N27.Lower.B14.Elimination.Residual.B14SupportGraph
open DiskCovering.N27.Lower.Residual (FullTransport)
open DiskCovering.N27.Lower.B14.Elimination.Residual.B14SupportCensus

set_option maxRecDepth 100000

theorem transport_checks : ∀ (source base : Fin 14) (shift : Fin 9)
    (reverseShell reverseOwner : Bool),
    (transport source base shift reverseShell reverseOwner).check = true := by
  native_decide

/-- Classification supplies one map of all actual labels, not independent
choices of centers or witnesses for individual edges. -/
theorem represented_transport {u : Support} (hu : Represented u) :
    ∃ source : Fin 14, ∃ m : FullTransport (geometry (representatives source)) (geometry u),
      m.check = true := by
  obtain ⟨base, source, shift, reverseShell, reverseOwner, he⟩ := hu
  refine ⟨source, ?_⟩
  rw [he]
  exact ⟨transport source base shift reverseShell reverseOwner,
    transport_checks source base shift reverseShell reverseOwner⟩

end DiskCovering.N27.Lower.B14.Elimination.Residual.B14SupportGraph
