module

public import DiskCovering.N27.Lower.PhaseClosure.CompactGraphTransport

@[expose] public section

/-! B16 keeps its existing family names, while both owner counts consume
one shared whole-center transport and the same mathematical checker. -/
namespace DiskCovering.N27.PhaseClosure.B16CompactMaps
open Residual
abbrev Row (count : Nat) := CompactGraphTransport.Row 16 count
abbrev decode (count : Nat) := CompactGraphTransport.decode 16 count
end DiskCovering.N27.PhaseClosure.B16CompactMaps
