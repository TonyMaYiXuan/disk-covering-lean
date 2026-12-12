module

public import DiskCovering.N29.Lower.B16.K11.PortWitness
meta import DiskCovering.N29.Lower.B16.K11.PortWitness

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.PortGates.Classification.SixteenRingCore.Eleven.Ports
open DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
theorem family1 : ∀ s : Shape,checked s 1=true:=by native_decide
end DiskCovering.N29.Lower.B16.K11.PortGates.Classification.SixteenRingCore.Eleven.Ports
