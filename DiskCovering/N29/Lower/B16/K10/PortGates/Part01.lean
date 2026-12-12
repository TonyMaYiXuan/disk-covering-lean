module

public import DiskCovering.N29.Lower.B16.K10.PortWitness
meta import DiskCovering.N29.Lower.B16.K10.PortWitness

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.PortGates.Classification.SixteenRingCore.TenDisk.Ports
open DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Ports

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
theorem family1 : ∀ s : Shape,checked s 1=true:=by native_decide
end DiskCovering.N29.Lower.B16.K10.PortGates.Classification.SixteenRingCore.TenDisk.Ports
