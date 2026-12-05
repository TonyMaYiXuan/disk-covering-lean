module

public import DiskCovering.N27.Lower.PhaseClosure.CompactGraphTransport
public import DiskCovering.N27.Lower.PhaseClosure.CompactSources

@[expose] public section

namespace DiskCovering.N27.PhaseClosure.B17CompactWheelMapsData
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def encoded : String := "CABCDEFGHIJKLMNOPQRSTUVWXYZaBAQPONMLKJIHGFEDCTSRZYXWVUaMAAABABAABACAABADAABAEAABAFAABAABBBBBBBBBCBBBBDBBBBEBBBBFBBBB"
def decoded := CompactGraphTransport.decode 17 6 encoded
def rows := decoded.getD #[]
end DiskCovering.N27.PhaseClosure.B17CompactWheelMapsData
