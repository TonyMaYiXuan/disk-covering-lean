module

public import DiskCovering.Exact.Certificate.FiniteRangeCheck
public import DiskCovering.N27.Lower.B15.Classification.B15TenLayerData
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoverage

@[expose] public section

namespace DiskCovering.N27.Classification.B15TenCoreChecks

def gate (i : Fin 1832) : Bool := B15TenSharedCoverage.gate B15TenLayerData.table i

end DiskCovering.N27.Classification.B15TenCoreChecks
