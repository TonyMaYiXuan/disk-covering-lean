module

public import DiskCovering.Exact.Certificate.FiniteRangeCheck
public import DiskCovering.N27.Lower.B15.K10.LayerData
public import DiskCovering.N27.Lower.B15.K10.Bundle01

@[expose] public section

namespace DiskCovering.N27.Lower.B15.K10.CoreChecks.Classification.B15TenCoreChecks

def gate (i : Fin 1832) : Bool := DiskCovering.N27.Lower.B15.K10.Classification.B15TenSharedCoverage.gate DiskCovering.N27.Lower.B15.K10.Classification.B15TenLayerData.table i

end DiskCovering.N27.Lower.B15.K10.CoreChecks.Classification.B15TenCoreChecks
