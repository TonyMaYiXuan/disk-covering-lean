module

public import DiskCovering.N18.Lower.Residual.DirectData
public import DiskCovering.N18.Lower.Residual.DataDomains

@[expose] public section

namespace DiskCovering.N18.Lower.Residual.Forest.Data

def directDomains : DirectDomains := domains.materialize

end DiskCovering.N18.Lower.Residual.Forest.Data
