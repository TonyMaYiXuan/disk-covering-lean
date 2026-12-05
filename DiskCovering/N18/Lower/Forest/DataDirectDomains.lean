module

public import DiskCovering.N18.Lower.Forest.DirectData
public import DiskCovering.N18.Lower.Forest.DataDomains

@[expose] public section

namespace DiskCovering.N18.Forest.Data

def directDomains : DirectDomains := domains.materialize

end DiskCovering.N18.Forest.Data
