module

public import DiskCovering.N27.Lower.B17.Area17.SectorData
meta import DiskCovering.N27.Lower.B17.Area17.SectorData
public import DiskCovering.N27.Lower.B17.Area17.SectorCheck
meta import DiskCovering.N27.Lower.B17.Area17.SectorCheck

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.SectorPrices

theorem checked : SectorData.rows.all SectorCheck.good=true := by native_decide

def certified : Shapes := SectorCheck.shapes SectorData.rows checked

end DiskCovering.N27.Classification.Area17.SectorPrices
