module

public import DiskCovering.N27.Lower.B17.RingArea.Bundle00
meta import DiskCovering.N27.Lower.B17.RingArea.Bundle00

@[expose] public section

namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.SectorPrices

theorem checked : DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.SectorData.rows.all DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.SectorCheck.good=true := by native_decide

def certified : Shapes := DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.SectorCheck.shapes DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.SectorData.rows checked

end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.SectorPrices
