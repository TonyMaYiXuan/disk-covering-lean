module

public import DiskCovering.N21.Lower.Candidate.CenterStationarityBlocks
meta import DiskCovering.N21.Lower.Candidate.CenterStationarityBlocks

@[expose] public section

namespace DiskCovering.N21.Lower.Candidate.CenterStationarityActual.CenterStationarityCertificate
open DiskCovering.N21.Lower.Candidate.CenterStationarityCertificate (blockCheck)

/-- The actual center gate for labels 0 through 3. -/
theorem block0_checked : blockCheck 0 = true := by native_decide

end DiskCovering.N21.Lower.Candidate.CenterStationarityActual.CenterStationarityCertificate
