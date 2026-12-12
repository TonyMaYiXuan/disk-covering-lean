module

public import DiskCovering.N21.Lower.Candidate.CenterStationarityBlocks
meta import DiskCovering.N21.Lower.Candidate.CenterStationarityBlocks

@[expose] public section

namespace DiskCovering.N21.Lower.Candidate.CenterStationarityActual.CenterStationarityCertificate
open DiskCovering.N21.Lower.Candidate.CenterStationarityCertificate (blockCheck)

/-- The actual center gate for labels 16 through 19. -/
theorem block4_checked : blockCheck 4 = true := by native_decide

end DiskCovering.N21.Lower.Candidate.CenterStationarityActual.CenterStationarityCertificate
