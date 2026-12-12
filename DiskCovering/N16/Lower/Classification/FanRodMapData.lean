module

public import DiskCovering.N16.Lower.Classification.FanRodMap
meta import DiskCovering.N16.Lower.Classification.FanRodMap
public import DiskCovering.N16.Lower.Classification.FanCertificateData
meta import DiskCovering.N16.Lower.Classification.FanCertificateData

@[expose] public section

namespace DiskCovering.N16.Lower.Classification

/-- First check a single actual original-model map before the full family. -/
theorem fanRodMap_representative :
    ((FanCertificateData.Block003.rows.drop 14).take 1).all fanRowRodCheck = true := by
  native_decide

/-- Every original-model witness carries an actual target-to-source rod
    map; negative-cycle rows have no model map to transport. -/
theorem fanRodMaps_checked : fanCertificateRows.all fanRowRodCheck = true := by
  native_decide

theorem fanRodMap_of_row (row : FanRow) (m : FanMap)
    (hrow : row ∈ fanCertificateRows) (hmodel : row.witness = .model m) :
    fanRodMapCheck row.key m = true := by
  have h := (List.all_eq_true.mp fanRodMaps_checked) row hrow
  simpa [fanRowRodCheck, hmodel] using h

end DiskCovering.N16.Lower.Classification
