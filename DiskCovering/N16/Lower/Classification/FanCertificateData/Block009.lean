module

public import DiskCovering.N16.Lower.Classification.FanFinite
meta import DiskCovering.N16.Lower.Classification.FanFinite

@[expose] public section

namespace DiskCovering.N16.Lower.Classification.FanCertificateData.Block009

def rows : List FanRow := [
  ⟨⟨12, 0, [4, 3, 3, 2]⟩, .model ⟨160, [4, 3, 2, 1, 0, 11, 10, 9, 8, 7, 6, 5, 12, 13, 14, 15], [12, 17, 3, 2, 1, 0, 7, 5, 6, 4, 11, 10, 9, 8, 16, 14, 13, 15], 4, true⟩⟩,
  ⟨⟨12, 0, [4, 4, 2, 2]⟩, .model ⟨151, [8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 13, 12, 14, 15], [12, 17, 4, 5, 7, 6, 8, 0, 1, 2, 3, 11, 9, 10, 16, 13, 14, 15], 8, false⟩⟩
]

def keys : List FanKey := [
  ⟨12, 0, [4, 3, 3, 2]⟩,
  ⟨12, 0, [4, 4, 2, 2]⟩
]

theorem keys_correct : rows.map DiskCovering.N16.Lower.Classification.FanRow.key = keys := by decide +kernel

theorem rows_length : rows.length = 2 := by decide +kernel

theorem checked : rows.all fanRowCheck = true := by native_decide

end DiskCovering.N16.Lower.Classification.FanCertificateData.Block009
