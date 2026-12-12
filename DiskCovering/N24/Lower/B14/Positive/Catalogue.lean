module

public import DiskCovering.N24.Lower.B14.Positive.Block000
public import DiskCovering.N24.Lower.B14.Positive.Block001
public import DiskCovering.N24.Lower.B14.Positive.Block002
public import DiskCovering.N24.Lower.B14.Positive.Block003

@[expose] public section

namespace DiskCovering.N24.Lower.B14.Positive
open DiskCovering.N24.Lower.B14.PositivePacket
def catalog : List {rs : List Row // rs.all check = true} := [
  ⟨Block000.rows,Block000.accepted⟩,
  ⟨Block001.rows,Block001.accepted⟩,
  ⟨Block002.rows,Block002.accepted⟩,
  ⟨Block003.rows,Block003.accepted⟩
]
def checkedRows := DiskCovering.Exact.Certificate.IndexedBlocks.ofCheckedLists check catalog
end DiskCovering.N24.Lower.B14.Positive
