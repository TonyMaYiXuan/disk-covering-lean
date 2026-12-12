module

public import DiskCovering.N24.Lower.B14.Stresses.Block000
public import DiskCovering.N24.Lower.B14.Stresses.Block001
public import DiskCovering.N24.Lower.B14.Stresses.Block002
public import DiskCovering.N24.Lower.B14.Stresses.Block003
public import DiskCovering.N24.Lower.B14.Stresses.Block004
public import DiskCovering.N24.Lower.B14.Stresses.Block005

@[expose] public section

namespace DiskCovering.N24.Lower.B14.Stresses
open DiskCovering.N24.Lower.B14.StressPacket
def rows : List {rs : List Row // rs.all check = true} := [
  ⟨Block000.rows,Block000.accepted⟩,
  ⟨Block001.rows,Block001.accepted⟩,
  ⟨Block002.rows,Block002.accepted⟩,
  ⟨Block003.rows,Block003.accepted⟩,
  ⟨Block004.rows,Block004.accepted⟩,
  ⟨Block005.rows,Block005.accepted⟩
]
def checkedRows := DiskCovering.Exact.Certificate.IndexedBlocks.ofCheckedLists check rows
end DiskCovering.N24.Lower.B14.Stresses
