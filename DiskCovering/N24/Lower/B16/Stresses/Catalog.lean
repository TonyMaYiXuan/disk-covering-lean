module

public import DiskCovering.N24.Lower.B16.Stresses.Block000
public import DiskCovering.N24.Lower.B16.Stresses.Block001
public import DiskCovering.N24.Lower.B16.Stresses.Block002
public import DiskCovering.N24.Lower.B16.Stresses.Block003
public import DiskCovering.N24.Lower.B16.Stresses.Block004
public import DiskCovering.N24.Lower.B16.Stresses.Block005
public import DiskCovering.N24.Lower.B16.Stresses.Block006
public import DiskCovering.N24.Lower.B16.Stresses.Block007
public import DiskCovering.N24.Lower.B16.Stresses.Block008

@[expose] public section

namespace DiskCovering.N24.Lower.B16.Stresses
open DiskCovering.N24.Lower.B16.StressPacket

def tables : List {rs : List Row // rs.all check = true} := [
  ⟨Block000.rows,Block000.accepted⟩,
  ⟨Block001.rows,Block001.accepted⟩,
  ⟨Block002.rows,Block002.accepted⟩,
  ⟨Block003.rows,Block003.accepted⟩,
  ⟨Block004.rows,Block004.accepted⟩,
  ⟨Block005.rows,Block005.accepted⟩,
  ⟨Block006.rows,Block006.accepted⟩,
  ⟨Block007.rows,Block007.accepted⟩,
  ⟨Block008.rows,Block008.accepted⟩
]

def checkedRows := DiskCovering.Exact.Certificate.IndexedBlocks.ofCheckedLists check tables

end DiskCovering.N24.Lower.B16.Stresses
