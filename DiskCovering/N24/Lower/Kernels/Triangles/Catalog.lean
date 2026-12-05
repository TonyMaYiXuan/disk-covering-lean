module

public import DiskCovering.N24.Lower.Kernels.Triangles.Block000

@[expose] public section

namespace DiskCovering.N24.Kernels.Triangles
open TrianglePacket
def blocks : List {rs : List Keyed // rs.all check = true} := [
  ⟨Block000.rows,Block000.accepted⟩
]
def table := IndexedBlocks.ofCheckedLists check blocks
end DiskCovering.N24.Kernels.Triangles
