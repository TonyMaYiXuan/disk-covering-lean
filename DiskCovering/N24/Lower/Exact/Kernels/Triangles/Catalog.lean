module

public import DiskCovering.N24.Lower.Exact.Kernels.Triangles.Block000

@[expose] public section

namespace DiskCovering.N24.Lower.Exact.Kernels.Triangles
open DiskCovering.N24.Lower.Exact.Kernels.TrianglePacket
def blocks : List {rs : List Keyed // rs.all check = true} := [
  ⟨Block000.rows,Block000.accepted⟩
]
def table := DiskCovering.Exact.Certificate.IndexedBlocks.ofCheckedLists check blocks
end DiskCovering.N24.Lower.Exact.Kernels.Triangles
