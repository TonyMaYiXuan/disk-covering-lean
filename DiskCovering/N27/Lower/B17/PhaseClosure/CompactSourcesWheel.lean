module

public import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N27.Lower.B17.PhaseClosure.CompactSourcesWheel.Block000
meta import DiskCovering.N27.Lower.B17.PhaseClosure.CompactSourcesWheel.Block000

@[expose] public section

namespace DiskCovering.N27.PhaseClosure.CompactSourcesExclusion
open Residual
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def wheelRowsTable : {rows : List (Nat × CompactSourcesKernel.Packed 16) // CompactSourcesKernel.check CompactSourcesKernel.wheelFamily rows = true} :=
  IndexedBlocks.flattenCheckedLists (CompactSourcesKernel.entryCheck CompactSourcesKernel.wheelFamily) [
    ⟨CompactSourcesWheel.Block000.rows, CompactSourcesWheel.Block000.checked⟩
  ]

def wheelRows : List (Nat × CompactSourcesKernel.Packed 16) := wheelRowsTable.val

private theorem wheelRows_checked : CompactSourcesKernel.check CompactSourcesKernel.wheelFamily wheelRows = true :=
  wheelRowsTable.property

theorem wheel_rows_excluded (row : Nat × CompactSourcesKernel.Packed 16)
    (h : row ∈ wheelRows) : CompactSourcesKernel.RowExcluded CompactSourcesKernel.wheelFamily row :=
  CompactSourcesKernel.checked_member (by omega) CompactSourcesKernel.wheelFamily
    wheelRows wheelRows_checked row h
theorem wheel_covered : wheelRows.map Prod.fst = List.range 6 := by native_decide
theorem wheel_excluded (i : Fin 6) :
    PairedSourceFamily.Excluded 16 (CompactSources.wheelData i) (CompactSources.wheelAuxiliary i) :=
  CompactSourcesKernel.complete CompactSourcesKernel.wheelFamily wheelRows
    wheel_covered wheel_rows_excluded i

end DiskCovering.N27.PhaseClosure.CompactSourcesExclusion
