module

public import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N27.Lower.B17.PhaseClosure.CompactSourcesWheelData
meta import DiskCovering.N27.Lower.B17.PhaseClosure.CompactSourcesWheelData

@[expose] public section

namespace DiskCovering.N27.Lower.B17.PhaseClosure.CompactSourcesExclusion
open DiskCovering.N27.Lower.Residual
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def wheelRowsTable : {rows : List (Nat × Residual.Posterior.PhaseClosure.CompactSourcesKernel.Packed 16) // Residual.PhaseClosure.CompactSourcesKernel.check Residual.PhaseClosure.CompactSourcesKernel.wheelFamily rows = true} :=
  DiskCovering.Exact.Certificate.IndexedBlocks.flattenCheckedLists (Residual.PhaseClosure.CompactSourcesKernel.entryCheck Residual.PhaseClosure.CompactSourcesKernel.wheelFamily) [
    ⟨CompactSourcesWheel.Block000.rows, CompactSourcesWheel.Block000.checked⟩
  ]

def wheelRows : List (Nat × Residual.Posterior.PhaseClosure.CompactSourcesKernel.Packed 16) := wheelRowsTable.val

private theorem wheelRows_checked : Residual.PhaseClosure.CompactSourcesKernel.check Residual.PhaseClosure.CompactSourcesKernel.wheelFamily wheelRows = true :=
  wheelRowsTable.property

theorem wheel_rows_excluded (row : Nat × Residual.Posterior.PhaseClosure.CompactSourcesKernel.Packed 16)
    (h : row ∈ wheelRows) : Residual.PhaseClosure.CompactSourcesKernel.RowExcluded Residual.PhaseClosure.CompactSourcesKernel.wheelFamily row :=
  Residual.PhaseClosure.CompactSourcesKernel.checked_member (by omega) Residual.PhaseClosure.CompactSourcesKernel.wheelFamily
    wheelRows wheelRows_checked row h
theorem wheel_covered : wheelRows.map Prod.fst = List.range 6 := by native_decide
theorem wheel_excluded (i : Fin 6) :
    Residual.PhaseClosure.PairedSourceFamily.Excluded 16 (Residual.PhaseClosure.CompactSources.wheelData i) (Residual.PhaseClosure.CompactSources.wheelAuxiliary i) :=
  Residual.PhaseClosure.CompactSourcesKernel.complete Residual.PhaseClosure.CompactSourcesKernel.wheelFamily wheelRows
    wheel_covered wheel_rows_excluded i

end DiskCovering.N27.Lower.B17.PhaseClosure.CompactSourcesExclusion
