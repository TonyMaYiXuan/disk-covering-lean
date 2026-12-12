module

public import DiskCovering.N28.Lower.B16.LowDegree.TenSearch.TenBlocks.Block032.Data
import DiskCovering.N28.Lower.B16.LowDegree.TenSearch.TenBlocks.Block032.First
import DiskCovering.N28.Lower.B16.LowDegree.TenSearch.TenBlocks.Block032.Second
import DiskCovering.N28.Lower.B16.LowDegree.TenSearch.TenBlocks.Block032.Remainder

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.TenSearch.TenBlocks.Block032

private theorem rest : (specs.drop 1).all DiskCovering.N28.Lower.B16.LowDegree.TenSearch.Router.checkedCached = true := by
  rw [← List.take_append_drop 1 (specs.drop 1), List.all_append, Second.checked, Remainder.checked]
  rfl

theorem accepted : specs.all DiskCovering.N28.Lower.B16.LowDegree.TenSearch.Router.checked=true := by
  rw [show DiskCovering.N28.Lower.B16.LowDegree.TenSearch.Router.checked = DiskCovering.N28.Lower.B16.LowDegree.TenSearch.Router.checkedCached from funext fun s => (DiskCovering.N28.Lower.B16.LowDegree.TenSearch.Router.checkedCached_eq s).symm,
    ← List.take_append_drop 1 specs, List.all_append, First.checked, rest]
  rfl

end DiskCovering.N28.Lower.B16.LowDegree.TenSearch.TenBlocks.Block032
