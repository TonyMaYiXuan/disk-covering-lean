module

public import DiskCovering.N29.Lower.B17.K10.WholeBlocks.Block000
public import DiskCovering.N29.Lower.B17.K10.WholeBlocks.Block001
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Whole
open DiskCovering.Exact.Certificate
def bank : List (CompactStream.Payload × Nat) := [(WholeBlocks.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Whole.Block000.data,30), (WholeBlocks.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Whole.Block001.data,29)]
theorem bank_checked {item} (mem : item∈bank) : block item.1 item.2=true := by
  simp only [bank,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact WholeBlocks.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Whole.Block000.checked
  · exact WholeBlocks.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Whole.Block001.checked

end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Whole
