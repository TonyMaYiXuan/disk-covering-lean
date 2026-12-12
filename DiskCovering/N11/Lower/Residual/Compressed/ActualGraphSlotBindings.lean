module

public import DiskCovering.N11.Lower.Residual.Compressed.GraphSlotBindings.B9.Block000
public import DiskCovering.N11.Lower.Residual.Compressed.GraphSlotBindings.B9.Block001
public import DiskCovering.N11.Lower.Residual.Compressed.GraphSlotBindings.B9.Block002
public import DiskCovering.N11.Lower.Residual.Compressed.GraphSlotBindings.B9.Block003
public import DiskCovering.N11.Lower.Residual.Compressed.GraphSlotBindings.B9.Block004
public import DiskCovering.N11.Lower.Residual.Compressed.GraphSlotBindings.B9.Block005
public import DiskCovering.N11.Lower.Residual.Compressed.GraphSlotBindings.B9.Block006
public import DiskCovering.N11.Lower.Residual.Compressed.GraphSlotBindings.B9.Block007
public import DiskCovering.N11.Lower.Residual.Compressed.GraphSlotBindings.B9.Block008
public import DiskCovering.N11.Lower.Residual.Compressed.GraphSlotBindings.B9.Block009
public import DiskCovering.N11.Lower.Residual.Compressed.GraphSlotBindings.B9.Block010
public import DiskCovering.N11.Lower.Residual.Compressed.GraphSlotBindings.B9.Block011
public import DiskCovering.N11.Lower.Residual.Compressed.GraphSlotBindings.B10.Block000
public import DiskCovering.N11.Lower.Residual.Compressed.GraphSlotBindings.B10.Block001
public import DiskCovering.N11.Lower.Residual.Compressed.GraphSlotBindings.B10.Block002
public import DiskCovering.N11.Lower.Residual.Compressed.GraphSlotBindings.B10.Block003
public import DiskCovering.N11.Lower.Residual.Compressed.GraphSlotBindings.B10.Block004
public import DiskCovering.N11.Lower.Residual.Compressed.ActualGraphSlotBindingsWheel

@[expose] public section

namespace DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
open GraphSlotBindings.ResidualCompressed11 (bucket10 bucket9)

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem actualGraphSlotBindings :
    DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressedGraphInputs11.checkBindings = true := by
  have h9 : ∀ k : Fin 33, actualGraphBinding9At k = true := by
    intro k
    apply Exact.Certificate.FiniteBucketCheck.item_of_blocks (bucket := bucket9)
      (item := k) (mem := List.mem_finRange k)
    intro block
    fin_cases block
    · exact GraphSlotBindings.B9.ResidualCompressed11.Block000.checked
    · exact GraphSlotBindings.B9.ResidualCompressed11.Block001.checked
    · exact GraphSlotBindings.B9.ResidualCompressed11.Block002.checked
    · exact GraphSlotBindings.B9.ResidualCompressed11.Block003.checked
    · exact GraphSlotBindings.B9.ResidualCompressed11.Block004.checked
    · exact GraphSlotBindings.B9.ResidualCompressed11.Block005.checked
    · exact GraphSlotBindings.B9.ResidualCompressed11.Block006.checked
    · exact GraphSlotBindings.B9.ResidualCompressed11.Block007.checked
    · exact GraphSlotBindings.B9.ResidualCompressed11.Block008.checked
    · exact GraphSlotBindings.B9.ResidualCompressed11.Block009.checked
    · exact GraphSlotBindings.B9.ResidualCompressed11.Block010.checked
    · exact GraphSlotBindings.B9.ResidualCompressed11.Block011.checked
  have h10 : ∀ k : Fin 17, actualGraphBinding10At k = true := by
    intro k
    apply Exact.Certificate.FiniteBucketCheck.item_of_blocks (bucket := bucket10)
      (item := k) (mem := List.mem_finRange k)
    intro block
    fin_cases block
    · exact GraphSlotBindings.B10.ResidualCompressed11.Block000.checked
    · exact GraphSlotBindings.B10.ResidualCompressed11.Block001.checked
    · exact GraphSlotBindings.B10.ResidualCompressed11.Block002.checked
    · exact GraphSlotBindings.B10.ResidualCompressed11.Block003.checked
    · exact GraphSlotBindings.B10.ResidualCompressed11.Block004.checked
  have hw : actualGraphBindingWheel = true := actualGraphSlotBindingWheel
  unfold DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressedGraphInputs11.checkBindings DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressedGraphInputs11.checkBindingsFor
  exact Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true h9, decide_eq_true h10⟩, hw⟩


end DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
