module

public import DiskCovering.N19.Lower.Residual.CentralTrigData
public import DiskCovering.N19.Lower.Residual.CentralTrigTable
meta import DiskCovering.N19.Lower.Residual.CentralTrigData
meta import DiskCovering.N19.Lower.Residual.CentralTrigTable

@[expose] public section

namespace DiskCovering.N19.Lower.Residual.Hexagon.CentralTrigData
open DiskCovering.N19.Lower.Residual.Hexagon.CentralTrigTable

theorem Cos000.actual_check : Cos000.actual.all CentralTrigTable.Entry.checkCos = true := by
  native_decide

theorem cosEntries_check : cosEntries.all CentralTrigTable.Entry.checkCos = true :=
  Exact.Certificate.IndexedBlocks.concatArrays_checked CentralTrigTable.Entry.checkCos
    [⟨Cos000.actual, Cos000.actual_check⟩]

theorem Sin000.actual_check : Sin000.actual.all CentralTrigTable.Entry.checkSin = true := by
  native_decide

theorem Sin001.actual_check : Sin001.actual.all CentralTrigTable.Entry.checkSin = true := by
  native_decide

theorem Sin002.actual_check : Sin002.actual.all CentralTrigTable.Entry.checkSin = true := by
  native_decide

theorem Sin003.actual_check : Sin003.actual.all CentralTrigTable.Entry.checkSin = true := by
  native_decide

theorem Sin004.actual_check : Sin004.actual.all CentralTrigTable.Entry.checkSin = true := by
  native_decide

theorem Sin005.actual_check : Sin005.actual.all CentralTrigTable.Entry.checkSin = true := by
  native_decide

theorem Sin006.actual_check : Sin006.actual.all CentralTrigTable.Entry.checkSin = true := by
  native_decide

theorem Sin007.actual_check : Sin007.actual.all CentralTrigTable.Entry.checkSin = true := by
  native_decide

theorem Sin008.actual_check : Sin008.actual.all CentralTrigTable.Entry.checkSin = true := by
  native_decide

theorem Sin009.actual_check : Sin009.actual.all CentralTrigTable.Entry.checkSin = true := by
  native_decide

theorem Sin010.actual_check : Sin010.actual.all CentralTrigTable.Entry.checkSin = true := by
  native_decide

theorem Sin011.actual_check : Sin011.actual.all CentralTrigTable.Entry.checkSin = true := by
  native_decide

theorem Sin012.actual_check : Sin012.actual.all CentralTrigTable.Entry.checkSin = true := by
  native_decide

theorem Sin013.actual_check : Sin013.actual.all CentralTrigTable.Entry.checkSin = true := by
  native_decide

theorem Sin014.actual_check : Sin014.actual.all CentralTrigTable.Entry.checkSin = true := by
  native_decide

theorem Sin015.actual_check : Sin015.actual.all CentralTrigTable.Entry.checkSin = true := by
  native_decide

theorem Sin016.actual_check : Sin016.actual.all CentralTrigTable.Entry.checkSin = true := by
  native_decide

theorem sinEntries_check : sinEntries.all CentralTrigTable.Entry.checkSin = true :=
  Exact.Certificate.IndexedBlocks.concatArrays_checked CentralTrigTable.Entry.checkSin
    [⟨Sin000.actual, Sin000.actual_check⟩,
     ⟨Sin001.actual, Sin001.actual_check⟩,
     ⟨Sin002.actual, Sin002.actual_check⟩,
     ⟨Sin003.actual, Sin003.actual_check⟩,
     ⟨Sin004.actual, Sin004.actual_check⟩,
     ⟨Sin005.actual, Sin005.actual_check⟩,
     ⟨Sin006.actual, Sin006.actual_check⟩,
     ⟨Sin007.actual, Sin007.actual_check⟩,
     ⟨Sin008.actual, Sin008.actual_check⟩,
     ⟨Sin009.actual, Sin009.actual_check⟩,
     ⟨Sin010.actual, Sin010.actual_check⟩,
     ⟨Sin011.actual, Sin011.actual_check⟩,
     ⟨Sin012.actual, Sin012.actual_check⟩,
     ⟨Sin013.actual, Sin013.actual_check⟩,
     ⟨Sin014.actual, Sin014.actual_check⟩,
     ⟨Sin015.actual, Sin015.actual_check⟩,
     ⟨Sin016.actual, Sin016.actual_check⟩]

end DiskCovering.N19.Lower.Residual.Hexagon.CentralTrigData
