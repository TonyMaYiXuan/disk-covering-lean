module

public import DiskCovering.N29.Lower.Residual.Bridge.StrictBankFast
meta import DiskCovering.N29.Lower.Residual.Bridge.StrictBankFast

@[expose] public section
namespace DiskCovering.N29.Lower.Residual.Bridge.StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block00
open DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal (checkRangeFast payable payable_of_checkRangeFast)

private theorem raw_ok : checkRangeFast 0 157 = true := by native_decide

theorem block_ok (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) (hlo : 0 ≤ i.val) (hhi : i.val < 157) : payable i = true :=
  payable_of_checkRangeFast raw_ok i hlo hhi

end DiskCovering.N29.Lower.Residual.Bridge.StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block00

namespace DiskCovering.N29.Lower.Residual.Bridge.StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block01
open DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal (checkRangeFast payable payable_of_checkRangeFast)

private theorem raw_ok : checkRangeFast 157 97 = true := by native_decide

theorem block_ok (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) (hlo : 157 ≤ i.val) (hhi : i.val < 254) : payable i = true :=
  payable_of_checkRangeFast raw_ok i hlo hhi

end DiskCovering.N29.Lower.Residual.Bridge.StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block01

namespace DiskCovering.N29.Lower.Residual.Bridge.StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block02
open DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal (checkRangeFast payable payable_of_checkRangeFast)

private theorem raw_ok : checkRangeFast 254 258 = true := by native_decide

theorem block_ok (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) (hlo : 254 ≤ i.val) (hhi : i.val < 512) : payable i = true :=
  payable_of_checkRangeFast raw_ok i hlo hhi

end DiskCovering.N29.Lower.Residual.Bridge.StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block02

namespace DiskCovering.N29.Lower.Residual.Bridge.StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block03
open DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal (checkRangeFast payable payable_of_checkRangeFast)

private theorem raw_ok : checkRangeFast 512 56 = true := by native_decide

theorem block_ok (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) (hlo : 512 ≤ i.val) (hhi : i.val < 568) : payable i = true :=
  payable_of_checkRangeFast raw_ok i hlo hhi

end DiskCovering.N29.Lower.Residual.Bridge.StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block03
