module

public import DiskCovering.N29.Lower.Residual.Bridge.TwinRoute
public import DiskCovering.N29.Lower.Residual.Bridge.StrictRepresentative
public import DiskCovering.N29.Lower.Residual.Bridge.StrictBankFast
public import DiskCovering.N29.Lower.Residual.Bridge.StrictBankBlocks.Block000
public import DiskCovering.N29.Lower.Residual.Bridge.StrictBankBlocks.Block001
public import DiskCovering.N29.Lower.Residual.Bridge.StrictBankBlocks.Block002
public import DiskCovering.N29.Lower.Residual.Bridge.StrictBankBlocks.Block003
public import DiskCovering.N29.Lower.Residual.Bridge.StrictBankBlocks.Block004
public import DiskCovering.N29.Lower.Residual.Bridge.StrictBankBlocks.Block005
public import DiskCovering.N29.Lower.Residual.Bridge.StrictBankBlocks.Block006
public import DiskCovering.N29.Lower.Residual.Bridge.StrictBankBlocks.Block007
public import DiskCovering.N29.Lower.Residual.Bridge.StrictBankBlocks.Block008
public import DiskCovering.N29.Lower.Residual.Bridge.StrictBankBlocks.Block009
public import DiskCovering.N29.Lower.Residual.Bridge.StrictBankBlocks.Block010
public import DiskCovering.N29.Lower.Residual.Bridge.StrictBankBlocks.Block011
public import DiskCovering.N29.Lower.Residual.Bridge.StrictBankBlocks.Block012
public import DiskCovering.N29.Lower.Residual.Bridge.StrictBankBlocks.Block013
public import DiskCovering.N29.Lower.Residual.Bridge.StrictBankBlocks.Block014
public import DiskCovering.N29.Lower.Residual.Bridge.StrictBankBlocks.Block015

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal
open DiskCovering.N29.Lower.Classification
open scoped Classical
noncomputable section

theorem all_addresses : ∀ i, payable i=true := by
  intro i
  have _hi := i.isLt
  if _h_0_64 : i.val < 3360 then
    if _h_0_32 : i.val < 1569 then
      if _h_0_16 : i.val < 951 then
        if _h_0_8 : i.val < 568 then
          if _h_0_4 : i.val < 254 then
            if _h_0_2 : i.val < 157 then
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block00.block_ok i (by omega) (by omega)
            else
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block01.block_ok i (by omega) (by omega)
          else
            if _h_2_4 : i.val < 512 then
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block02.block_ok i (by omega) (by omega)
            else
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block03.block_ok i (by omega) (by omega)
        else
          if _h_4_8 : i.val < 813 then
            if _h_4_6 : i.val < 665 then
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block04.block_ok i (by omega) (by omega)
            else
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block05.block_ok i (by omega) (by omega)
          else
            if _h_6_8 : i.val < 868 then
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block06.block_ok i (by omega) (by omega)
            else
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block07.block_ok i (by omega) (by omega)
      else
        if _h_8_16 : i.val < 1206 then
          if _h_8_12 : i.val < 1072 then
            if _h_8_10 : i.val < 999 then
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block08.block_ok i (by omega) (by omega)
            else
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block09.block_ok i (by omega) (by omega)
          else
            if _h_10_12 : i.val < 1126 then
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block10.block_ok i (by omega) (by omega)
            else
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block11.block_ok i (by omega) (by omega)
        else
          if _h_12_16 : i.val < 1346 then
            if _h_12_14 : i.val < 1291 then
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block12.block_ok i (by omega) (by omega)
            else
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block13.block_ok i (by omega) (by omega)
          else
            if _h_14_16 : i.val < 1491 then
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block14.block_ok i (by omega) (by omega)
            else
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block15.block_ok i (by omega) (by omega)
    else
      if _h_16_32 : i.val < 2273 then
        if _h_16_24 : i.val < 1903 then
          if _h_16_20 : i.val < 1770 then
            if _h_16_18 : i.val < 1684 then
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block16.block_ok i (by omega) (by omega)
            else
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block17.block_ok i (by omega) (by omega)
          else
            if _h_18_20 : i.val < 1838 then
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block18.block_ok i (by omega) (by omega)
            else
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block19.block_ok i (by omega) (by omega)
        else
          if _h_20_24 : i.val < 2090 then
            if _h_20_22 : i.val < 2021 then
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block20.block_ok i (by omega) (by omega)
            else
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block21.block_ok i (by omega) (by omega)
          else
            if _h_22_24 : i.val < 2191 then
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block22.block_ok i (by omega) (by omega)
            else
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block23.block_ok i (by omega) (by omega)
      else
        if _h_24_32 : i.val < 2949 then
          if _h_24_28 : i.val < 2659 then
            if _h_24_26 : i.val < 2550 then
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block24.block_ok i (by omega) (by omega)
            else
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block25.block_ok i (by omega) (by omega)
          else
            if _h_26_28 : i.val < 2723 then
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block26.block_ok i (by omega) (by omega)
            else
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block27.block_ok i (by omega) (by omega)
        else
          if _h_28_32 : i.val < 3234 then
            if _h_28_30 : i.val < 3140 then
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block28.block_ok i (by omega) (by omega)
            else
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block29.block_ok i (by omega) (by omega)
          else
            if _h_30_32 : i.val < 3293 then
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block30.block_ok i (by omega) (by omega)
            else
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block31.block_ok i (by omega) (by omega)
  else
    if _h_32_64 : i.val < 5269 then
      if _h_32_48 : i.val < 4055 then
        if _h_32_40 : i.val < 3733 then
          if _h_32_36 : i.val < 3509 then
            if _h_32_34 : i.val < 3438 then
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block32.block_ok i (by omega) (by omega)
            else
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block33.block_ok i (by omega) (by omega)
          else
            if _h_34_36 : i.val < 3631 then
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block34.block_ok i (by omega) (by omega)
            else
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block35.block_ok i (by omega) (by omega)
        else
          if _h_36_40 : i.val < 3879 then
            if _h_36_38 : i.val < 3829 then
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block36.block_ok i (by omega) (by omega)
            else
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block37.block_ok i (by omega) (by omega)
          else
            if _h_38_40 : i.val < 3960 then
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block38.block_ok i (by omega) (by omega)
            else
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block39.block_ok i (by omega) (by omega)
      else
        if _h_40_48 : i.val < 4405 then
          if _h_40_44 : i.val < 4188 then
            if _h_40_42 : i.val < 4125 then
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block40.block_ok i (by omega) (by omega)
            else
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block41.block_ok i (by omega) (by omega)
          else
            if _h_42_44 : i.val < 4258 then
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block42.block_ok i (by omega) (by omega)
            else
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block43.block_ok i (by omega) (by omega)
        else
          if _h_44_48 : i.val < 4756 then
            if _h_44_46 : i.val < 4620 then
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block44.block_ok i (by omega) (by omega)
            else
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block45.block_ok i (by omega) (by omega)
          else
            if _h_46_48 : i.val < 4869 then
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block46.block_ok i (by omega) (by omega)
            else
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block47.block_ok i (by omega) (by omega)
    else
      if _h_48_64 : i.val < 6411 then
        if _h_48_56 : i.val < 6072 then
          if _h_48_52 : i.val < 5804 then
            if _h_48_50 : i.val < 5488 then
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block48.block_ok i (by omega) (by omega)
            else
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block49.block_ok i (by omega) (by omega)
          else
            if _h_50_52 : i.val < 5866 then
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block50.block_ok i (by omega) (by omega)
            else
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block51.block_ok i (by omega) (by omega)
        else
          if _h_52_56 : i.val < 6297 then
            if _h_52_54 : i.val < 6225 then
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block52.block_ok i (by omega) (by omega)
            else
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block53.block_ok i (by omega) (by omega)
          else
            if _h_54_56 : i.val < 6360 then
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block54.block_ok i (by omega) (by omega)
            else
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block55.block_ok i (by omega) (by omega)
      else
        if _h_56_64 : i.val < 6784 then
          if _h_56_60 : i.val < 6598 then
            if _h_56_58 : i.val < 6481 then
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block56.block_ok i (by omega) (by omega)
            else
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block57.block_ok i (by omega) (by omega)
          else
            if _h_58_60 : i.val < 6679 then
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block58.block_ok i (by omega) (by omega)
            else
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block59.block_ok i (by omega) (by omega)
        else
          if _h_60_64 : i.val < 7339 then
            if _h_60_62 : i.val < 7119 then
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block60.block_ok i (by omega) (by omega)
            else
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block61.block_ok i (by omega) (by omega)
          else
            if _h_62_64 : i.val < 7758 then
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block62.block_ok i (by omega) (by omega)
            else
              exact StrictBankBlocks.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Block63.block_ok i (by omega) (by omega)

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {x : Fin n}

theorem no_placed (S : Port.Twins.Placed (fun i => i≠3300 ∧ automatic i=false) D Q x) : False := by
  obtain ⟨i,k,g,f,id,_,other,_,_,R,L,_,⟨ne,failed⟩,_,_⟩ := S
  have bank : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.inBank i := by
    unfold DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.inBank;rw [id];exact ⟨by positivity,by simp⟩
  have must := all_addresses i
  simp only [payable,ite_eq_left bank,failed,Bool.or_false] at must
  rcases of_decide_eq_true must with h|h|h|h|h
  · exact other.1 h
  · exact other.2.1 h
  · exact other.2.2.1 h
  · exact other.2.2.2 h
  · exact ne h

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal
