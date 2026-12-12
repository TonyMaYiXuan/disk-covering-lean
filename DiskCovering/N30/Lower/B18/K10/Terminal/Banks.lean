module

public import DiskCovering.N30.Lower.B18.K10.Terminal.Banks.Group000
public import DiskCovering.N30.Lower.B18.K10.Terminal.Banks.Group001
public import DiskCovering.N30.Lower.B18.K10.Terminal.Banks.Group002
public import DiskCovering.N30.Lower.B18.K10.Terminal.Banks.Group003
public import DiskCovering.N30.Lower.B18.K10.Terminal.Banks.Group004
public import DiskCovering.N30.Lower.B18.K10.Terminal.Banks.Group005
public import DiskCovering.Exact.Certificate.IndexedListBlocks

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Terminal.B18Actual.TenTerminal
open Banks.B18Actual.TenTerminal (part0_0 part0_1 part0_2 part0_3 part0_4 part1_0 part1_1 part2_0 part2_1 part2_2 part2_3 part2_4 part2_5 part2_6 part3_0 part3_1 part3_2 part3_3 part3_4 part3_5 part3_6 part4_0 part4_1 part4_2 part4_3 part4_4 part4_5 part4_6 part5_0 part5_1 part5_2 part5_3 part5_4 part5_5 part5_6 part5_7 part5_8 part5_9)
def banks : Fin 6→DiskCovering.N30.Lower.B18.K10.Terminal.B18Actual.TenTerminalRead.Block:=![Exact.Certificate.IndexedBlocks.flattenCheckedLists Caps.B18Actual.CapRodPrice.accepts [part0_0,part0_1,part0_2,part0_3,part0_4],Exact.Certificate.IndexedBlocks.flattenCheckedLists Caps.B18Actual.CapRodPrice.accepts [part1_0,part1_1],Exact.Certificate.IndexedBlocks.flattenCheckedLists Caps.B18Actual.CapRodPrice.accepts [part2_0,part2_1,part2_2,part2_3,part2_4,part2_5,part2_6],Exact.Certificate.IndexedBlocks.flattenCheckedLists Caps.B18Actual.CapRodPrice.accepts [part3_0,part3_1,part3_2,part3_3,part3_4,part3_5,part3_6],Exact.Certificate.IndexedBlocks.flattenCheckedLists Caps.B18Actual.CapRodPrice.accepts [part4_0,part4_1,part4_2,part4_3,part4_4,part4_5,part4_6],Exact.Certificate.IndexedBlocks.flattenCheckedLists Caps.B18Actual.CapRodPrice.accepts [part5_0,part5_1,part5_2,part5_3,part5_4,part5_5,part5_6,part5_7,part5_8,part5_9]]
end DiskCovering.N30.Lower.B18.K10.Terminal.B18Actual.TenTerminal
