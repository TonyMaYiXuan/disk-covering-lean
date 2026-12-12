module

public import DiskCovering.N30.Lower.B18.K10.Terminal.Four.Banks.Group001
public import DiskCovering.N30.Lower.B18.K10.Terminal.Four.Banks.Group002.Block000
public import DiskCovering.N30.Lower.B18.K10.Terminal.Four.Banks.Group002.Block001
public import DiskCovering.N30.Lower.B18.K10.Terminal.Four.Banks.Group003
public import DiskCovering.N30.Lower.B18.K10.Terminal.Four.Banks.Group004
public import DiskCovering.N30.Lower.B18.K10.Terminal.Four.Banks.Group005.Block000
public import DiskCovering.N30.Lower.B18.K10.Terminal.Four.Banks.Group005.Block001
public import DiskCovering.N30.Lower.B18.K10.Terminal.Four.Banks.Group005.Block002
public import DiskCovering.Exact.Certificate.IndexedListBlocks

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Terminal.Four.B18Actual.TenTerminal
open Banks.B18Actual.TenTerminal (partFour1_0 partFour3_0 partFour4_0)
open Banks.Group002.B18Actual.TenTerminal (partFour2_0 partFour2_1)
open Banks.Group005.B18Actual.TenTerminal (partFour5_0 partFour5_1 partFour5_2)
def fourBanks : Fin 6→DiskCovering.N30.Lower.B18.K10.Terminal.B18Actual.TenTerminalRead.Block:=![Exact.Certificate.IndexedBlocks.flattenCheckedLists Caps.B18Actual.CapRodPrice.accepts [],Exact.Certificate.IndexedBlocks.flattenCheckedLists Caps.B18Actual.CapRodPrice.accepts [partFour1_0],Exact.Certificate.IndexedBlocks.flattenCheckedLists Caps.B18Actual.CapRodPrice.accepts [partFour2_0,partFour2_1],Exact.Certificate.IndexedBlocks.flattenCheckedLists Caps.B18Actual.CapRodPrice.accepts [partFour3_0],Exact.Certificate.IndexedBlocks.flattenCheckedLists Caps.B18Actual.CapRodPrice.accepts [partFour4_0],Exact.Certificate.IndexedBlocks.flattenCheckedLists Caps.B18Actual.CapRodPrice.accepts [partFour5_0,partFour5_1,partFour5_2]]
end DiskCovering.N30.Lower.B18.K10.Terminal.Four.B18Actual.TenTerminal
