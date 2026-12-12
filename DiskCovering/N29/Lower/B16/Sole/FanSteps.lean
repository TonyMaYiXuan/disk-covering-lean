module

public import DiskCovering.N29.Lower.B16.Sole.RateSearch
public import DiskCovering.N29.Lower.B16.Sole.FanOneBlocks.Group00
public import DiskCovering.N29.Lower.B16.Sole.FanOneBlocks.Group01
public import DiskCovering.N29.Lower.B16.Sole.FanTwoBlocks.Group00
public import DiskCovering.N29.Lower.B16.Sole.FanTwoBlocks.Group01

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.FanSweep.Search
theorem step_one : familyCheck 1=true :=
  familyCheck_of_shards 1 fun ⟨j,hj⟩=>match j with
    | 0=>FanOneBlocks.Classification.SixteenSole.FanSweep.Search.Block00.checked | 1=>FanOneBlocks.Classification.SixteenSole.FanSweep.Search.Block01.checked
    | 2=>FanOneBlocks.Classification.SixteenSole.FanSweep.Search.Block02.checked | 3=>FanOneBlocks.Classification.SixteenSole.FanSweep.Search.Block03.checked
    | 4=>FanOneBlocks.Classification.SixteenSole.FanSweep.Search.Block04.checked | 5=>FanOneBlocks.Classification.SixteenSole.FanSweep.Search.Block05.checked
    | 6=>FanOneBlocks.Classification.SixteenSole.FanSweep.Search.Block06.checked | 7=>FanOneBlocks.Classification.SixteenSole.FanSweep.Search.Block07.checked
    | 8=>FanOneBlocks.Classification.SixteenSole.FanSweep.Search.Block08.checked | 9=>FanOneBlocks.Classification.SixteenSole.FanSweep.Search.Block09.checked
    | 10=>FanOneBlocks.Classification.SixteenSole.FanSweep.Search.Block10.checked | 11=>FanOneBlocks.Classification.SixteenSole.FanSweep.Search.Block11.checked
    | 12=>FanOneBlocks.Classification.SixteenSole.FanSweep.Search.Block12.checked | 13=>FanOneBlocks.Classification.SixteenSole.FanSweep.Search.Block13.checked
    | 14=>FanOneBlocks.Classification.SixteenSole.FanSweep.Search.Block14.checked | 15=>FanOneBlocks.Classification.SixteenSole.FanSweep.Search.Block15.checked
    | n+16=>False.elim (Nat.not_le_of_gt hj (Nat.le_add_left 16 n))
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.FanSweep.Search
namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.FanSweep.Search
theorem step_two : familyCheck 2=true :=
  familyCheck_of_shards 2 fun ⟨j,hj⟩=>match j with
    | 0=>FanTwoBlocks.Classification.SixteenSole.FanSweep.Search.Block00.checked | 1=>FanTwoBlocks.Classification.SixteenSole.FanSweep.Search.Block01.checked
    | 2=>FanTwoBlocks.Classification.SixteenSole.FanSweep.Search.Block02.checked | 3=>FanTwoBlocks.Classification.SixteenSole.FanSweep.Search.Block03.checked
    | 4=>FanTwoBlocks.Classification.SixteenSole.FanSweep.Search.Block04.checked | 5=>FanTwoBlocks.Classification.SixteenSole.FanSweep.Search.Block05.checked
    | 6=>FanTwoBlocks.Classification.SixteenSole.FanSweep.Search.Block06.checked | 7=>FanTwoBlocks.Classification.SixteenSole.FanSweep.Search.Block07.checked
    | 8=>FanTwoBlocks.Classification.SixteenSole.FanSweep.Search.Block08.checked | 9=>FanTwoBlocks.Classification.SixteenSole.FanSweep.Search.Block09.checked
    | 10=>FanTwoBlocks.Classification.SixteenSole.FanSweep.Search.Block10.checked | 11=>FanTwoBlocks.Classification.SixteenSole.FanSweep.Search.Block11.checked
    | 12=>FanTwoBlocks.Classification.SixteenSole.FanSweep.Search.Block12.checked | 13=>FanTwoBlocks.Classification.SixteenSole.FanSweep.Search.Block13.checked
    | 14=>FanTwoBlocks.Classification.SixteenSole.FanSweep.Search.Block14.checked | 15=>FanTwoBlocks.Classification.SixteenSole.FanSweep.Search.Block15.checked
    | n+16=>False.elim (Nat.not_le_of_gt hj (Nat.le_add_left 16 n))
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.FanSweep.Search
