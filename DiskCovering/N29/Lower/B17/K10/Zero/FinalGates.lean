module

public import DiskCovering.N29.Lower.B17.K10.Zero.FinalGateBlocks.Block000
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalGateBlocks.Block001
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalGateBlocks.Block002
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalGateBlocks.Block003
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalGateBlocks.Block004
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalGateBlocks.Block005
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalGateBlocks.Block006
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalGateBlocks.Block007
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalGateBlocks.Block008
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalGateBlocks.Block009
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalGateBlocks.Block010
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalGateBlocks.Block011
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalGateBlocks.Block012
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalGateBlocks.Block013
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalGateBlocks.Block014
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalGateBlocks.Block015
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalGateBlocks.Block016
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalGateBlocks.Block017
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalGateBlocks.Block018
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalGateBlocks.Block019
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalGateBlocks.Block020
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalGateBlocks.Block021
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalGateBlocks.Block022
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalGateBlocks.Block023

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (checked)
theorem direct : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.rows 0 762 = true := by
  apply DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.range_of_one
  intro j _
  by_cases at128 : j.val < 128
  · exact DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.one_of_range FinalGateBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block000.checked ⟨by omega, by omega⟩
  by_cases at256 : j.val < 256
  · exact DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.one_of_range FinalGateBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block001.checked ⟨by omega, by omega⟩
  by_cases at384 : j.val < 384
  · exact DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.one_of_range FinalGateBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block002.checked ⟨by omega, by omega⟩
  by_cases at512 : j.val < 512
  · exact DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.one_of_range FinalGateBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block003.checked ⟨by omega, by omega⟩
  by_cases at640 : j.val < 640
  · exact DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.one_of_range FinalGateBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block004.checked ⟨by omega, by omega⟩
  exact DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.one_of_range FinalGateBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block005.checked ⟨by omega, by omega⟩
theorem universal : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.ports 0 1884 = true := by
  apply DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.range_of_one
  intro j _
  by_cases at384 : j.val < 384
  · exact DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.one_of_range FinalGateBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block006.checked ⟨by omega, by omega⟩
  by_cases at768 : j.val < 768
  · exact DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.one_of_range FinalGateBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block007.checked ⟨by omega, by omega⟩
  by_cases at1152 : j.val < 1152
  · exact DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.one_of_range FinalGateBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block008.checked ⟨by omega, by omega⟩
  by_cases at1536 : j.val < 1536
  · exact DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.one_of_range FinalGateBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block009.checked ⟨by omega, by omega⟩
  exact DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.one_of_range FinalGateBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block010.checked ⟨by omega, by omega⟩
theorem high : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.HighAnnuli.rows 0 853 = true := by
  apply DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.range_of_one
  intro j _
  by_cases at128 : j.val < 128
  · exact DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.one_of_range FinalGateBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block011.checked ⟨by omega, by omega⟩
  by_cases at256 : j.val < 256
  · exact DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.one_of_range FinalGateBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block012.checked ⟨by omega, by omega⟩
  by_cases at384 : j.val < 384
  · exact DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.one_of_range FinalGateBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block013.checked ⟨by omega, by omega⟩
  by_cases at512 : j.val < 512
  · exact DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.one_of_range FinalGateBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block014.checked ⟨by omega, by omega⟩
  by_cases at640 : j.val < 640
  · exact DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.one_of_range FinalGateBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block015.checked ⟨by omega, by omega⟩
  by_cases at768 : j.val < 768
  · exact DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.one_of_range FinalGateBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block016.checked ⟨by omega, by omega⟩
  exact DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.one_of_range FinalGateBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block017.checked ⟨by omega, by omega⟩
theorem five : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FiveAnnuli.rows 0 111 = true := by
  apply DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.range_of_one
  intro j _
  exact DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.one_of_range FinalGateBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block018.checked ⟨by omega, by omega⟩
theorem graded : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FiveAnnuli.ports 0 1884 = true := by
  apply DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.range_of_one
  intro j _
  by_cases at384 : j.val < 384
  · exact DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.one_of_range FinalGateBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block019.checked ⟨by omega, by omega⟩
  by_cases at768 : j.val < 768
  · exact DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.one_of_range FinalGateBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block020.checked ⟨by omega, by omega⟩
  by_cases at1152 : j.val < 1152
  · exact DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.one_of_range FinalGateBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block021.checked ⟨by omega, by omega⟩
  by_cases at1536 : j.val < 1536
  · exact DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.one_of_range FinalGateBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block022.checked ⟨by omega, by omega⟩
  exact DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.one_of_range FinalGateBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block023.checked ⟨by omega, by omega⟩
theorem direct_complete : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.complete = true := Bool.and_eq_true_iff.mpr ⟨direct, universal⟩
theorem high_complete : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.HighAnnuli.complete = true := Bool.and_eq_true_iff.mpr ⟨high, universal⟩
theorem five_complete : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FiveAnnuli.complete = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨five, graded⟩, universal⟩
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates
