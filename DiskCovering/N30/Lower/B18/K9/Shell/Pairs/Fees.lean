module

public import DiskCovering.N30.Lower.B18.K9.Shell.Pairs.CellBank
meta import DiskCovering.N30.Lower.B18.K9.Shell.Pairs.CellBank

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.Pairs.B18Actual.NinePair

def piecesList := Exact.Certificate.IndexedBlocks.flattenCheckedLists (fun (t : Nat×DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCornerPrice.Band)=>DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCornerPrice.good t.2) [solid0, solid1, solid2, solid3, solid4, solid5, solid6]
def pieces : {arr : Array (Nat×DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCornerPrice.Band) // ∀ i : Fin arr.size, DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCornerPrice.good arr[i].2 = true} :=
  ⟨piecesList.val.toArray, fun i => by
    have h := List.all_eq_true.mp piecesList.property _ (List.getElem_mem (by simpa using i.isLt))
    simpa using h⟩
theorem nonempty : 0<pieces.val.size := by native_decide
def cells := DiskCovering.N30.Lower.B18.K9.Shell.Pairs.B18Actual.NinePairPartition.expand pieces.val nonempty 88310
theorem valid (j : Fin cells.size) : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCornerPrice.good cells[j]=true := DiskCovering.N30.Lower.B18.K9.Shell.Pairs.B18Actual.NinePairPartition.expand_good _ nonempty _ pieces.property j
theorem root : (DiskCovering.N30.Lower.B18.K9.Shell.Pairs.B18Actual.NinePairPartition.atBand cells 1).lo≤0 ∧ (3141593/1000000:ℚ)≤(DiskCovering.N30.Lower.B18.K9.Shell.Pairs.B18Actual.NinePairPartition.atBand cells 1).hi := by native_decide
theorem n223 : DiskCovering.N30.Lower.B18.K9.Shell.Pairs.B18Actual.NinePairPartition.acceptable cells (-223/1000) (-1/2) (1890599/1000000) 30 true 1 1=true := by native_decide
theorem n81 : DiskCovering.N30.Lower.B18.K9.Shell.Pairs.B18Actual.NinePairPartition.acceptable cells (-81/1000) (-1/2) (2021962/1000000) 30 true 1 1=true := by native_decide
theorem n35 : DiskCovering.N30.Lower.B18.K9.Shell.Pairs.B18Actual.NinePairPartition.acceptable cells (-35/1000) (-1/2) (2065312/1000000) 30 true 1 1=true := by native_decide
theorem p117 : DiskCovering.N30.Lower.B18.K9.Shell.Pairs.B18Actual.NinePairPartition.acceptable cells (117/1000) (-1/2) (2211339/1000000) 30 true 1 1=true := by native_decide
theorem p220 : DiskCovering.N30.Lower.B18.K9.Shell.Pairs.B18Actual.NinePairPartition.acceptable cells (220/1000) (-1/2) (2312734/1000000) 30 true 1 1=true := by native_decide
theorem p300 : DiskCovering.N30.Lower.B18.K9.Shell.Pairs.B18Actual.NinePairPartition.acceptable cells (300/1000) (-1/2) (2392860/1000000) 30 true 1 1=true := by native_decide
theorem p369 : DiskCovering.N30.Lower.B18.K9.Shell.Pairs.B18Actual.NinePairPartition.acceptable cells (369/1000) (-1/2) (2462937/1000000) 30 true 1 1=true := by native_decide
theorem p434 : DiskCovering.N30.Lower.B18.K9.Shell.Pairs.B18Actual.NinePairPartition.acceptable cells (434/1000) (-1/2) (2529780/1000000) 30 true 1 1=true := by native_decide
theorem p624 : DiskCovering.N30.Lower.B18.K9.Shell.Pairs.B18Actual.NinePairPartition.acceptable cells (624/1000) (-1/2) (2729816/1000000) 30 true 1 1=true := by native_decide
theorem p646 : DiskCovering.N30.Lower.B18.K9.Shell.Pairs.B18Actual.NinePairPartition.acceptable cells (646/1000) (-1/2) (2753430/1000000) 30 true 1 1=true := by native_decide
theorem p724 : DiskCovering.N30.Lower.B18.K9.Shell.Pairs.B18Actual.NinePairPartition.acceptable cells (724/1000) (-1/2) (2837920/1000000) 31 true 1 1=true := by native_decide

end DiskCovering.N30.Lower.B18.K9.Shell.Pairs.B18Actual.NinePair
