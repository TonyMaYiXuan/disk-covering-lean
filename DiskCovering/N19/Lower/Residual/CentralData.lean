module

public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N19.Lower.Residual.CentralRangeChecker
public import DiskCovering.N19.Lower.Residual.CentralTrigChecks
public import DiskCovering.N19.Lower.Residual.CentralData.Block000
public import DiskCovering.N19.Lower.Residual.CentralData.Block001
public import DiskCovering.N19.Lower.Residual.CentralData.Block002
public import DiskCovering.N19.Lower.Residual.CentralData.Block003
public import DiskCovering.N19.Lower.Residual.CentralData.Block004
public import DiskCovering.N19.Lower.Residual.CentralData.Block005
public import DiskCovering.N19.Lower.Residual.CentralData.Block006
public import DiskCovering.N19.Lower.Residual.CentralData.Block007
public import DiskCovering.N19.Lower.Residual.CentralData.Block008
public import DiskCovering.N19.Lower.Residual.CentralData.Block009
public import DiskCovering.N19.Lower.Residual.CentralData.Block010
public import DiskCovering.N19.Lower.Residual.CentralData.Block011
public import DiskCovering.N19.Lower.Residual.CentralData.Block012
public import DiskCovering.N19.Lower.Residual.CentralData.Block013
meta import DiskCovering.N19.Lower.Residual.CentralData.Block000
meta import DiskCovering.N19.Lower.Residual.CentralData.Block001
meta import DiskCovering.N19.Lower.Residual.CentralData.Block002
meta import DiskCovering.N19.Lower.Residual.CentralData.Block003
meta import DiskCovering.N19.Lower.Residual.CentralData.Block004
meta import DiskCovering.N19.Lower.Residual.CentralData.Block005
meta import DiskCovering.N19.Lower.Residual.CentralData.Block006
meta import DiskCovering.N19.Lower.Residual.CentralData.Block007
meta import DiskCovering.N19.Lower.Residual.CentralData.Block008
meta import DiskCovering.N19.Lower.Residual.CentralData.Block009
meta import DiskCovering.N19.Lower.Residual.CentralData.Block010
meta import DiskCovering.N19.Lower.Residual.CentralData.Block011
meta import DiskCovering.N19.Lower.Residual.CentralData.Block012
meta import DiskCovering.N19.Lower.Residual.CentralData.Block013
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.N19.Lower.Residual.CentralRangeChecker
meta import DiskCovering.N19.Lower.Residual.CentralTrigChecks

@[expose] public section

namespace DiskCovering.N19.Lower.Residual.Hexagon.CentralData
open DiskCovering.N19.Lower.Residual.Hexagon.BoxPartition DiskCovering.N19.Lower.Residual.Hexagon.CentralRangeChecker DiskCovering.N19.Lower.Residual.Hexagon.CentralTrigData

structure Chunk where
  root : Box
  certificate : Certificate

def checkChunk (c : Chunk) : Bool :=
  DiskCovering.N19.Lower.Residual.Hexagon.CentralRangeChecker.check cosEntries sinEntries c.certificate c.root

def checkedChunk (c : Chunk) (hc : checkChunk c = true) :
    {rows : List Chunk // rows.all checkChunk = true} :=
  ⟨[c], by simp [hc]⟩

/-- Preserve the original order of the independently checked subtrees. -/
def checkedTable : Exact.Certificate.IndexedBlocks.Checked (fun c => checkChunk c = true) :=
  Exact.Certificate.IndexedBlocks.ofCheckedLists checkChunk [
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block000.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block000.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block000.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block001.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block001.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block001.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block002.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block002.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block002.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block003.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block003.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block003.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block004.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block004.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block004.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block005.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block005.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block005.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block006.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block006.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block006.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block007.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block007.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block007.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block008.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block008.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block008.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block009.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block009.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block009.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block010.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block010.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block010.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block011.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block011.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block011.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block012.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block012.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block012.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block013.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block013.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block013.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block014.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block014.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block014.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block015.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block015.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block015.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block016.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block016.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block016.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block017.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block017.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block017.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block018.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block018.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block018.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block019.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block019.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block019.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block020.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block020.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block020.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block021.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block021.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block021.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block022.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block022.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block022.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block023.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block023.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block023.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block024.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block024.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block024.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block025.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block025.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block025.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block026.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block026.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block026.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block027.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block027.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block027.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block028.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block028.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block028.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block029.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block029.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block029.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block030.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block030.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block030.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block031.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block031.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block031.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block032.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block032.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block032.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block033.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block033.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block033.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block034.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block034.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block034.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block035.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block035.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block035.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block036.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block036.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block036.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block037.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block037.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block037.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block038.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block038.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block038.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block039.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block039.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block039.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block040.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block040.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block040.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block041.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block041.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block041.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block042.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block042.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block042.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block043.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block043.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block043.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block044.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block044.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block044.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block045.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block045.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block045.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block046.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block046.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block046.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block047.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block047.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block047.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block048.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block048.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block048.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block049.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block049.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block049.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block050.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block050.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block050.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block051.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block051.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block051.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block052.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block052.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block052.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block053.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block053.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block053.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block054.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block054.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block054.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block055.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block055.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block055.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block056.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block056.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block056.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block057.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block057.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block057.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block058.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block058.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block058.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block059.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block059.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block059.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block060.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block060.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block060.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block061.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block061.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block061.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block062.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block062.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block062.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block063.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block063.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block063.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block064.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block064.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block064.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block065.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block065.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block065.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block066.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block066.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block066.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block067.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block067.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block067.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block068.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block068.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block068.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block069.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block069.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block069.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block070.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block070.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block070.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block071.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block071.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block071.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block072.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block072.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block072.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block073.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block073.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block073.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block074.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block074.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block074.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block075.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block075.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block075.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block076.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block076.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block076.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block077.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block077.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block077.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block078.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block078.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block078.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block079.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block079.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block079.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block080.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block080.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block080.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block081.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block081.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block081.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block082.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block082.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block082.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block083.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block083.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block083.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block084.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block084.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block084.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block085.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block085.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block085.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block086.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block086.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block086.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block087.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block087.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block087.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block088.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block088.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block088.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block089.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block089.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block089.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block090.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block090.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block090.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block091.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block091.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block091.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block092.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block092.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block092.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block093.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block093.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block093.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block094.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block094.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block094.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block095.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block095.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block095.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block096.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block096.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block096.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block097.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block097.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block097.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block098.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block098.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block098.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block099.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block099.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block099.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block100.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block100.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block100.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block101.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block101.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block101.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block102.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block102.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block102.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block103.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block103.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block103.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block104.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block104.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block104.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block105.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block105.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block105.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block106.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block106.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block106.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block107.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block107.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block107.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block108.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block108.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block108.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block109.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block109.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block109.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block110.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block110.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block110.actual_check,
    checkedChunk ⟨DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block111.root, DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block111.actual⟩ DiskCovering.N19.Lower.Residual.CentralData.Hexagon.Block111.actual_check
  ]

theorem chunks_size : checkedTable.val.size = 112 := rfl

def chunk (i : Fin 112) : Chunk :=
  checkedTable.val.get (Fin.cast chunks_size.symm i)

theorem chunk_check (i : Fin 112) : checkChunk (chunk i) = true :=
  checkedTable.property (Fin.cast chunks_size.symm i)

def boxes (i : Fin 112) : Box := (chunk i).root
def root : Box := ⟨![(121 / 200), 0, 0], ![(9 / 5), 1, (857142857143 / 1000000000000)]⟩
def coverage : DiskCovering.N19.Lower.Residual.Hexagon.BoxPartition.Tree 112 :=
(.split 2 (428571428571 / 1000000000000)
(.leaf ⟨0, by decide⟩)
(.split 0 (481 / 400)
(.split 1 (1 / 2)
(.split 2 (642857142857 / 1000000000000)
(.split 0 (723 / 800)
(.split 1 (1 / 4)
(.split 2 (267857142857 / 500000000000)
(.leaf ⟨1, by decide⟩)
(.split 0 (1207 / 1600)
(.leaf ⟨2, by decide⟩)
(.split 1 (1 / 8)
(.leaf ⟨3, by decide⟩)
(.split 2 (117857142857 / 200000000000)
(.leaf ⟨4, by decide⟩)
(.split 0 (2653 / 3200)
(.leaf ⟨5, by decide⟩)
(.split 1 (3 / 16)
(.leaf ⟨6, by decide⟩)
(.leaf ⟨7, by decide⟩)))))))
(.split 2 (267857142857 / 500000000000)
(.leaf ⟨8, by decide⟩)
(.split 0 (1207 / 1600)
(.leaf ⟨9, by decide⟩)
(.split 1 (3 / 8)
(.split 2 (117857142857 / 200000000000)
(.split 0 (2653 / 3200)
(.leaf ⟨10, by decide⟩)
(.split 1 (5 / 16)
(.split 0 (1109 / 1280)
(.leaf ⟨11, by decide⟩)
(.leaf ⟨12, by decide⟩))
(.leaf ⟨13, by decide⟩)))
(.split 0 (2653 / 3200)
(.split 1 (5 / 16)
(.leaf ⟨14, by decide⟩)
(.split 2 (616071428571 / 1000000000000)
(.leaf ⟨15, by decide⟩)
(.split 0 (5067 / 6400)
(.leaf ⟨16, by decide⟩)
(.split 1 (11 / 32)
(.leaf ⟨17, by decide⟩)
(.leaf ⟨18, by decide⟩)))))
(.split 1 (5 / 16)
(.split 2 (616071428571 / 1000000000000)
(.split 0 (1109 / 1280)
(.leaf ⟨19, by decide⟩)
(.leaf ⟨20, by decide⟩))
(.leaf ⟨21, by decide⟩))
(.split 2 (616071428571 / 1000000000000)
(.split 0 (1109 / 1280)
(.split 1 (11 / 32)
(.leaf ⟨22, by decide⟩)
(.leaf ⟨23, by decide⟩))
(.leaf ⟨24, by decide⟩))
(.split 0 (1109 / 1280)
(.split 1 (11 / 32)
(.leaf ⟨25, by decide⟩)
(.leaf ⟨26, by decide⟩))
(.leaf ⟨27, by decide⟩))))))
(.split 2 (117857142857 / 200000000000)
(.leaf ⟨28, by decide⟩)
(.split 0 (2653 / 3200)
(.split 1 (7 / 16)
(.split 2 (616071428571 / 1000000000000)
(.leaf ⟨29, by decide⟩)
(.split 0 (5067 / 6400)
(.leaf ⟨30, by decide⟩)
(.leaf ⟨31, by decide⟩)))
(.leaf ⟨32, by decide⟩))
(.split 1 (7 / 16)
(.split 2 (616071428571 / 1000000000000)
(.leaf ⟨33, by decide⟩)
(.leaf ⟨34, by decide⟩))
(.leaf ⟨35, by decide⟩))))))))
(.split 1 (1 / 4)
(.split 2 (267857142857 / 500000000000)
(.split 0 (337 / 320)
(.leaf ⟨36, by decide⟩)
(.leaf ⟨37, by decide⟩))
(.split 0 (337 / 320)
(.split 1 (1 / 8)
(.split 2 (117857142857 / 200000000000)
(.split 0 (3131 / 3200)
(.leaf ⟨38, by decide⟩)
(.split 1 (1 / 16)
(.leaf ⟨39, by decide⟩)
(.leaf ⟨40, by decide⟩)))
(.split 0 (3131 / 3200)
(.leaf ⟨41, by decide⟩)
(.leaf ⟨42, by decide⟩)))
(.split 2 (117857142857 / 200000000000)
(.split 0 (3131 / 3200)
(.split 1 (3 / 16)
(.leaf ⟨43, by decide⟩)
(.split 0 (6023 / 6400)
(.leaf ⟨44, by decide⟩)
(.leaf ⟨45, by decide⟩)))
(.split 1 (3 / 16)
(.leaf ⟨46, by decide⟩)
(.leaf ⟨47, by decide⟩)))
(.split 0 (3131 / 3200)
(.split 1 (3 / 16)
(.leaf ⟨48, by decide⟩)
(.leaf ⟨49, by decide⟩))
(.leaf ⟨50, by decide⟩))))
(.leaf ⟨51, by decide⟩)))
(.split 2 (267857142857 / 500000000000)
(.leaf ⟨52, by decide⟩)
(.split 0 (337 / 320)
(.split 1 (3 / 8)
(.split 2 (117857142857 / 200000000000)
(.split 0 (3131 / 3200)
(.split 1 (5 / 16)
(.split 0 (6023 / 6400)
(.leaf ⟨53, by decide⟩)
(.leaf ⟨54, by decide⟩))
(.leaf ⟨55, by decide⟩))
(.leaf ⟨56, by decide⟩))
(.split 0 (3131 / 3200)
(.leaf ⟨57, by decide⟩)
(.leaf ⟨58, by decide⟩)))
(.leaf ⟨59, by decide⟩))
(.leaf ⟨60, by decide⟩)))))
(.split 0 (723 / 800)
(.split 1 (1 / 4)
(.leaf ⟨61, by decide⟩)
(.split 2 (3 / 4)
(.split 0 (1207 / 1600)
(.split 1 (3 / 8)
(.leaf ⟨62, by decide⟩)
(.split 2 (174107142857 / 250000000000)
(.split 0 (87 / 128)
(.leaf ⟨63, by decide⟩)
(.split 1 (7 / 16)
(.split 0 (4589 / 6400)
(.leaf ⟨64, by decide⟩)
(.leaf ⟨65, by decide⟩))
(.leaf ⟨66, by decide⟩)))
(.split 0 (87 / 128)
(.leaf ⟨67, by decide⟩)
(.split 1 (7 / 16)
(.split 2 (361607142857 / 500000000000)
(.leaf ⟨68, by decide⟩)
(.leaf ⟨69, by decide⟩))
(.split 2 (361607142857 / 500000000000)
(.leaf ⟨70, by decide⟩)
(.leaf ⟨71, by decide⟩))))))
(.split 1 (3 / 8)
(.split 2 (174107142857 / 250000000000)
(.split 0 (2653 / 3200)
(.split 1 (5 / 16)
(.leaf ⟨72, by decide⟩)
(.split 0 (5067 / 6400)
(.leaf ⟨73, by decide⟩)
(.split 1 (11 / 32)
(.leaf ⟨74, by decide⟩)
(.leaf ⟨75, by decide⟩))))
(.leaf ⟨76, by decide⟩))
(.leaf ⟨77, by decide⟩))
(.split 2 (174107142857 / 250000000000)
(.split 0 (2653 / 3200)
(.split 1 (7 / 16)
(.split 0 (5067 / 6400)
(.split 1 (13 / 32)
(.split 2 (334821428571 / 500000000000)
(.leaf ⟨78, by decide⟩)
(.leaf ⟨79, by decide⟩))
(.split 2 (334821428571 / 500000000000)
(.leaf ⟨80, by decide⟩)
(.leaf ⟨81, by decide⟩)))
(.split 1 (13 / 32)
(.leaf ⟨82, by decide⟩)
(.leaf ⟨83, by decide⟩)))
(.split 0 (5067 / 6400)
(.leaf ⟨84, by decide⟩)
(.leaf ⟨85, by decide⟩)))
(.leaf ⟨86, by decide⟩))
(.leaf ⟨87, by decide⟩))))
(.split 0 (1207 / 1600)
(.split 1 (3 / 8)
(.leaf ⟨88, by decide⟩)
(.split 2 (803571428571 / 1000000000000)
(.split 0 (87 / 128)
(.leaf ⟨89, by decide⟩)
(.split 1 (7 / 16)
(.leaf ⟨90, by decide⟩)
(.leaf ⟨91, by decide⟩)))
(.split 0 (87 / 128)
(.leaf ⟨92, by decide⟩)
(.leaf ⟨93, by decide⟩))))
(.leaf ⟨94, by decide⟩))))
(.leaf ⟨95, by decide⟩)))
(.split 2 (642857142857 / 1000000000000)
(.leaf ⟨96, by decide⟩)
(.split 0 (723 / 800)
(.split 1 (3 / 4)
(.split 2 (3 / 4)
(.split 0 (1207 / 1600)
(.leaf ⟨97, by decide⟩)
(.leaf ⟨98, by decide⟩))
(.split 0 (1207 / 1600)
(.split 1 (5 / 8)
(.split 2 (803571428571 / 1000000000000)
(.split 0 (87 / 128)
(.leaf ⟨99, by decide⟩)
(.leaf ⟨100, by decide⟩))
(.split 0 (87 / 128)
(.split 1 (9 / 16)
(.split 2 (830357142857 / 1000000000000)
(.leaf ⟨101, by decide⟩)
(.split 0 (4111 / 6400)
(.leaf ⟨102, by decide⟩)
(.split 1 (17 / 32)
(.leaf ⟨103, by decide⟩)
(.leaf ⟨104, by decide⟩))))
(.leaf ⟨105, by decide⟩))
(.leaf ⟨106, by decide⟩)))
(.leaf ⟨107, by decide⟩))
(.leaf ⟨108, by decide⟩)))
(.leaf ⟨109, by decide⟩))
(.leaf ⟨110, by decide⟩))))
(.leaf ⟨111, by decide⟩)))

theorem coverage_check : coverage.check boxes root = true := by native_decide

theorem actual_bound {x : Fin 3 → ℝ} (hx : root.Contains x) (hd : Domain x) : residual x ≤ 7 / 30 := by
  obtain ⟨i, hi⟩ := coverage.sound boxes root coverage_check hx
  exact DiskCovering.N19.Lower.Residual.Hexagon.CentralRangeChecker.sound cosEntries sinEntries (chunk i).certificate (chunk i).root
    cosEntries_check sinEntries_check (chunk_check i) hi hd

end DiskCovering.N19.Lower.Residual.Hexagon.CentralData
