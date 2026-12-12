module

public import DiskCovering.N30.Lower.B17.K11.Models.Base.Block000

@[expose] public section

namespace DiskCovering.N30.Lower.B17.K11.Models.Base.ElevenLow
open HighDegree.Locations

def index := Exact.Certificate.IndexedBlocks.flattenCheckedLists bounded [
  Block000.block,
  Block001.block,
  Block002.block,
  Block003.block,
  Block004.block,
  Block005.block,
  Block006.block,
  Block007.block,
  Block008.block,
  Block009.block,
  Block010.block,
  Block011.block,
  Block012.block]
attribute [irreducible] index

end DiskCovering.N30.Lower.B17.K11.Models.Base.ElevenLow
