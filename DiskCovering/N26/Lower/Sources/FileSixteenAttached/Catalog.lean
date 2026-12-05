module

public import DiskCovering.N26.Lower.Sources.Blocks.Block030

@[expose] public section

namespace DiskCovering.N26.Sources.FileSixteenAttached

def blocks : List CheckedRows := [Block000.checkedRows]
def decodedBlocks : List Decoded := [Block000.decoded]

def table := indexed blocks

theorem fields_binding :
    (decodedBlocks.map IndexedBlocks.DecodedBlock.rows).flatten.map fields =
      (decodedBlocks.map IndexedBlocks.DecodedBlock.code).flatMap
        (fun p => (decodedFields p).getD []) :=
  project_fields decodedBlocks

end DiskCovering.N26.Sources.FileSixteenAttached
