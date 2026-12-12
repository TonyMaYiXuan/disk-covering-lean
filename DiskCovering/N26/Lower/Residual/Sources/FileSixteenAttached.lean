module

public import DiskCovering.N26.Lower.Residual.Sources.Blocks

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Sources.FileSixteenAttached

def blocks : List CheckedRows := [Block000.checkedRows]
def decodedBlocks : List Decoded := [Block000.decoded]

def table := indexed blocks

theorem fields_binding :
    (decodedBlocks.map Exact.Certificate.IndexedBlocks.DecodedBlock.rows).flatten.map fields =
      (decodedBlocks.map Exact.Certificate.IndexedBlocks.DecodedBlock.code).flatMap
        (fun p => (decodedFields p).getD []) :=
  project_fields decodedBlocks

end DiskCovering.N26.Lower.Residual.Sources.FileSixteenAttached
