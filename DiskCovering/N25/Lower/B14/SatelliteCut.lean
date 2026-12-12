module

public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.Classification.B14SatelliteForm
meta import DiskCovering.Exact.Certificate.CheckedArrayBlocks
meta import DiskCovering.N25.Lower.Classification.B14SatelliteForm

@[expose] public section

namespace DiskCovering.N25.Lower.B14.SatelliteCut.Block000
open DiskCovering.Geometry.Basic (length)

abbrev Row := Classification.B14SatelliteForm.Pair
abbrev accept : Row → Bool := Classification.B14SatelliteForm.both
abbrev blockSize : Nat := 1

/-- Decoding and any source-table lookup must return none on a malformed row.
The gate also checks the original block size and the original row predicate. -/
def decoded : Option (Array Row) := some #[⟨#[108192, 85887, 85887, 108192, 104817, 95595, 94219, 94960, 95114, 95041, 95027, 95033, 95035, 95034, 95034, 95034, 95034, 95034, 95034, 95035, 95033, 95027, 95041, 95114, 94960, 94219, 95595, 104817, 3949, 3949, -3976, 892, 463, 505, 501, 501, 501, 501, 505, 463, 892, -3976, 27938, 27938, 85, 1885, 85814],
    #[110256, 85656, 85717, 85717, 85656, 110256, 137637, 120361, 118812, 119306, 119425, 119395, 119391, 119392, 119392, 119392, 119392, 119392, 119392, 119392, 119392, 119391, 119395, 119425, 119306, 118812, 120361, 137637, 1897, 13661, 1897, -7704, 2312, 1922, 1940, 1939, 1939, 1939, 1940, 1922, 2312, -7704, 49810, 49810, 2253, 35989, 22182]⟩]

theorem checked : Exact.Certificate.IndexedBlocks.checkArrayBlock accept blockSize decoded = true := by
  native_decide

opaque checkedBlock : Exact.Certificate.IndexedBlocks.CheckedArrayBlock accept blockSize :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded decoded checked

def rows : List Row := checkedBlock.rows.toList

theorem rows_checked : rows.all accept = true := by
  simpa only [rows, Array.all_toList] using checkedBlock.checked

theorem rows_length : rows.length = blockSize := by
  simpa only [rows, Array.length_toList] using checkedBlock.count

/-- The list assembler consumes the same export from packed and array blocks. -/
def checkedRows : {data : List Row // data.all accept = true} :=
  ⟨rows, rows_checked⟩

theorem row_checked (i : Fin blockSize) : accept (checkedBlock.get i) = true :=
  checkedBlock.get_check i

end DiskCovering.N25.Lower.B14.SatelliteCut.Block000
