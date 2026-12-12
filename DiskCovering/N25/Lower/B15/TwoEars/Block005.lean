module

public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.TwoEars.Model
meta import DiskCovering.N25.Lower.B15.TwoEars.Model

@[expose] public section

namespace DiskCovering.N25.Lower.B15.TwoEars.Block005
open DiskCovering.Geometry.Basic (length)

abbrev Row := Array Int
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B15.TwoEars.check 7 10000
abbrev blockSize : Nat := 1

/-- Decoding and any source-table lookup must return none on a malformed row.
The gate also checks the original block size and the original row predicate. -/
def decoded : Option (Array Row) := some #[#[5514, 162, 162, 5513, 16373, 11246, 11078, 11098, 11118, 11118, 11098, 11078, 11246, 16373, 5513, 162, 162, 5514, 16354, 11865, 11727, 10871, 10903, 10907, 10907, 10903, 10871, 11727, 11865, 16354, 4693, 4698, 736, 1408, 1358, 1408, 736, 4698, 4693, 611, 2530, 1161, 1161, 2530, 611, 46, 7024, 7024, 6774, 6649, 399, 1168, 1190, 1190, 1168, 399, 6649, 388, 2199, 978, 970, 978, 2199, 388, 88, 50, 3009, 50, 88, 156, 182, 87, 49, 1719, 1719, 49, 87, 182, 156]]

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

end DiskCovering.N25.Lower.B15.TwoEars.Block005
