module

public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.TwoEars.Model
meta import DiskCovering.N25.Lower.B15.TwoEars.Model

@[expose] public section

namespace DiskCovering.N25.Lower.B15.TwoEars.Block003
open DiskCovering.Geometry.Basic (length)

abbrev Row := Array Int
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B15.TwoEars.check 5 10000
abbrev blockSize : Nat := 1

/-- Decoding and any source-table lookup must return none on a malformed row.
The gate also checks the original block size and the original row predicate. -/
def decoded : Option (Array Row) := some #[#[5514, 160, 160, 5536, 14269, 11547, 11377, 11377, 11547, 14269, 5536, 160, 160, 5514, 14251, 11274, 11118, 10897, 10923, 10680, 10694, 10187, 10187, 10694, 10680, 10923, 10897, 11118, 11274, 14251, 4764, 4752, 315, 2657, 315, 4752, 4764, 256, 1872, 1589, 1503, 1503, 1589, 1872, 256, 46, 5963, 5963, 6582, 6762, 442, 2383, 2383, 442, 6762, 442, 1558, 1316, 1052, 767, 1052, 1316, 1558, 442, 88, 29, 88, 161, 139, 82, 49, 793, 458, 458, 793, 49, 82, 139, 161]]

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

end DiskCovering.N25.Lower.B15.TwoEars.Block003
