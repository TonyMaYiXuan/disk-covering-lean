module

public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.TwoEars.Model
meta import DiskCovering.N25.Lower.B15.TwoEars.Model

@[expose] public section

namespace DiskCovering.N25.Lower.B15.TwoEars.Block001
open DiskCovering.Geometry.Basic (length)

abbrev Row := Array Int
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B15.TwoEars.check 3 1000
abbrev blockSize : Nat := 1

/-- Decoding and any source-table lookup must return none on a malformed row.
The gate also checks the original block size and the original row predicate. -/
def decoded : Option (Array Row) := some #[#[555, 16, 16, 555, 1698, 1698, 555, 16, 16, 555, 1687, 1181, 1167, 1113, 1116, 1093, 1094, 1068, 1067, 1139, 1139, 1067, 1068, 1094, 1093, 1116, 1113, 1167, 1181, 1687, 469, 475, -255, 475, 469, 72, 234, 144, 127, 282, 282, 127, 144, 234, 72, 5, 732, 732, 678, 672, 39, 39, 672, 39, 208, 122, 99, 85, 147, 85, 99, 122, 208, 39, 3, 4, 21, 9, 5, 233, 116, 42, 42, 116, 233, 5, 9, 21, 4]]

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

end DiskCovering.N25.Lower.B15.TwoEars.Block001
