module

public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.TwoEars.Model
meta import DiskCovering.N25.Lower.B15.TwoEars.Model

@[expose] public section

namespace DiskCovering.N25.Lower.B15.TwoEars.Block002
open DiskCovering.Geometry.Basic (length)

abbrev Row := Array Int
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B15.TwoEars.check 4 1000
abbrev blockSize : Nat := 1

/-- Decoding and any source-table lookup must return none on a malformed row.
The gate also checks the original block size and the original row predicate. -/
def decoded : Option (Array Row) := some #[#[548, 16, 16, 558, 1575, 1198, 1198, 1575, 558, 16, 16, 548, 1570, 1144, 1128, 1106, 1108, 1089, 1089, 1061, 1062, 1062, 1061, 1089, 1089, 1108, 1106, 1128, 1144, 1570, 470, 472, 91, 91, 472, 470, 53, 181, 149, 137, 281, 137, 149, 181, 53, 5, 671, 671, 670, 672, 41, 393, 41, 672, 39, 152, 127, 107, 88, 88, 107, 127, 152, 39, 3, 3, 18, 16, 8, 5, 198, 47, 37, 47, 198, 5, 8, 16, 18]]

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

end DiskCovering.N25.Lower.B15.TwoEars.Block002
