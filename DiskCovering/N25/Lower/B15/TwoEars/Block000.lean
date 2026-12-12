module

public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.TwoEars.Model
meta import DiskCovering.N25.Lower.B15.TwoEars.Model

@[expose] public section

namespace DiskCovering.N25.Lower.B15.TwoEars.Block000
open DiskCovering.Geometry.Basic (length)

abbrev Row := Array Int
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B15.TwoEars.check 2 10000
abbrev blockSize : Nat := 1

/-- Decoding and any source-table lookup must return none on a malformed row.
The gate also checks the original block size and the original row predicate. -/
def decoded : Option (Array Row) := some #[#[5519, 8, 8, 6909, 6909, 8, 8, 5519, 13451, 11271, 10996, 11039, 11067, 11013, 11014, 10972, 10973, 10989, 10988, 10988, 10989, 10973, 10972, 11014, 11013, 11067, 11039, 10996, 11271, 13451, 4665, 4487, 4487, 4665, -1205, 183, 116, 121, 157, 158, 157, 121, 116, 183, -1205, 2, 5309, 5309, 7222, 7088, 1695, 7088, 17, 40, 34, 34, 33, 33, 33, 33, 34, 34, 40, 17, 2, 2, 3, 2, 75, 68, 56, 50, 56, 68, 75, 2, 3, 2, 2]]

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

end DiskCovering.N25.Lower.B15.TwoEars.Block000
