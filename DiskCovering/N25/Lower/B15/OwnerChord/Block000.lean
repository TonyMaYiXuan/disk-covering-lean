module

public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.OwnerChord.Model
meta import DiskCovering.Exact.Certificate.CheckedArrayBlocks
meta import DiskCovering.N25.Lower.B15.OwnerChord.Model

@[expose] public section

namespace DiskCovering.N25.Lower.B15.OwnerChord.Block000
open Geometry.Basic (length)

abbrev Row := Array Int
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B15.OwnerChord.check
abbrev blockSize : Nat := 1

/-- Decoding and any source-table lookup must return none on a malformed row.
The gate also checks the original block size and the original row predicate. -/
def decoded : Option (Array Row) := some #[#[3232, 3229, 4480, 4480, 3229, 3232, 130808, 55247, 54888, 43680, 43871, 34513, 34746, 24665, 24578, 45869, 45621, 47476, 47476, 45621, 45869, 24579, 24665, 34746, 34513, 43871, 43680, 54888, 55247, 130808, -684, 263, -684, 10862, -2220, -1300, -477, 14280, 2673, 2673, 14280, -477, -1300, -2220, 10862, 11635, 59154, 226, 1474, 68, 34518, 12235, 10359, 11228, 11228, 10359, 12235, 34518, 68, 1474, 226, 36299]]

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

end DiskCovering.N25.Lower.B15.OwnerChord.Block000
