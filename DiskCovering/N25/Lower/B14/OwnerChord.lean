module

public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.Classification.B14Budget
meta import DiskCovering.Exact.Certificate.CheckedArrayBlocks
meta import DiskCovering.N25.Lower.Classification.B14Budget

@[expose] public section

namespace DiskCovering.N25.Lower.B14.OwnerChord.Block000
open Geometry.Basic (length)

abbrev Row := Array Int
abbrev accept : Row → Bool := Classification.B14Budget.chordCheck
abbrev blockSize : Nat := 1

/-- Decoding and any source-table lookup must return none on a malformed row.
The gate also checks the original block size and the original row predicate. -/
def decoded : Option (Array Row) := some #[#[57974, 38998, 38998, 57974, 139293, 132015, 131043, 131337, 131402, 131390, 131388, 131388, 131388, 131388, 131388, 131388, 131388, 131388, 131388, 131388, 131388, 131388, 131390, 131402, 131337, 131043, 132015, 139293, 7932, 7932, -6270, 1946, 1724, 1732, 1732, 1732, 1732, 1732, 1732, 1724, 1946, -6270, 52778, 53106]]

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

end DiskCovering.N25.Lower.B14.OwnerChord.Block000
