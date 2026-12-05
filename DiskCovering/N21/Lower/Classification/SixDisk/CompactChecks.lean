module

public import DiskCovering.N21.Lower.Classification.SixDisk.Compact
meta import DiskCovering.N21.Lower.Classification.SixDisk.Compact

@[expose] public section

/-! Small pure-kernel rejection checks for the actual six-disk formats.
Successful structural parsing is deliberately distinct from energy acceptance. -/
namespace DiskCovering.N21.SixDisk.CompactChecks

theorem table_truncated : (Compact.decodeTable ⟨6, "1 b4 cre66i9s 1 4s 0"⟩).isNone = true := by
  native_decide

theorem table_trailing : (Compact.decodeTable ⟨8, "1 b4 cre66i9s 1 4s 0 0 0"⟩).isNone = true := by
  native_decide

theorem table_zero_denominator : (Compact.decodeTable ⟨7, "1 0 cre66i9s 1 4s 0 0"⟩).isNone = true := by
  native_decide

theorem table_negative_denominator : (Compact.decodeTable ⟨7, "1 -b4 cre66i9s 1 4s 0 0"⟩).isNone = true := by
  native_decide

theorem table_zero_trig_denominator : (Compact.decodeTable ⟨7, "1 b4 0 1 4s 0 0"⟩).isNone = true := by
  native_decide

theorem table_duplicate_argument : (Compact.decodeTable ⟨10, "1 b4 cre66i9s 2 4s 0 0 4s 0 0"⟩).isNone = true := by
  native_decide

theorem table_wrong_order : (Compact.decodeTable ⟨10, "1 b4 cre66i9s 2 4s 0 0 4r 0 0"⟩).isNone = true := by
  native_decide

theorem table_argument_out_of_range : (Compact.decodeTable ⟨7, "1 b4 cre66i9s 1 1up 0 0"⟩).isNone = true := by
  native_decide

theorem tree_truncated : (Compact.decodeTrees ⟨10, "1 1 0 @1,4 1 0 2"⟩).isNone = true := by
  native_decide

theorem tree_trailing : (Compact.decodeTrees ⟨12, "1 1 0 @1,4 1 0 2 0 0"⟩).isNone = true := by
  native_decide

theorem tree_forward_reference : (Compact.decodeTrees ⟨11, "1 1 1 0 0 0 0 1 0 2 0"⟩).isNone = true := by
  native_decide

theorem tree_bad_leaf : (Compact.decodeTrees ⟨11, "1 1 0 1 0 0 0 1 0 2 0"⟩).isNone = true := by
  native_decide

theorem tree_bad_axis : (Compact.decodeTrees ⟨11, "1 1 6 0 0 0 0 1 0 2 0"⟩).isNone = true := by
  native_decide

theorem tree_bad_key : (Compact.decodeTrees ⟨11, "1 1 0 0 0 1 0 1 0 2 0"⟩).isNone = true := by
  native_decide

theorem tree_bad_root : (Compact.decodeTrees ⟨11, "1 1 0 0 0 0 1 1 0 2 0"⟩).isNone = true := by
  native_decide

end DiskCovering.N21.SixDisk.CompactChecks
