module

public import DiskCovering.N21.Lower.Classification.SixDisk.Compact
meta import DiskCovering.N21.Lower.Classification.SixDisk.Compact

@[expose] public section

/-! Small pure-kernel rejection checks for the actual six-disk formats.
Successful structural parsing is deliberately distinct from energy acceptance. -/
namespace DiskCovering.N21.Lower.Classification.SixDisk.CompactChecks

theorem table_truncated : (DiskCovering.N21.Lower.Classification.SixDisk.Compact.decodeTable ⟨6, r"1OZb+00,y:C.zDwBPb]+0ssIb6aWAKvVb0P4zteY"⟩).isNone = true := by
  native_decide

theorem table_trailing : (DiskCovering.N21.Lower.Classification.SixDisk.Compact.decodeTable ⟨8, r"1OZb+00,y=C.zDwBPb]+0]]Rs8~[8y$?d)h8p_JH05"⟩).isNone = true := by
  native_decide

theorem table_zero_denominator : (DiskCovering.N21.Lower.Classification.SixDisk.Compact.decodeTable ⟨7, r"1OZb+00,y;C=2U4At)#)0]]R6bpQYWb6G$S0CI."⟩).isNone = true := by
  native_decide

theorem table_negative_denominator : (DiskCovering.N21.Lower.Classification.SixDisk.Compact.decodeTable ⟨7, r"1p!k,00,y;3JM7VA@=u$0ssIr[Tzg[C-.D9tUB&%00"⟩).isNone = true := by
  native_decide

theorem table_zero_trig_denominator : (DiskCovering.N21.Lower.Classification.SixDisk.Compact.decodeTable ⟨7, r"1OZb+0RUtN2;+=ZGa(5H00000WIX=;1i-"⟩).isNone = true := by
  native_decide

theorem table_duplicate_argument : (DiskCovering.N21.Lower.Classification.SixDisk.Compact.decodeTable ⟨10, r"1OZb+00,y@2;zoKGAJl00]]avS?xk8lmPR]RvULU0aQI"⟩).isNone = true := by
  native_decide

theorem table_wrong_order : (DiskCovering.N21.Lower.Classification.SixDisk.Compact.decodeTable ⟨10, r"1OZb+00,y@2;zoKGAJl00]]afIRF3vlmPe0D/POj0WO"⟩).isNone = true := by
  native_decide

theorem table_argument_out_of_range : (DiskCovering.N21.Lower.Classification.SixDisk.Compact.decodeTable ⟨7, r"1OZb+00,y;C/3Y!A_A-*0ssIr9smFUWdJ.nOAp/600"⟩).isNone = true := by
  native_decide

theorem tree_truncated : (DiskCovering.N21.Lower.Classification.SixDisk.Compact.decodeTrees ⟨10, r"00C1&0s#OD0s-a800R-NFaQ7mn+=6k"⟩).isNone = true := by
  native_decide

theorem tree_trailing : (DiskCovering.N21.Lower.Classification.SixDisk.Compact.decodeTrees ⟨12, r"00C1&0s#OF0s-a800SWcFaQ7mH5-t_01"⟩).isNone = true := by
  native_decide

theorem tree_forward_reference : (DiskCovering.N21.Lower.Classification.SixDisk.Compact.decodeTrees ⟨11, r"00C1&0s#OE0s-a800JTcAOHXW!eCwi0a"⟩).isNone = true := by
  native_decide

theorem tree_bad_leaf : (DiskCovering.N21.Lower.Classification.SixDisk.Compact.decodeTrees ⟨11, r"00C1&0s#OE0s-a800R-NFaQ7muw9w_0P"⟩).isNone = true := by
  native_decide

theorem tree_bad_axis : (DiskCovering.N21.Lower.Classification.SixDisk.Compact.decodeTrees ⟨11, r"00C1&0s#OE0^NsC05c*3AOHXWgiZDU01)"⟩).isNone = true := by
  native_decide

theorem tree_bad_key : (DiskCovering.N21.Lower.Classification.SixDisk.Compact.decodeTrees ⟨11, r"00C1&0s#OE0s-a800SZdAOipZehD=J0hJU"⟩).isNone = true := by
  native_decide

theorem tree_bad_root : (DiskCovering.N21.Lower.Classification.SixDisk.Compact.decodeTrees ⟨11, r"00C1&0s#OE0s-a800SZdAOipZFA+8X05YP"⟩).isNone = true := by
  native_decide

end DiskCovering.N21.Lower.Classification.SixDisk.CompactChecks
