module

public import DiskCovering.N21.Lower.Residual.B14WheelModel
meta import DiskCovering.N21.Lower.Residual.B14WheelModel
public import DiskCovering.N21.Lower.Residual.B14CommonChecks
meta import DiskCovering.N21.Lower.Residual.B14CommonChecks

@[expose] public section

/-! Executable bad-input checks for the production reader primitives.
The large actual payloads are independently checked at their consumers. -/
namespace DiskCovering.N21.Lower.Residual.B14CodecChecks
open Exact.Certificate.CompactStream DiskCovering.N21.Lower.Residual.B14Codec

theorem rejects_truncation :
    parse ⟨2, r"00C1&0s#O50s-a8009sJ000000#L"⟩ (readFixed 2 readNat) = none := by native_decide

theorem rejects_tail :
    parse ⟨3, r"00C1&0s#O60s-a8009sJ000003G5"⟩ (readFixed 1 readNat) = none := by native_decide

theorem rejects_dimension :
    parse ⟨2, r"00C1&0RaF40RaI4000pI00000093"⟩ (readFixed 2 readNat) = none := by native_decide

theorem rejects_index : parse ⟨1, r"00C1&0s-U50s-a8000mI000000I6"⟩ (readBelow 3) = none := by native_decide

theorem rejects_zero_denominator : parse ⟨2, r"00C1&0RaF40RaI4000pI00000093"⟩ readRat = none := by native_decide

theorem rejects_negative_denominator : parse ⟨2, r"0RdA(0s#O50s-a8009sJ000000#L"⟩ readRat = none := by native_decide

theorem rejects_nonpositive_weight : parse ⟨1, r"00C1&00001000000003100000000"⟩ readPositive = none := by native_decide

theorem rejects_reversed_interval :
    parse ⟨4, r"00C1&0s#O70s-a800JNa5C8xG0LV8"⟩ DiskCovering.N21.Lower.Residual.B14WheelData.readBounds = none := by native_decide

theorem rejects_duplicate_members :
    parse ⟨3, r"00C1&0s-U70s-a8000pJ000000F5"⟩ readMembers = none := by native_decide

theorem rejects_cross_word_members :
    parse ⟨3, r"00C1&0s#O60s-a800ANb000008U&"⟩ readMembers = none := by native_decide

/-- The six-wheel source reader uses this indexed outer format. Swapping
whole records cannot silently change the meaning of an original key. -/
theorem rejects_indexed_source_order :
    parse ⟨5, r"00C1&0s#O81Ox-F0wOa600000A%6G("⟩ (DiskCovering.N21.Lower.Residual.CompactInput.indexed 2 readNat) = none := by native_decide

theorem rejects_indexed_source_ordinal :
    parse ⟨3, r"00C1&0^5X70^NsC009sK000008-["⟩ (DiskCovering.N21.Lower.Residual.CompactInput.indexed 1 readNat) = none := by native_decide

/-- The integer angular gate retains the complete closed boundary. -/
theorem integer_zero_boundary :
    DiskCovering.N21.Lower.Residual.CappedInteger.check (fun _ _ => 0) = true := by native_decide

theorem rejects_integer_negative_bound :
    DiskCovering.N21.Lower.Residual.CappedInteger.check (fun _ _ => -1) = false := by native_decide

/-- `10 I - 4 J` has positive values at each self-vertex, but negative
cross-vertex values.  A self-vertex-only gate would miss this input. -/
theorem rejects_integer_cross_vertex :
    DiskCovering.N21.Lower.Residual.CappedInteger.check (fun i j => (if i = j then 10 else 0) - 4) = false := by
  native_decide

end DiskCovering.N21.Lower.Residual.B14CodecChecks
