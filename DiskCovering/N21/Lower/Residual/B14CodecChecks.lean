module

public import DiskCovering.N21.Lower.Residual.B14WheelModel
meta import DiskCovering.N21.Lower.Residual.B14WheelModel
public import DiskCovering.N21.Lower.Residual.B14CommonChecks
meta import DiskCovering.N21.Lower.Residual.B14CommonChecks

@[expose] public section

/-! Executable bad-input checks for the production reader primitives.
The large actual payloads are independently checked at their consumers. -/
namespace DiskCovering.N21.Residual.B14CodecChecks
open CompactData B14Codec

theorem rejects_truncation :
    parse ⟨2,"2 1"⟩ (readFixed 2 readNat) = none := by native_decide

theorem rejects_tail :
    parse ⟨3,"1 1 2"⟩ (readFixed 1 readNat) = none := by native_decide

theorem rejects_dimension :
    parse ⟨2,"1 0"⟩ (readFixed 2 readNat) = none := by native_decide

theorem rejects_index : parse ⟨1,"3"⟩ (readBelow 3) = none := by native_decide

theorem rejects_zero_denominator : parse ⟨2,"1 0"⟩ readRat = none := by native_decide

theorem rejects_negative_denominator : parse ⟨2,"1 -1"⟩ readRat = none := by native_decide

theorem rejects_nonpositive_weight : parse ⟨1,"0"⟩ readPositive = none := by native_decide

theorem rejects_reversed_interval :
    parse ⟨4,"2 1 1 1"⟩ B14WheelData.readBounds = none := by native_decide

theorem rejects_duplicate_members :
    parse ⟨3,"2 0 0"⟩ readMembers = none := by native_decide

theorem rejects_cross_word_members :
    parse ⟨3,"2 0 1"⟩ readMembers = none := by native_decide

/-- The six-wheel source reader uses this indexed outer format. Swapping
whole records cannot silently change the meaning of an original key. -/
theorem rejects_indexed_source_order :
    parse ⟨5,"2 1 7 0 8"⟩ (CompactInput.indexed 2 readNat) = none := by native_decide

theorem rejects_indexed_source_ordinal :
    parse ⟨3,"1 1 7"⟩ (CompactInput.indexed 1 readNat) = none := by native_decide

/-- The integer angular gate retains the complete closed boundary. -/
theorem integer_zero_boundary :
    CappedInteger.check (fun _ _ => 0) = true := by native_decide

theorem rejects_integer_negative_bound :
    CappedInteger.check (fun _ _ => -1) = false := by native_decide

/-- `10 I - 4 J` has positive values at each self-vertex, but negative
cross-vertex values.  A self-vertex-only gate would miss this input. -/
theorem rejects_integer_cross_vertex :
    CappedInteger.check (fun i j => (if i = j then 10 else 0) - 4) = false := by
  native_decide

end DiskCovering.N21.Residual.B14CodecChecks
