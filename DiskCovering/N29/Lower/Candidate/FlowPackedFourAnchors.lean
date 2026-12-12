module

public import DiskCovering.N29.Lower.Candidate.FlowPackedProbe
meta import DiskCovering.N29.Lower.Candidate.FlowPackedProbe

@[expose] public section

namespace DiskCovering.N29.Lower.Candidate.FlowRoot.Colex

/-- All sextic colex tuples with greatest original anchor index 3. -/
theorem checked_fourth_anchor : chunk 28 56 = true := by native_decide

/-- Every sextic coefficient supported on the first four original anchors. -/
theorem checked_four_anchor_prefix : chunk 0 84 = true :=
  chunk_append (lo := 0) (left := 28) (right := 56) checked_prefix
    checked_fourth_anchor

theorem checked_complement_prefix : chunk 7 77 = true :=
  chunk_append (lo := 7) (left := 21) (right := 56)
    checked_first_anchor_extension checked_fourth_anchor

end DiskCovering.N29.Lower.Candidate.FlowRoot.Colex
