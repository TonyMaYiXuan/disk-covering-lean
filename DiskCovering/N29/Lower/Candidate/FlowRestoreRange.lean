module

public import DiskCovering.N29.Lower.Candidate.FlowSparse

@[expose] public section

/-! Bind the integer restoration stencil to the original six physical anchors. -/
namespace DiskCovering.N29.Lower.Candidate.FlowRoot.Colex

open DiskCovering.N29.Lower.Candidate.FlowVariance

def physicalRestoreTerms (j : Anchor) (t : Fin 6 → Anchor) : List (Nat × Nat) :=
  let copies := (occurrences t j).card
  (List.range copies).map fun k =>
    ((slotOfIndex (tupleIndex (replaceCopies t j (firstCopies t j (k+1))))).val,
      binom copies (k+1))

def checkRestorationAt (s : Slot) : Bool :=
  let anchors := DiskCovering.N29.Lower.Candidate.FlowIntegerRows.anchorRows.getD s.val #[]
  let t := tuple s
  (List.finRange 16).all fun j => decide
    (DiskCovering.N29.Lower.Candidate.FlowIntegerRows.restoreTerms anchors j.succ.val = physicalRestoreTerms j.succ t)

def checkRestorationRange (start count : Nat) : Bool :=
  (List.range count).all fun d =>
    if h : start + d < 74613 then checkRestorationAt ⟨start + d,h⟩ else false

theorem restorationRange_at {start count : Nat} (accepted : checkRestorationRange start count = true)
    (s : Slot) (lower : start ≤ s.val) (upper : s.val < start + count) :
    checkRestorationAt s = true := by
  have inside : s.val - start < count := by omega
  have value := List.all_eq_true.mp accepted (s.val - start) (List.mem_range.mpr inside)
  have address : start + (s.val - start) = s.val := Nat.add_sub_of_le lower
  simpa only [address, dite_eq_left s.isLt, Fin.eta] using value

end DiskCovering.N29.Lower.Candidate.FlowRoot.Colex
