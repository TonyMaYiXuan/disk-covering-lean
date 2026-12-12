module

public import DiskCovering.N29.Lower.Candidate.FlowChunks
meta import DiskCovering.N29.Lower.Candidate.FlowChunks

@[expose] public section

namespace DiskCovering.N29.Lower.Candidate.FlowRoot.Colex

/-- Evaluate the first 28 original ranks together so both subranges share
one initialization of the original coefficient tables. -/
theorem checked_prefix : chunk 0 28 = true := by native_decide

theorem checked_probe : chunk 0 7 = true :=
  chunk_subrange checked_prefix (by decide) (by decide)

/-- The first complementary block adds the colex ranks from 7 through 27,
the degree-six multisets that first use anchor 2. -/
theorem checked_first_anchor_extension : chunk 7 21 = true :=
  chunk_subrange checked_prefix (by decide) (by decide)

theorem probe_positive (k : Fin 7) :
    ((shiftedAt (DiskCovering.N29.Lower.Candidate.FlowBlock.blockIndex k)).map ((↑) : ℚ → ℝ)).PosDef := by
  apply Exact.Matrix.RationalLDL.check_sound
  rw [←first_seven k]
  exact check_of_chunk checked_probe ⟨k.val,by omega⟩ (Nat.zero_le _) k.isLt

end DiskCovering.N29.Lower.Candidate.FlowRoot.Colex
