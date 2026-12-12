module

public import DiskCovering.N21.Lower.Candidate.CenterStationarityBlocks

@[expose] public section

namespace DiskCovering.N21.Lower.Candidate.CenterStationarityCertificate

/-- Assemble independently checked blocks without recomputing them. -/
theorem check_of_blocks
    (h0 : blockCheck 0 = true) (h1 : blockCheck 1 = true)
    (h2 : blockCheck 2 = true) (h3 : blockCheck 3 = true)
    (h4 : blockCheck 4 = true) : check = true := by
  rw [← blocks_eq_check]
  apply List.all_eq_true.mpr
  intro i _
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

end DiskCovering.N21.Lower.Candidate.CenterStationarityCertificate
