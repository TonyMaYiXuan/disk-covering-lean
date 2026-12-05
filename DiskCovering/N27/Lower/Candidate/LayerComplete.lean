module

public import DiskCovering.N27.Lower.B15.Classification.B15Complete
public import DiskCovering.N27.Lower.ClassifiedLower

@[expose] public section

/-! All six actual candidate parents use the one complete B15 nine-shell
classification, including every permitted deep/attachment count. -/
namespace DiskCovering.N27.Candidate
open Classification ClassifiedLower

theorem candidate_layer_complete : CandidateLayerGoal radius := by
  intro p hp C hC
  have hcounts : p.owners=15 ∧ p.shell=9 := (Finset.mem_filter.mp hp).2
  apply b15_nine_excluded C
  · exact (congrArg ParentDomain.owners hC).trans hcounts.1
  · exact (congrArg ParentDomain.shell hC).trans hcounts.2

end DiskCovering.N27.Candidate
