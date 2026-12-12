module

public import DiskCovering.N27.Lower.B15.Complete
public import DiskCovering.N27.Lower.Classification.ClassifiedLower

@[expose] public section

/-! All six actual candidate parents use the one complete B15 nine-shell
classification, including every permitted deep/attachment count. -/
namespace DiskCovering.N27.Lower.Candidate
open Root (radius)
open B15.Classification DiskCovering.N27.Lower.Classification DiskCovering.N27.Lower.Classification.ClassifiedLower

theorem candidate_layer_complete : CandidateLayerGoal radius := by
  intro p hp C hC
  have hcounts : p.owners=15 ∧ p.shell=9 := (Finset.mem_filter.mp hp).2
  apply b15_nine_excluded C
  · exact (congrArg Classification.ParentDomain.owners hC).trans hcounts.1
  · exact (congrArg Classification.ParentDomain.shell hC).trans hcounts.2

end DiskCovering.N27.Lower.Candidate
