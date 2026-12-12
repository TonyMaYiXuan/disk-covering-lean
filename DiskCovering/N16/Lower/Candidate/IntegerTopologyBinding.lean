module

public import DiskCovering.N16.Lower.Classification.Input
public import DiskCovering.N16.Lower.Candidate.Input
public import DiskCovering.N16.Lower.Candidate.IntegerTopologyInput

@[expose] public section

namespace DiskCovering.N16.Lower.Candidate


namespace IntegerTopologyBinding

theorem topology_binding :
    (∀ i, DiskCovering.N16.Lower.Candidate.IntegerTopologyInput.centerOrder i =
      DiskCovering.N16.Lower.Candidate.Input.centerOrder i) ∧
    (∀ i, DiskCovering.N16.Lower.Candidate.IntegerTopologyInput.activeFaces i =
      DiskCovering.N16.Lower.Candidate.Input.activeFaces i) ∧
    (∀ e, DiskCovering.N16.Lower.Candidate.IntegerTopologyInput.edges e = DiskCovering.N16.Lower.Candidate.Input.edges e) ∧
    DiskCovering.N16.Lower.Candidate.IntegerTopologyInput.caseBoundary =
      Classification.Input.caseBoundary Classification.Input.candidateCase ∧
    DiskCovering.N16.Lower.Candidate.IntegerTopologyInput.caseFaces =
      Classification.Input.caseFaces Classification.Input.candidateCase := by
  decide +kernel


end IntegerTopologyBinding
end DiskCovering.N16.Lower.Candidate
