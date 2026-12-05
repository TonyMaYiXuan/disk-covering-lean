module

public import DiskCovering.N16.Lower.Classification.Input
public import DiskCovering.N16.Lower.Candidate.Input
public import DiskCovering.N16.Lower.Candidate.IntegerTopologyInput

@[expose] public section

namespace DiskCovering.N16

open DiskCovering.N16.Classification
namespace Candidate.IntegerTopologyBinding

theorem topology_binding :
    (∀ i, Candidate.IntegerTopologyInput.centerOrder i =
      Candidate.Input.centerOrder i) ∧
    (∀ i, Candidate.IntegerTopologyInput.activeFaces i =
      Candidate.Input.activeFaces i) ∧
    (∀ e, Candidate.IntegerTopologyInput.edges e = Candidate.Input.edges e) ∧
    Candidate.IntegerTopologyInput.caseBoundary =
      Classification.Input.caseBoundary Classification.Input.candidateCase ∧
    Candidate.IntegerTopologyInput.caseFaces =
      Classification.Input.caseFaces Classification.Input.candidateCase := by
  decide +kernel


end Candidate.IntegerTopologyBinding
end DiskCovering.N16
