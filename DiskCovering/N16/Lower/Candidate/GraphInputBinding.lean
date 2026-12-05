module

public import DiskCovering.N16.Lower.Candidate.Input
public import DiskCovering.N16.Lower.Classification.RodTable
public import DiskCovering.N16.Lower.Classification.Input

@[expose] public section

namespace DiskCovering.N16.Candidate.Input

open DiskCovering.N16.Classification

/-- The indexed 78-rod certificate uses exactly the shared table order. -/
theorem full_graph_binding :
    (List.ofFn fullEdges).map (fun e => (e.1.val, e.2.val)) = auxiliary 12 fullFaces := by
  decide +kernel

theorem candidate_census_binding :
    Classification.Input.caseBoundary Classification.Input.candidateCase = 12 ∧
      Classification.Input.caseFaces Classification.Input.candidateCase = fullFaces := by
  decide +kernel

end DiskCovering.N16.Candidate.Input
