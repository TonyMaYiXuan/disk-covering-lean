module

public import DiskCovering.N20.Lower.Forest.CandidateData.Block000
public import DiskCovering.N20.Lower.Forest.CandidateData.Block001
public import DiskCovering.N20.Lower.Forest.CandidateData.Block002
public import DiskCovering.N20.Lower.Forest.CandidateData.Block003

@[expose] public section

namespace DiskCovering.N20.Forest.ActualInput

def candidateBlocks : List (IndexedBlocks.DecodedBlock decodeNodeBlock) := [
  CandidateData.Block000.checked,
  CandidateData.Block001.checked,
  CandidateData.Block002.checked,
  CandidateData.Block003.checked]

def candidate : Array RawRecord :=
  #[⟨13, #[(0,1,16), (0,12,15), (0,15,16), (1,2,16), (2,3,16), (3,4,17), (3,16,17), (4,5,17), (5,6,18), (5,17,18), (6,7,18), (7,8,19), (7,18,19), (8,9,19), (9,10,14), (9,14,19), (10,11,14), (11,12,15), (11,14,15), (13,14,15), (13,14,19), (13,15,16), (13,16,17), (13,17,18), (13,18,19)], 0, #[], (candidateBlocks.flatMap (fun b => b.rows)).toArray⟩]

theorem actual_candidate_count : candidate.size = 1 := rfl

attribute [irreducible] candidateBlocks candidate

end DiskCovering.N20.Forest.ActualInput
