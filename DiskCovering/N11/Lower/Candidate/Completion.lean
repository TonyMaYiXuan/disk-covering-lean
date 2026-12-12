module

public import DiskCovering.N11.Root.Facts
public import DiskCovering.N11.Lower.Candidate.SixthEntry
public import DiskCovering.N11.Lower.Candidate.ActualInputGates
public import DiskCovering.N11.Lower.Candidate.ActualRawBindingGate
public import DiskCovering.N11.Lower.Candidate.ActualModeLowerGate
public import DiskCovering.N11.Lower.Candidate.ActualGramGate
public import DiskCovering.N11.Lower.Candidate.ActualRodGate

@[expose] public section

/-!
The candidate task's actual-input endpoint. The root is an explicit argument;
the fixed response and c = 1/6, κ = 2 sixth certificate are checked here.
-/

namespace DiskCovering.N11.Lower.Candidate.ProofTasks

theorem actualSixth11_check :
    DiskCovering.N11.Lower.Candidate.CandidateSixthSchema11.checkSixth11 DiskCovering.N11.Lower.Candidate.CandidateSixthData11.actual = true := by
  simp [DiskCovering.N11.Lower.Candidate.CandidateSixthSchema11.checkSixth11,
    actualParameters11_check, actualRawBinding11_check, actualTrig11_check,
    actualPhase11_check, actualModeLowers11_check, actualGrams11_check,
    actualRods11_check]

theorem candidateGoal : Root.RootFacts11.RootFacts → DiskCovering.N11.Lower.Candidate.CandidateLowerGoal := by
  intro root
  exact DiskCovering.N11.Lower.Candidate.CandidateSixthEntry11.candidate_lower_of_fixed_checks
    root.w root.θstar root.zstar root.contracts
    actualResponse11_check actualSixth11_check


end DiskCovering.N11.Lower.Candidate.ProofTasks
