module

public import DiskCovering.N11.Lower.Classification.CensusExitSparseRuntime
public import DiskCovering.N11.Lower.Classification.CensusExitEnumerationSplit
public import DiskCovering.N11.Lower.Classification.CensusExitGate92.Branch00
public import DiskCovering.N11.Lower.Classification.CensusExitGate92.Branch01
public import DiskCovering.N11.Lower.Classification.CensusExitGate92.Branch02
public import DiskCovering.N11.Lower.Classification.CensusExitGate92.Branch03
public import DiskCovering.N11.Lower.Classification.CensusExitGate92.Branch04
public import DiskCovering.N11.Lower.Classification.CensusExitGate92.Branch05
public import DiskCovering.N11.Lower.Classification.CensusExitGate92.Branch06
public import DiskCovering.N11.Lower.Classification.CensusExitGate92.Branch07
public import DiskCovering.N11.Lower.Classification.CensusExitGate92.Branch08

@[expose] public section

namespace DiskCovering.N11.Lower.Classification.ProofTasks
open DiskCovering.N11.Lower.Classification.CensusExitGate92.ProofTasks

open DiskCovering.N11.Lower.Classification.Frontier11 Frontier.Frontier11

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem enumeration92Fast_true :
    searchFuelFast acceptMaskFast92 11 (initialState 9) = true := by
  have h0 : enumeration92BranchCheck 0 = true := by
    simpa only [enumeration92BranchCheck, searchFuelSparse_eq,
      searchFuelBytes_eq, advanceFast_eq] using enumeration92Branch00_11
  apply enumeration92Fast_of_branches
  intro f hf
  interval_cases f <;> simp_all [enumeration92Branch01_11,
    enumeration92Branch02_11, enumeration92Branch03_11,
    enumeration92Branch04_11, enumeration92Branch05_11,
    enumeration92Branch06_11, enumeration92Branch07_11,
    enumeration92Branch08_11]

end DiskCovering.N11.Lower.Classification.ProofTasks
