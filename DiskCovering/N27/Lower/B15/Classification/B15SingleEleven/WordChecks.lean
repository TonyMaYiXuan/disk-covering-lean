module

public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Data
meta import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Data
public import DiskCovering.Exact.Certificate.FiniteRangeCheck
import DiskCovering.N27.Lower.B15.Classification.B15SingleWordChecks
meta import DiskCovering.N27.Lower.B15.Classification.B15SingleWordChecks

@[expose] public section

namespace DiskCovering.N27.Classification.B15SingleEleven

@[no_expose] def checkWordRange (first width : Nat) : Bool :=
  B15SingleWordChecks.checkOn (by decide) actual B15ElevenSupportData.targets
    B15OneDeepData.Eleven.actual first width

theorem checkWordRange_eq (first width : Nat) :
    checkWordRange first width = FiniteRangeCheck.check atWord first width := by
  rw [checkWordRange, B15SingleWordChecks.checkOn_eq]
  apply congrArg (fun f => FiniteRangeCheck.check f first width)
  funext i
  simp only [atWord, OrderedSupportCatalogue.Table.word, B15ElevenSupportData.targets_binding,
    B15OneDeepData.Eleven.clauses, B15OneDeepData.Eleven.domains]

end DiskCovering.N27.Classification.B15SingleEleven
