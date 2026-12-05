module

public import DiskCovering.N27.Lower.B15.Classification.B15SingleMasks
public import DiskCovering.N27.Lower.B15.Classification.CompactB15OneDeepTables
public import DiskCovering.Exact.Certificate.FiniteRangeCheck
public import DiskCovering.Exact.Certificate.FiniteTable

@[expose] public section

namespace DiskCovering.N27.Classification.B15SingleWordChecks

/-- Share the decoded certificate tables for a contiguous range of original words. -/
@[noinline, no_expose] def checkOn {k q words : Nat} (hk : 0 < k)
    (columns : B15SingleColumns.Table) (targets : Array Nat)
    (rows : CompactB15OneDeepTables.Tables k q words) (first width : Nat) : Bool :=
  FiniteRangeCheck.check (fun i : Fin words =>
    let digits := Vector.ofFn (OrderedSupportCatalogue.decode (k := k) 3 targets[i.val]!)
    B15SingleMasks.wordGate hk columns digits.get rows.clauses (rows.domains i)) first width

theorem checkOn_eq {k q words : Nat} (hk : 0 < k)
    (columns : B15SingleColumns.Table) (targets : Array Nat)
    (rows : CompactB15OneDeepTables.Tables k q words) (first width : Nat) :
    checkOn hk columns targets rows first width =
      FiniteRangeCheck.check (fun i : Fin words =>
        B15SingleMasks.wordGate hk columns (OrderedSupportCatalogue.decode 3 targets[i.val]!)
          rows.clauses (rows.domains i)) first width := by
  unfold checkOn
  apply congrArg (fun f => FiniteRangeCheck.check f first width)
  funext i
  simp only [FiniteTable.vector_get_ofFn]

end DiskCovering.N27.Classification.B15SingleWordChecks
