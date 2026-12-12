module

public import DiskCovering.N20.Lower.Residual.ActualInput
public import DiskCovering.Exact.Certificate.IndexedListBlocks

@[expose] public section

namespace DiskCovering.N20.Lower.Residual.Forest.ActualForest

def rows : Array RawRecord := DiskCovering.N20.Lower.Residual.Forest.ActualInput.noncandidate

theorem excludes (index : Nat) (row : RawRecord) (hrow : rows[index]? = some row) :
    RowExcluded row := by
  have hm := Array.mem_of_getElem? hrow
  have hs : ∃ b ∈ DiskCovering.N20.Lower.Residual.Forest.ActualInput.sourceBlocks, row ∈ b.2.block.rows := by
    simpa [rows, DiskCovering.N20.Lower.Residual.Forest.ActualInput.noncandidate, List.mem_flatMap] using hm
  obtain ⟨b, _, h⟩ := hs
  exact b.2.checked row h

private def angleAccepted (row : RawRecord) : Bool :=
  Classification.AngularDomain.rowCheckAt (row.boundary - 1) row

/-- Concatenate the original ordered blocks with their checked angle derivations. -/
private def angularRows (bs : List ((n : Nat) × SourceBlock n)) :
    {rs : List RawRecord // rs.all angleAccepted = true} :=
  Exact.Certificate.IndexedBlocks.flattenCheckedLists angleAccepted (bs.map fun b =>
    ⟨b.2.block.rows, List.all_eq_true.mpr b.2.angular⟩)

private theorem angularRows_eq (bs : List ((n : Nat) × SourceBlock n)) :
    (angularRows bs).val = bs.flatMap (fun b => b.2.block.rows) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => exact congrArg (fun tail => b.2.block.rows ++ tail) ih

theorem angular_checked (index : Nat) (row : RawRecord) (hrow : rows[index]? = some row) :
    Classification.AngularDomain.rowCheckAt (row.boundary - 1) row = true := by
  have hm := Array.mem_of_getElem? hrow
  have hmem : row ∈ (angularRows DiskCovering.N20.Lower.Residual.Forest.ActualInput.sourceBlocks).val := by
    rw [angularRows_eq]
    simpa [rows, DiskCovering.N20.Lower.Residual.Forest.ActualInput.noncandidate] using hm
  exact List.all_eq_true.mp (angularRows DiskCovering.N20.Lower.Residual.Forest.ActualInput.sourceBlocks).property row hmem

end DiskCovering.N20.Lower.Residual.Forest.ActualForest
