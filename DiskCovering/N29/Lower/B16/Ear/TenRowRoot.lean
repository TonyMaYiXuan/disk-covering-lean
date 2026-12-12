module

public import DiskCovering.N29.Lower.B16.Ear.TenRowFirst
meta import DiskCovering.N29.Lower.B16.Ear.TenRowFirst

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply

def selected (tri : Bool) := (rows tri).all (fun r=> !passes r || decide (r∈remainder))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
theorem all_paths : selected false=true := by native_decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
theorem all_triangles : selected true=true := by native_decide

theorem retained (r : Row) (inRow : r∈rows r.closed) (survives : passes r=true) : r∈remainder := by
  have bank : selected r.closed = true := by
    cases r.closed
    · exact all_paths
    · exact all_triangles
  unfold selected at bank
  have ok : (!passes r || decide (r ∈ remainder)) = true := List.all_eq_true.mp bank r inRow
  rw [survives, Bool.not_true, Bool.false_or] at ok
  exact of_decide_eq_true ok

end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply
