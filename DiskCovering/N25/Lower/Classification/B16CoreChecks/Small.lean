module

public import DiskCovering.N25.Lower.Classification.B16CoreData

@[expose] public section

/-! Small actual gates and parametric shard assembly. -/
namespace DiskCovering.N25.Lower.Classification.B16CoreChecks
open DiskCovering.N25.Lower.Classification.B16CoreModel DiskCovering.N25.Lower.Classification.B16CoreData

theorem actual_shape : checkShape actual = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem degree0 : checkDegree actual 0 = true := by decide +kernel

theorem assemble (cert : Certificate) (hs : checkShape cert = true)
    (h0 : checkDegree cert 0 = true) (h1 : checkDegree cert 1 = true)
    (h2 : checkDegree cert 2 = true) (h3 : checkDegree cert 3 = true)
    (h4 : checkDegree cert 4 = true) : check cert = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨hs, ?_⟩
  change (checkDegree cert 0 && (checkDegree cert 1 &&
    (checkDegree cert 2 && (checkDegree cert 3 &&
    (checkDegree cert 4 && true))))) = true
  rw [h0,h1,h2,h3,h4]
  rfl
end DiskCovering.N25.Lower.Classification.B16CoreChecks
