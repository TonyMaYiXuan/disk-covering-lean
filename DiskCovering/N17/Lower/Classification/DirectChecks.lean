module

public import DiskCovering.N17.Lower.Classification.DirectInput
meta import DiskCovering.N17.Lower.Classification.DirectInput

@[expose] public section

/-! The actual 1,145-row gate and its original-candidate rod binding.

All geometry remains in the consumer modules.  In particular, this file
does not identify an arbitrary cover with a fan/ear parameter.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DiskCovering.N17.Lower.Classification.DirectCertificate
open Geometry.Basic (length)

theorem actual_checked : check actual = true := by
  native_decide

theorem actual_dispatch (p : Parameter) (hp : p ∈ domain) :
    ∃ row ∈ actual.rows, row.parameter = p ∧ rowCheck actual row = true :=
  check_sound actual_checked p hp

/-- The domain equality in `actual_checked`, rather than this count, is
the exhaustiveness argument. -/
theorem domain_count : domain.length = 1145 := by
  native_decide

theorem domain_nodup : domain.Nodup := by
  native_decide

theorem candidate_faces_checked : fullFaceCheck candidateFaces = true := by
  native_decide

/-- Every one of the candidate's 84 actual rods is accounted for, in both
directions.  The full root geometry and direct dispatch therefore use the
same 12 anchor, 17 site, and 20 face-witness nodes. -/
theorem candidate_rods_original :
    (rods candidateFaces).toFinset =
      ((List.finRange 84).map (fun e =>
        sortedEdge (Root.OriginalData.fullEdges e).1.val
          (Root.OriginalData.fullEdges e).2.val)).toFinset := by
  native_decide

end DiskCovering.N17.Lower.Classification.DirectCertificate
