module

public import DiskCovering.N29.Lower.B16.OuterTenBook
meta import DiskCovering.N29.Lower.B16.OuterTenBook
import DiskCovering.N29.Lower.B16.OuterTenChecks.Block000
import DiskCovering.N29.Lower.B16.OuterTenChecks.Block001
import DiskCovering.N29.Lower.B16.OuterTenChecks.Block002
import DiskCovering.N29.Lower.B16.OuterTenChecks.Block003
import DiskCovering.N29.Lower.B16.OuterTenChecks.Block004
import DiskCovering.N29.Lower.B16.OuterTenChecks.Block005
import DiskCovering.N29.Lower.B16.OuterTenChecks.Block006
import DiskCovering.N29.Lower.B16.OuterTenChecks.Block007
import DiskCovering.N29.Lower.B16.OuterTenChecks.Block008
import DiskCovering.N29.Lower.B16.OuterTenChecks.Block009
import DiskCovering.N29.Lower.B16.OuterTenChecks.Block010
import DiskCovering.N29.Lower.B16.OuterTenChecks.Block011
import DiskCovering.N29.Lower.B16.OuterTenChecks.Block012

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten
open OuterTenChecks.Classification.SixteenRingCore.Outer.Book.Ten (checkedBlock000 checkedBlock001 checkedBlock002 checkedBlock003 checkedBlock004 checkedBlock005 checkedBlock006 checkedBlock007 checkedBlock008 checkedBlock009 checkedBlock010 checkedBlock011 checkedBlock012)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem all_rows : ∀ i:Id,checked input (getWord i) i.val=true := by
  apply rows_of_slices (b := 13) (fun i : Id => checked input (getWord i) i.val) (by decide)
  intro block
  fin_cases block
  · exact checkedBlock000
  · exact checkedBlock001
  · exact checkedBlock002
  · exact checkedBlock003
  · exact checkedBlock004
  · exact checkedBlock005
  · exact checkedBlock006
  · exact checkedBlock007
  · exact checkedBlock008
  · exact checkedBlock009
  · exact checkedBlock010
  · exact checkedBlock011
  · exact checkedBlock012
end DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten
