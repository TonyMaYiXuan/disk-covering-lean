module

public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.BoxCheck
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Block012
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Block013
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Block014
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Block015
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Block016
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.BoxCheck
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Block012
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Block013
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Block014
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Block015
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Block016

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Zero10ThreeSingleBoxesPart02
def rows := [DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Zero10ThreeSingleBoxes12.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Zero10ThreeSingleBoxes13.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Zero10ThreeSingleBoxes14.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Zero10ThreeSingleBoxes15.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Zero10ThreeSingleBoxes16.rows].flatten

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem verified : rows.all BoxCheck.certifiedFast = true := by native_decide

end DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Zero10ThreeSingleBoxesPart02
