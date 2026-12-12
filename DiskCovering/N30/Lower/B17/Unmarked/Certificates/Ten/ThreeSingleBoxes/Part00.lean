module

public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.BoxCheck
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Block000
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Block001
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Block002
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Block003
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Block004
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Block005
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.BoxCheck
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Block000
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Block001
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Block002
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Block003
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Block004
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Block005

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Zero10ThreeSingleBoxesPart00
def rows := [DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Zero10ThreeSingleBoxes0.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Zero10ThreeSingleBoxes1.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Zero10ThreeSingleBoxes2.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Zero10ThreeSingleBoxes3.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Zero10ThreeSingleBoxes4.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Zero10ThreeSingleBoxes5.rows].flatten

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem verified : rows.all BoxCheck.certifiedFast = true := by native_decide

end DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Zero10ThreeSingleBoxesPart00
