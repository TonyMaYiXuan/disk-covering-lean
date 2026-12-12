module

public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.BoxCheck
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Block000
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Block001
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Block002
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Block003
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Block004
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Block005
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.BoxCheck
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Block000
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Block001
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Block002
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Block003
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Block004
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Block005

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Zero10ThreeBareBoxesPart00
def rows := [DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Zero10ThreeBareBoxes0.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Zero10ThreeBareBoxes1.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Zero10ThreeBareBoxes2.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Zero10ThreeBareBoxes3.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Zero10ThreeBareBoxes4.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Zero10ThreeBareBoxes5.rows].flatten

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem verified : rows.all ThreeSingleBoxes.BoxCheck.certifiedFast = true := by native_decide

end DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Zero10ThreeBareBoxesPart00
