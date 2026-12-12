module

public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.BoxCheck
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Block006
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Block007
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Block008
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Block009
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Block010
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Block011
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.BoxCheck
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Block006
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Block007
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Block008
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Block009
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Block010
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Block011

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Zero10ThreeBareBoxesPart01
def rows := [DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Zero10ThreeBareBoxes6.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Zero10ThreeBareBoxes7.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Zero10ThreeBareBoxes8.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Zero10ThreeBareBoxes9.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Zero10ThreeBareBoxes10.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Zero10ThreeBareBoxes11.rows].flatten

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem verified : rows.all ThreeSingleBoxes.BoxCheck.certifiedFast = true := by native_decide

end DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Zero10ThreeBareBoxesPart01
