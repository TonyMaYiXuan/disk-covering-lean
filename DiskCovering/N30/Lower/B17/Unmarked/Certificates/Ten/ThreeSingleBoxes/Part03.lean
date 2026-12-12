module

public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.BoxCheck
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Block017
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Block018
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Block019
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Block020
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Block021
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.BoxCheck
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Block017
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Block018
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Block019
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Block020
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Block021

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Zero10ThreeSingleBoxesPart03
def rows := [DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Zero10ThreeSingleBoxes17.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Zero10ThreeSingleBoxes18.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Zero10ThreeSingleBoxes19.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Zero10ThreeSingleBoxes20.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Zero10ThreeSingleBoxes21.rows].flatten

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem verified : rows.all BoxCheck.certifiedFast = true := by native_decide

end DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Zero10ThreeSingleBoxesPart03
