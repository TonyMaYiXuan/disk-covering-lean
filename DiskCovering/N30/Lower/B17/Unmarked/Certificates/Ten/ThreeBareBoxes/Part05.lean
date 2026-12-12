module

public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.BoxCheck
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Block030
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Block031
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Block032
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Block033
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Block034
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Block035
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.BoxCheck
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Block030
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Block031
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Block032
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Block033
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Block034
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Block035

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Zero10ThreeBareBoxesPart05
def rows := [DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Zero10ThreeBareBoxes30.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Zero10ThreeBareBoxes31.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Zero10ThreeBareBoxes32.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Zero10ThreeBareBoxes33.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Zero10ThreeBareBoxes34.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Zero10ThreeBareBoxes35.rows].flatten

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem verified : rows.all ThreeSingleBoxes.BoxCheck.certifiedFast = true := by native_decide

end DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Zero10ThreeBareBoxesPart05
