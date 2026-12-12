module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroCapBlocks
public import DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block008
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block009
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block010
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block011
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block012
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block013
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block014
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block015
meta import DiskCovering.N30.Lower.B17.Unmarked.ZeroCapBlocks
meta import DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block008
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block009
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block010
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block011
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block012
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block013
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block014
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block015

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Zero10ThreeCapFeesPart01
def rows := [DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Zero10ThreeCapFees8.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Zero10ThreeCapFees9.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Zero10ThreeCapFees10.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Zero10ThreeCapFees11.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Zero10ThreeCapFees12.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Zero10ThreeCapFees13.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Zero10ThreeCapFees14.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Zero10ThreeCapFees15.rows].flatten
attribute [irreducible] rows

set_option maxRecDepth 200000 in
theorem verified : rows.all (fun r=>decide (DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.chartOK 10 r) && DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.check 10 r)=true:=by native_decide

end DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Zero10ThreeCapFeesPart01
