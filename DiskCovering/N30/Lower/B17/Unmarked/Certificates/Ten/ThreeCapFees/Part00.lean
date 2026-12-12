module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroCapBlocks
public import DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block000
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block001
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block002
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block003
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block004
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block005
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block006
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block007
meta import DiskCovering.N30.Lower.B17.Unmarked.ZeroCapBlocks
meta import DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block000
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block001
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block002
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block003
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block004
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block005
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block006
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block007

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Zero10ThreeCapFeesPart00
def rows := [DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Zero10ThreeCapFees0.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Zero10ThreeCapFees1.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Zero10ThreeCapFees2.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Zero10ThreeCapFees3.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Zero10ThreeCapFees4.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Zero10ThreeCapFees5.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Zero10ThreeCapFees6.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Zero10ThreeCapFees7.rows].flatten
attribute [irreducible] rows

set_option maxRecDepth 200000 in
theorem verified : rows.all (fun r=>decide (DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.chartOK 10 r) && DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.check 10 r)=true:=by native_decide

end DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Zero10ThreeCapFeesPart00
