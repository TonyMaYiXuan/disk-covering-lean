module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroCapBlocks
public import DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block000
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block001
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block002
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block003
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block004
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block005
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block006
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block007
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block008
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block009
meta import DiskCovering.N30.Lower.B17.Unmarked.ZeroCapBlocks
meta import DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block000
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block001
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block002
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block003
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block004
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block005
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block006
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block007
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block008
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block009

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Zero11ThreeCoupledPart00
def rows := [Batch00.Zero11ThreeCoupled0.rows,Batch00.Zero11ThreeCoupled1.rows,Batch00.Zero11ThreeCoupled2.rows,Batch00.Zero11ThreeCoupled3.rows,Batch00.Zero11ThreeCoupled4.rows,Batch00.Zero11ThreeCoupled5.rows,Batch00.Zero11ThreeCoupled6.rows,Batch00.Zero11ThreeCoupled7.rows,Batch00.Zero11ThreeCoupled8.rows,Batch00.Zero11ThreeCoupled9.rows].flatten
attribute [irreducible] rows

set_option maxRecDepth 200000 in
theorem verified : rows.all (fun r=>decide (DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.chartOK 11 r) && DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.check 11 r)=true:=by native_decide

end DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Zero11ThreeCoupledPart00
