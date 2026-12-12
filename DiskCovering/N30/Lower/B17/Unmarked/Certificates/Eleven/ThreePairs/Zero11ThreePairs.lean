module

public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreePairs.Block000
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreePairs.Block001
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreePairs.Block002
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreePairs.Block003
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreePairs.Block004
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreePairs.Block005
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreePairs.Block006
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreePairs.Block007
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreePairs.Block008
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreePairs.Block009
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreePairs.Block010

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal
meta import DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreePairs.Block000
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreePairs.Block001
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreePairs.Block002
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreePairs.Block003
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreePairs.Block004
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreePairs.Block005
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreePairs.Block006
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreePairs.Block007
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreePairs.Block008
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreePairs.Block009
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreePairs.Block010

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreePairs.Zero11ThreePairs
open DiskCovering.Geometry.Basic (length)
def rows := [DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreePairs.Zero11ThreePairs0.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreePairs.Zero11ThreePairs1.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreePairs.Zero11ThreePairs2.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreePairs.Zero11ThreePairs3.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreePairs.Zero11ThreePairs4.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreePairs.Zero11ThreePairs5.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreePairs.Zero11ThreePairs6.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreePairs.Zero11ThreePairs7.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreePairs.Zero11ThreePairs8.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreePairs.Zero11ThreePairs9.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreePairs.Zero11ThreePairs10.rows].flatten
attribute [irreducible] rows

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem verified : rows.length=2092 ∧ rows.all (fun r=>decide (DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.chartOK 11 r) && DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.check 11 r)=true:=by native_decide

end DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreePairs.Zero11ThreePairs
