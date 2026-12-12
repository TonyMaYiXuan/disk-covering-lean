module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroCapBlocks
public import DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch01.Block040
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch01.Block041
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch01.Block042
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch01.Block043
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch01.Block044
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch01.Block045
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch02.Block046
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch02.Block047
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch02.Block048
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch02.Block049
meta import DiskCovering.N30.Lower.B17.Unmarked.ZeroCapBlocks
meta import DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch01.Block040
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch01.Block041
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch01.Block042
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch01.Block043
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch01.Block044
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch01.Block045
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch02.Block046
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch02.Block047
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch02.Block048
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch02.Block049

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Zero11ThreeCoupledPart04
def rows := [Batch01.Zero11ThreeCoupled40.rows,Batch01.Zero11ThreeCoupled41.rows,Batch01.Zero11ThreeCoupled42.rows,Batch01.Zero11ThreeCoupled43.rows,Batch01.Zero11ThreeCoupled44.rows,Batch01.Zero11ThreeCoupled45.rows,Batch02.Zero11ThreeCoupled46.rows,Batch02.Zero11ThreeCoupled47.rows,Batch02.Zero11ThreeCoupled48.rows,Batch02.Zero11ThreeCoupled49.rows].flatten
attribute [irreducible] rows

set_option maxRecDepth 200000 in
theorem verified : rows.all (fun r=>decide (DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.chartOK 11 r) && DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.check 11 r)=true:=by native_decide

end DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Zero11ThreeCoupledPart04
