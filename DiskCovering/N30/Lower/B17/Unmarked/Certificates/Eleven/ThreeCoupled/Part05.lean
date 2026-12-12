module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroCapBlocks
public import DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch02.Block050
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch02.Block051
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch02.Block052
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch02.Block053
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch02.Block054
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch02.Block055
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch02.Block056
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch02.Block057
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch02.Block058
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch02.Block059
meta import DiskCovering.N30.Lower.B17.Unmarked.ZeroCapBlocks
meta import DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch02.Block050
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch02.Block051
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch02.Block052
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch02.Block053
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch02.Block054
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch02.Block055
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch02.Block056
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch02.Block057
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch02.Block058
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch02.Block059

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Zero11ThreeCoupledPart05
def rows := [Batch02.Zero11ThreeCoupled50.rows,Batch02.Zero11ThreeCoupled51.rows,Batch02.Zero11ThreeCoupled52.rows,Batch02.Zero11ThreeCoupled53.rows,Batch02.Zero11ThreeCoupled54.rows,Batch02.Zero11ThreeCoupled55.rows,Batch02.Zero11ThreeCoupled56.rows,Batch02.Zero11ThreeCoupled57.rows,Batch02.Zero11ThreeCoupled58.rows,Batch02.Zero11ThreeCoupled59.rows].flatten
attribute [irreducible] rows

set_option maxRecDepth 200000 in
theorem verified : rows.all (fun r=>decide (DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.chartOK 11 r) && DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.check 11 r)=true:=by native_decide

end DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Zero11ThreeCoupledPart05
