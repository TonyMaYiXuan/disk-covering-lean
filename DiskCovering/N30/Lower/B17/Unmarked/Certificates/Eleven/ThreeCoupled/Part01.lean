module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroCapBlocks
public import DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block010
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block011
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block012
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block013
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block014
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block015
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block016
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block017
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block018
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block019
meta import DiskCovering.N30.Lower.B17.Unmarked.ZeroCapBlocks
meta import DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block010
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block011
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block012
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block013
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block014
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block015
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block016
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block017
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block018
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block019

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Zero11ThreeCoupledPart01
def rows := [Batch00.Zero11ThreeCoupled10.rows,Batch00.Zero11ThreeCoupled11.rows,Batch00.Zero11ThreeCoupled12.rows,Batch00.Zero11ThreeCoupled13.rows,Batch00.Zero11ThreeCoupled14.rows,Batch00.Zero11ThreeCoupled15.rows,Batch00.Zero11ThreeCoupled16.rows,Batch00.Zero11ThreeCoupled17.rows,Batch00.Zero11ThreeCoupled18.rows,Batch00.Zero11ThreeCoupled19.rows].flatten
attribute [irreducible] rows

set_option maxRecDepth 200000 in
theorem verified : rows.all (fun r=>decide (DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.chartOK 11 r) && DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.check 11 r)=true:=by native_decide

end DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Zero11ThreeCoupledPart01
