module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroCapBlocks
public import DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block020
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block021
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block022
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch01.Block023
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch01.Block024
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch01.Block025
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch01.Block026
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch01.Block027
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch01.Block028
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch01.Block029
meta import DiskCovering.N30.Lower.B17.Unmarked.ZeroCapBlocks
meta import DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block020
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block021
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch00.Block022
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch01.Block023
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch01.Block024
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch01.Block025
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch01.Block026
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch01.Block027
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch01.Block028
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Batch01.Block029

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Zero11ThreeCoupledPart02
def rows := [Batch00.Zero11ThreeCoupled20.rows,Batch00.Zero11ThreeCoupled21.rows,Batch00.Zero11ThreeCoupled22.rows,Batch01.Zero11ThreeCoupled23.rows,Batch01.Zero11ThreeCoupled24.rows,Batch01.Zero11ThreeCoupled25.rows,Batch01.Zero11ThreeCoupled26.rows,Batch01.Zero11ThreeCoupled27.rows,Batch01.Zero11ThreeCoupled28.rows,Batch01.Zero11ThreeCoupled29.rows].flatten
attribute [irreducible] rows

set_option maxRecDepth 200000 in
theorem verified : rows.all (fun r=>decide (DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.chartOK 11 r) && DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.check 11 r)=true:=by native_decide

end DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Zero11ThreeCoupledPart02
