module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroCapBlocks
public import DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block016
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block017
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block018
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block019
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block020
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block021
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block022
meta import DiskCovering.N30.Lower.B17.Unmarked.ZeroCapBlocks
meta import DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block016
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block017
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block018
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block019
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block020
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block021
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Block022

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Zero10ThreeCapFeesPart02
def rows := [DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Zero10ThreeCapFees16.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Zero10ThreeCapFees17.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Zero10ThreeCapFees18.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Zero10ThreeCapFees19.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Zero10ThreeCapFees20.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Zero10ThreeCapFees21.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Zero10ThreeCapFees22.rows].flatten
attribute [irreducible] rows

set_option maxRecDepth 200000 in
theorem verified : rows.all (fun r=>decide (DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.chartOK 10 r) && DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.check 10 r)=true:=by native_decide

end DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Zero10ThreeCapFeesPart02
