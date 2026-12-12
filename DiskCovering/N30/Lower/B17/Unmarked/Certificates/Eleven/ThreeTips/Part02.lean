module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block018
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block019
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block020
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block021
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block022
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block023
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block024
meta import DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block018
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block019
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block020
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block021
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block022
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block023
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block024

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTipsPart02
def rows := [DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTips18.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTips19.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTips20.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTips21.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTips22.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTips23.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTips24.rows].flatten
attribute [irreducible] rows

set_option maxRecDepth 200000 in
theorem verified : rows.all (DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows.check)=true:=by native_decide

end DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTipsPart02
