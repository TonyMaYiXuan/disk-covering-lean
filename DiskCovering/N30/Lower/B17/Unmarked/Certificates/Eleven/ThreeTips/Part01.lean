module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block009
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block010
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block011
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block012
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block013
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block014
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block015
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block016
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block017
meta import DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block009
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block010
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block011
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block012
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block013
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block014
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block015
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block016
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block017

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTipsPart01
def rows := [DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTips9.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTips10.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTips11.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTips12.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTips13.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTips14.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTips15.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTips16.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTips17.rows].flatten
attribute [irreducible] rows

set_option maxRecDepth 200000 in
theorem verified : rows.all (DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows.check)=true:=by native_decide

end DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTipsPart01
