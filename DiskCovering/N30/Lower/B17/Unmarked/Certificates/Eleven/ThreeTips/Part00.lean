module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block000
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block001
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block002
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block003
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block004
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block005
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block006
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block007
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block008
meta import DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block000
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block001
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block002
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block003
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block004
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block005
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block006
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block007
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Block008

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTipsPart00
def rows := [DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTips0.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTips1.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTips2.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTips3.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTips4.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTips5.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTips6.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTips7.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTips8.rows].flatten
attribute [irreducible] rows

set_option maxRecDepth 200000 in
theorem verified : rows.all (DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows.check)=true:=by native_decide

end DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTipsPart00
