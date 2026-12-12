module

public import DiskCovering.N30.Lower.B18.K10.ShellGeometry.Bands
meta import DiskCovering.N30.Lower.B18.K10.ShellGeometry.Bands

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellBook

set_option maxRecDepth 200000 in
/-- Every radius cell of the two actual owners is covered in each receiving
shell band. The directed ordinary and cut prices share this interval kernel. -/
theorem all (cut : Bool) (j : DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellBands.Band) : DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellBands.Book cut j:=by
  revert cut j; native_decide

end DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellBook
