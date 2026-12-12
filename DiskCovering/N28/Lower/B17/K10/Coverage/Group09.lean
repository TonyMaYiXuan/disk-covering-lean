module

public import DiskCovering.N28.Lower.B17.K10.Coverage
meta import DiskCovering.N28.Lower.B17.K10.Coverage

@[expose] public section
namespace DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block027
open DiskCovering.N28.Lower.B17.K10.TenCoverage (checked)
def words := (Shell.TenShell.Census.residual.drop 648).take 24
theorem complete : words.all checked=true := by native_decide
end DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block027

namespace DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block028
open DiskCovering.N28.Lower.B17.K10.TenCoverage (checked)
def words := (Shell.TenShell.Census.residual.drop 672).take 24
theorem complete : words.all checked=true := by native_decide
end DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block028

namespace DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block029
open DiskCovering.N28.Lower.B17.K10.TenCoverage (checked)
def words := (Shell.TenShell.Census.residual.drop 696).take 24
theorem complete : words.all checked=true := by native_decide
end DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block029
