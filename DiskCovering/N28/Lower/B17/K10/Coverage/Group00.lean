module

public import DiskCovering.N28.Lower.B17.K10.Coverage
meta import DiskCovering.N28.Lower.B17.K10.Coverage

@[expose] public section
namespace DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block000
open DiskCovering.N28.Lower.B17.K10.TenCoverage (checked)
def words := (Shell.TenShell.Census.residual.drop 0).take 24
theorem complete : words.all checked=true := by native_decide
end DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block000

namespace DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block001
open DiskCovering.N28.Lower.B17.K10.TenCoverage (checked)
def words := (Shell.TenShell.Census.residual.drop 24).take 24
theorem complete : words.all checked=true := by native_decide
end DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block001

namespace DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block002
open DiskCovering.N28.Lower.B17.K10.TenCoverage (checked)
def words := (Shell.TenShell.Census.residual.drop 48).take 24
theorem complete : words.all checked=true := by native_decide
end DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block002
