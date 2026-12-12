module

public import DiskCovering.N28.Lower.B17.K10.Coverage
meta import DiskCovering.N28.Lower.B17.K10.Coverage

@[expose] public section
namespace DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block009
open DiskCovering.N28.Lower.B17.K10.TenCoverage (checked)
def words := (Shell.TenShell.Census.residual.drop 216).take 24
theorem complete : words.all checked=true := by native_decide
end DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block009

namespace DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block010
open DiskCovering.N28.Lower.B17.K10.TenCoverage (checked)
def words := (Shell.TenShell.Census.residual.drop 240).take 24
theorem complete : words.all checked=true := by native_decide
end DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block010

namespace DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block011
open DiskCovering.N28.Lower.B17.K10.TenCoverage (checked)
def words := (Shell.TenShell.Census.residual.drop 264).take 24
theorem complete : words.all checked=true := by native_decide
end DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block011
