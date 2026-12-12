module

public import DiskCovering.N28.Lower.B17.K10.Coverage
meta import DiskCovering.N28.Lower.B17.K10.Coverage

@[expose] public section
namespace DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block024
open DiskCovering.N28.Lower.B17.K10.TenCoverage (checked)
def words := (Shell.TenShell.Census.residual.drop 576).take 24
theorem complete : words.all checked=true := by native_decide
end DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block024

namespace DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block025
open DiskCovering.N28.Lower.B17.K10.TenCoverage (checked)
def words := (Shell.TenShell.Census.residual.drop 600).take 24
theorem complete : words.all checked=true := by native_decide
end DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block025

namespace DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block026
open DiskCovering.N28.Lower.B17.K10.TenCoverage (checked)
def words := (Shell.TenShell.Census.residual.drop 624).take 24
theorem complete : words.all checked=true := by native_decide
end DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block026
