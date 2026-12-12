module

public import DiskCovering.N28.Lower.B17.K10.Coverage
meta import DiskCovering.N28.Lower.B17.K10.Coverage

@[expose] public section
namespace DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block021
open DiskCovering.N28.Lower.B17.K10.TenCoverage (checked)
def words := (Shell.TenShell.Census.residual.drop 504).take 24
theorem complete : words.all checked=true := by native_decide
end DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block021

namespace DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block022
open DiskCovering.N28.Lower.B17.K10.TenCoverage (checked)
def words := (Shell.TenShell.Census.residual.drop 528).take 24
theorem complete : words.all checked=true := by native_decide
end DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block022

namespace DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block023
open DiskCovering.N28.Lower.B17.K10.TenCoverage (checked)
def words := (Shell.TenShell.Census.residual.drop 552).take 24
theorem complete : words.all checked=true := by native_decide
end DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block023
