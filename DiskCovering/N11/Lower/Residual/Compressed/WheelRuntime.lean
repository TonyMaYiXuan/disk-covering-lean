module

public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin
public import DiskCovering.N11.Lower.Residual.Compressed.Data
meta import DiskCovering.N11.Lower.Residual.Compressed.Data

@[expose] public section

/-! Compile the original 55-by-55 wheel factors with direct vector cases.
No coefficients, SOS terms, or original finite checks are replaced. -/
namespace DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressedRuntime11
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wheelPolynomial : DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11.PolynomialCertificate 10 :=
  compiledBody% DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressedData11.wheelPolynomial

@[csimp] theorem wheelPolynomial_eq :
    DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressedData11.wheelPolynomial = wheelPolynomial := rfl

def actual : DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11.Certificate :=
  compiledBody% DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressedData11.actual

@[csimp] theorem actual_eq : DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressedData11.actual = actual := rfl

end DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressedRuntime11
