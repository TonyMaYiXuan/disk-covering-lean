module

public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin
public import DiskCovering.N11.Lower.Residual.Compressed.Data
meta import DiskCovering.N11.Lower.Residual.Compressed.Data

@[expose] public section

/-! Compile the original 55-by-55 wheel factors with direct vector cases.
No coefficients, SOS terms, or original finite checks are replaced. -/
namespace DiskCovering.N11.ResidualCompressedRuntime11
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wheelPolynomial : ResidualCompressed11.PolynomialCertificate 10 :=
  compiledBody% ResidualCompressedData11.wheelPolynomial

@[csimp] theorem wheelPolynomial_eq :
    ResidualCompressedData11.wheelPolynomial = wheelPolynomial := rfl

def actual : ResidualCompressed11.Certificate :=
  compiledBody% ResidualCompressedData11.actual

@[csimp] theorem actual_eq : ResidualCompressedData11.actual = actual := rfl

end DiskCovering.N11.ResidualCompressedRuntime11
