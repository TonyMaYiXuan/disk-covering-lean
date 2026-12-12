module

public import DiskCovering.N6.Lower.Classification.Fan.FiniteCertificateData
meta import DiskCovering.N6.Lower.Classification.Fan.FiniteCertificateData

@[expose] public section
namespace DiskCovering.N6.Lower.Classification.Fan.FiniteCertificate

theorem matrixGate_actual : matrixGate = true := by
  native_decide

theorem cached_matrix_all (t : Tuple) : matrixCheck t = true :=
  matrixGate_sound matrixGate_actual t

end DiskCovering.N6.Lower.Classification.Fan.FiniteCertificate
