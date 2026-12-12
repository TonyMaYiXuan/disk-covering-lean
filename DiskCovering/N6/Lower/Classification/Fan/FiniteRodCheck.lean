module

public import DiskCovering.N6.Lower.Classification.Fan.FiniteCertificateData
meta import DiskCovering.N6.Lower.Classification.Fan.FiniteCertificateData

@[expose] public section
namespace DiskCovering.N6.Lower.Classification.Fan.FiniteCertificate

theorem rodGate_actual : rodGate = true := by
  native_decide

theorem cached_rod_all (t : Tuple) : rodCheck t = true :=
  rodGate_sound rodGate_actual t

end DiskCovering.N6.Lower.Classification.Fan.FiniteCertificate
