module

public import DiskCovering.Certificate.Matrix.HarmonicReplay
public import DiskCovering.N25.Lower.B15.DoubleFan.PhaseData
meta import DiskCovering.N25.Lower.B15.DoubleFan.PhaseData

@[expose] public section

namespace DiskCovering.N25.B15.DoubleFan.Block001

theorem actual_check : (canonicalCheck) ((1 : Fin 12)) = true := by
  native_decide

end DiskCovering.N25.B15.DoubleFan.Block001
