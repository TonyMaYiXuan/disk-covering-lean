module

public import DiskCovering.N27.Lower.B16.Posterior.Active.Block107.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Active.Block107.Data
public import DiskCovering.N27.Lower.Posterior.Sound
meta import DiskCovering.N27.Lower.Posterior.Sound

@[expose] public section

namespace DiskCovering.N27.Posterior.B16.Active.Block107

theorem accepted : accepts 15 code keys = true := by native_decide

def block : KeyBlock 15 := checkedKeys 15 code keys accepted

end DiskCovering.N27.Posterior.B16.Active.Block107
