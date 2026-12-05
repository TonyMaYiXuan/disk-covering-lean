module

public import DiskCovering.N25.Lower.Energy.SupportCapacityWheel
public import DiskCovering.N25.Lower.Residual.Capacity
meta import DiskCovering.N25.Lower.Energy.SupportCapacityWheel
meta import DiskCovering.N25.Lower.Residual.Capacity

@[expose] public section

namespace DiskCovering.N25.B15.EightOne.Wheel.Block000

def data : SupportCapacity.WheelCertificate.Certificate where
  size := 8
  anchor := (1154817/20000000)
  maxRadial := 41/10
  sinAnchor := ⟨(45101259/250000000),(180405039/1000000000)⟩
  cosAnchor := ⟨(196718481/200000000),(122949051/125000000)⟩
  root := ⟨(39246799/250000000),(156987203/1000000000)⟩
  cosChord := ⟨(35355339/50000000),(707106783/1000000000)⟩

theorem actual_check : (SupportCapacity.WheelCertificate.check Classification.AngularCaps.upper) (data) = true := by
  native_decide

end DiskCovering.N25.B15.EightOne.Wheel.Block000
