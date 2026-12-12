module

public import DiskCovering.N23.Root.Constants
public import DiskCovering.Energy.SupportCapacity.SupportCapacityTangentCertificate

@[expose] public section

/-! Three fixed trigonometric gates for the uniform phase-loss floors. -/
namespace DiskCovering.N23.Lower.Geometry.SharedEarPhaseData
open Exact.Interval Energy.SupportCapacity.TangentCertificate

def normalFloor : Bounds := ⟨(6892858463490341 / 20000000000000000), (17232146158725853 / 50000000000000000)⟩
def normalCeiling : Bounds := ⟨(34788489014868173 / 100000000000000000), (17394244507434087 / 50000000000000000)⟩
def wideFloor : Bounds := ⟨(69546144719404691 / 100000000000000000), (17386536179851173 / 25000000000000000)⟩

end DiskCovering.N23.Lower.Geometry.SharedEarPhaseData
