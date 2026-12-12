module

public import DiskCovering.N29.Lower.B18.FanCharge
meta import DiskCovering.N29.Lower.B18.FanCharge

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan
open Exact.Interval

-- Source the offline certificate generator 041ca69ac8fcfb71ce80a969bb4881ac4411c69784fd24f7ab5d8d920eed943b
-- Original simultaneous radial tree address 01101001001
def sampleLeft : Bounds := ⟨(1943/800), (249/100)⟩
def sampleRight : Bounds := ⟨(2/1), (849/400)⟩
def sampleOwner : Bounds := ⟨(351/100), (1429/400)⟩
def sampleCone : ℚ := (37891447182080923/62500000000000000)

theorem sample_checked : jointCheck sampleLeft sampleRight sampleOwner (82/100) sampleCone=true := by native_decide
theorem sample_sound (j : Fin 3) {s t v δ : ℝ} (hs : Contains sampleLeft s)
    (ht : Contains sampleRight t) (hv : Contains sampleOwner v) (hd : |δ|≤82/100) :
    charge j s t v δ≤213/1000 := joint_sound sample_checked j hs ht hv (by simpa using hd)

end DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan
