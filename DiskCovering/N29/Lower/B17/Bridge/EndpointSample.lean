module

public import DiskCovering.N29.Lower.B17.Bridge.EndpointBin
meta import DiskCovering.N29.Lower.B17.Bridge.EndpointBin

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification.AnnularPrice

def sampleHalfChord : Band := ⟨14705/8192,7353/4096,13398381/10000000,7424341/10000000,1856137/2500000,14681/20000,7341/10000⟩
def sampleChordLow : ℚ := 535917/200000
def sampleSourceFee : ℚ := 26898699/10000000
theorem source_check : check eta sampleChordLow sampleSourceFee sampleHalfChord=true := by native_decide

theorem source_bin {P A Z B : Point} (m : Metric P A Z B)
    (hit : (14705/2048:ℝ)≤sqDist A B ∧ sqDist A B≤(14706/2048:ℝ)) :
    orient P A B/2+(eta:ℝ)*omega P A Z B≤(sampleSourceFee:ℝ) := by
  apply bin_sound m sampleHalfChord source_check
  norm_num [sampleHalfChord] at hit ⊢
  exact hit

end DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price
