module

public import DiskCovering.N29.Lower.Classification.ArcLength
meta import DiskCovering.N29.Lower.Classification.ArcLength

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular.Census17
open DiskCovering.N29.Lower.Classification
noncomputable section
def bound (h : Fin 4) : ℚ := ![71150021,146300000,231569790,346987971] h/10^9
def scale (h : Fin 4) := 2*(h.val+1)

theorem margin (h : Fin 4) : (scale h:ℝ)*(Root.cap:ℝ)<2*Real.sin (Real.pi*(bound h:ℝ)) := by
  have H : ∀ h : Fin 4,Exact.Interval.RationalTrig.checkSinTurn (bound h/2) ((h.val+1:ℚ)*Root.cap+1/10^11) 1=true := by native_decide
  have lower := (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ (H h)).1
  have eq : 2*Real.pi*((bound h/2:ℚ):ℝ)=Real.pi*(bound h:ℝ) := by push_cast;ring
  rw [eq] at lower
  unfold scale;push_cast at lower ⊢;linarith

end
end DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular.Census17
