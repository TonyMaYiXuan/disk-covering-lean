module

public import DiskCovering.N29.Lower.B16.K11.TerminalGate
public import DiskCovering.N29.Lower.B16.K11.PhasePatch
public import DiskCovering.N29.Lower.B16.K11.EarCollar
meta import DiskCovering.N29.Lower.B16.K11.TerminalGate
meta import DiskCovering.N29.Lower.B16.K11.PhasePatch
meta import DiskCovering.N29.Lower.B16.K11.EarCollar

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Terminal
open DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 1000000 in
theorem last_words : ∀ i : Id,classAt i=3 → DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.entry i=none →
    (¬Shifted.Filled.Covered i) → (¬Shifted.PhasePatch.Covered i) → (¬Shifted.BoundaryPrice.Covered i) →
    i=8950 ∨ i=9311 ∨ ∃ j : Fin 221,(DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Screen.menu j).word=i := by
  unfold Shifted.Filled.Covered Shifted.PhasePatch.Covered Shifted.BoundaryPrice.Covered
  native_decide

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Terminal
