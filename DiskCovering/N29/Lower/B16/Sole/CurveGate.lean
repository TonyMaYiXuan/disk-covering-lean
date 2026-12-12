module

public import DiskCovering.N29.Lower.B16.Sole.CurveShell
public import DiskCovering.N29.Lower.B16.Sole.CurveProvider

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Moving
open DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve
theorem bank : Remaining := by
  intro k i a b c
  have run : entireCurve k=true := by
    cases k with
    | shell => exact shell_run
    | provider => exact provider_run
  unfold entireCurve at run
  have verified : ∀ i : Fin 420,outstanding k i=true → check k i 48=true := of_decide_eq_true run
  refine ⟨48,verified i ?_⟩
  exact decide_eq_true ⟨a,b,c⟩
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Moving
