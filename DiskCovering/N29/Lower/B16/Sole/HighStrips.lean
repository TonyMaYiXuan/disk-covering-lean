module

public import DiskCovering.N29.Lower.B16.Sole.PolynomialPrices
public import DiskCovering.N29.Lower.B16.Sole.RimMeasure
meta import DiskCovering.N29.Lower.B16.Sole.PolynomialPrices
meta import DiskCovering.N29.Lower.B16.Sole.RimMeasure

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan
open Exact.Interval DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord

set_option maxRecDepth 10000 in
theorem paid_strips : ∀ i : Fin 6,let row:=strips.get i;gridOK row.shell row.g row.lam 15 15=true := by native_decide

def floor (g : Fin 4) : ℚ := if g=1 then 47/10 else if g=2 then 91/20 else 22/5

theorem high {g : Fin 4} (gn : g≠0) {s : ℝ} (lo : (floor g:ℝ)≤s) (hi : s≤49/10) : StripPrice g s := by
  have atRow (i : Fin 6) (mem : Contains (strips.get i).shell s) : StripPrice (strips.get i).g s :=
    strip (paid_strips i) mem
  have hi' : s ≤ ((49 / 10 : ℚ) : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat]
  fin_cases g
  · exact (gn rfl).elim
  · have lo' : ((47 / 10 : ℚ) : ℝ) ≤ s := lo
    exact atRow 0 ⟨lo', hi'⟩
  · have lo' : ((91 / 20 : ℚ) : ℝ) ≤ s := lo
    by_cases cut : ((47 / 10 : ℚ) : ℝ) ≤ s
    · exact atRow 1 ⟨cut, hi'⟩
    · exact atRow 3 ⟨lo', le_of_not_ge cut⟩
  · have lo' : ((22 / 5 : ℚ) : ℝ) ≤ s := lo
    by_cases cut : ((47 / 10 : ℚ) : ℝ) ≤ s
    · exact atRow 2 ⟨cut, hi'⟩
    by_cases cut' : ((91 / 20 : ℚ) : ℝ) ≤ s
    · exact atRow 4 ⟨cut', le_of_not_ge cut⟩
    · exact atRow 5 ⟨lo', le_of_not_ge cut'⟩

def Below : Prop := ∀ (g : Fin 4),g≠0 → ∀ s : ℝ,(q:ℝ)-3≤s → s<(floor g:ℝ) →
    ¬Contains (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.cell .shell 0) s → StripPrice g s

theorem uniform (rest : Below) : Uniform := by
  intro g gn s lo hi outside
  by_cases h : (floor g:ℝ)≤s
  · exact high gn h hi
  · exact rest g gn s lo (lt_of_not_ge h) outside

end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan
