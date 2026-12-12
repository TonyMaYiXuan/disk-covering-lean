module

public import DiskCovering.N29.Lower.B18.ChordRow

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain
open Exact.Interval
def far : ℚ := 441631/100000
def ownerRange : Bounds := ⟨B18.Classification.Eighteen.Chord.q-1,far⟩
end DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain

namespace DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price
open Exact.Interval Geometry.Circle.HarmonicCapTree DiskCovering.N29.Lower.Classification.TenInnerRadial
def angle (jump : Bool) (B : Bounds) : ℚ :=
  if jump then 1/B.lo+(1/B.lo)^3/5 else (angleRow B B18.Classification.Eighteen.Chord.q).upper
def good (jump : Bool) (B : Bounds) :=
  if jump then Exact.Interval.InverseTrigUpper.asinCheck (1/B.lo) (angle true B) else (angleRow B B18.Classification.Eighteen.Chord.q).check B B18.Classification.Eighteen.Chord.q
noncomputable section
def turnLimit (jump : Bool) (t : ℝ) := if jump then Real.arcsin (1/t) else beta B18.Classification.Eighteen.Chord.q t
theorem angle_sound {jump : Bool} {B : Bounds} {t : ℝ} (ok : good jump B=true)
    (pos : 0<B.lo) (hit : Contains B t) : turnLimit jump t≤(angle jump B:ℝ) := by
  cases jump with
  | false => exact (angleRow B B18.Classification.Eighteen.Chord.q).sound ok hit
  | true =>
    exact Exact.Interval.InverseTrigUpper.asin_sound ok (by push_cast;exact one_div_le_one_div_of_le (by exact_mod_cast pos) hit.1)

end
end DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price
