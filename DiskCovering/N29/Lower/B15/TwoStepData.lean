module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Init

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Input
def tipRate : ℚ := (77/100)
def turnRate : ℚ := (99/8)
def markedRate : ℚ := (7/20)
def intercept : ℚ := (-3843/1000)
def qMin : ℚ := (50000000000/11083384769)
def piTop : ℚ := (3141593/1000000)
def thinMargin : ℚ := (10917481/400000000)
def shortMargin : ℚ := (15053589/100000000)
theorem receipts : 0<thinMargin ∧ 0<shortMargin ∧
  -intercept-13/10-tipRate*piTop-turnRate/128=thinMargin ∧
  -intercept-1/2-tipRate*piTop-turnRate/16=shortMargin := by native_decide
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Input
