module

public import DiskCovering.N14.Lower.Classification.Constants
meta import DiskCovering.N14.Lower.Classification.Constants

@[expose] public section
/-! Fixed data for the two whole-domain B11 ear geometry inequalities.
The same 25-term rational Taylor soundness interprets both gates. -/
namespace DiskCovering.N14.Lower.Classification.EarInput
def hmin : ℚ := 1-5*responsibilityCapRat-fourRodCapRat
def commonCap : ℚ := 39/100
def sinLo : ℚ := (663383093687821391645141/1000000000000000000000000)
def sinHi : ℚ := (663383093687821391649451/1000000000000000000000000)
def cosLo : ℚ := (338737920245291381218469/1000000000000000000000000)
def cosHi : ℚ := (33873792024529138122437/100000000000000000000000)
def cosLower : ℚ := (187052036499841/250000000000000)
def deltaUpper : ℚ := (20728878270023/2000000000000000)
def X : ℚ := cosLower-deltaUpper
def Y : ℚ := sinLo-radiusMajorantRat
def betaCos : ℚ := 1-4*radiusMajorantRat^2/(1-radiusMajorantRat)
def check : Bool := decide (
  Exact.Interval.RationalTrig.checkSinTurn (hmin/2) sinLo sinHi=true ∧
  Exact.Interval.RationalTrig.checkCosTurn (commonCap/2) cosLo cosHi=true ∧
  0<sinLo ∧ 0<cosLower ∧ cosLower^2≤1-4*radiusMajorantRat^2 ∧
  0<deltaUpper ∧ 0<2*sinLo-3*radiusMajorantRat ∧
  radiusMajorantRat^2-(2*sinLo-3*radiusMajorantRat)^2≤deltaUpper^2 ∧
  0<X ∧ 0<Y ∧ 9/16<X^2+Y^2 ∧
  cosHi<betaCos ∧ betaCos<1-radiusMajorantRat)
theorem check_true : check=true := by native_decide

theorem trig :
    (sinLo : ℝ) ≤ Real.sin (Real.pi*(hmin : ℝ)) ∧
    Real.cos (Real.pi*(commonCap : ℝ)) ≤ (cosHi : ℝ) := by
  have h := of_decide_eq_true check_true
  have hs := (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ h.1).1
  have hc := (Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ h.2.1).2
  constructor
  · convert hs using 1; push_cast; ring_nf
  · convert hc using 1; push_cast; ring_nf

end DiskCovering.N14.Lower.Classification.EarInput
