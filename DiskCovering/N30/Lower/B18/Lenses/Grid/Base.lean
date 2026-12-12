module

public import DiskCovering.N30.Lower.B18.Lenses.Pair.Angles

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Lenses.Grid.B18Actual.LensGrid

def unit : ℚ := 1000000000
def turn (i : Nat) : ℚ := (i:ℚ)/2000
structure Sample where
  sinLo : Nat
  cosLo : Int
  cosHi : Int
  deriving Inhabited

def check (i : Nat) (s : Sample) :=
  decide ((s.sinLo:ℚ)/unit≤max 0 (Exact.Interval.RationalTrig.sinTurnBounds (turn i)).1 ∧
    (s.cosLo:ℚ)/unit≤max 0 (Exact.Interval.RationalTrig.cosTurnBounds (turn i)).1 ∧
    min 1 (Exact.Interval.RationalTrig.cosTurnBounds (turn i)).2≤(s.cosHi:ℚ)/unit)

end DiskCovering.N30.Lower.B18.Lenses.Grid.B18Actual.LensGrid
