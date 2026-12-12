module

public import DiskCovering.N27.Lower.B14.RingArea.Bundle00
meta import DiskCovering.N27.Lower.B14.RingArea.Bundle00

@[expose] public section

namespace DiskCovering.N27.Lower.B14.RingArea.Classification.Area14

theorem check0 : (WordData.blockRows 0).all mapGood = true := by native_decide
theorem check1 : (WordData.blockRows 1).all mapGood = true := by native_decide
theorem check2 : (WordData.blockRows 2).all mapGood = true := by native_decide
theorem check3 : (WordData.blockRows 3).all mapGood = true := by native_decide

def wordBank : WordBlock := joinWordBlocks [
  wordBlock (WordData.blockRows 0) check0,
  wordBlock (WordData.blockRows 1) check1,
  wordBlock (WordData.blockRows 2) check2,
  wordBlock (WordData.blockRows 3) check3
]

theorem excluded_of_word {w : List Nat} (h : w ∈ wordBank.val) :
    Area.B14Part.Excluded false w := wordBank.property w h

end DiskCovering.N27.Lower.B14.RingArea.Classification.Area14
