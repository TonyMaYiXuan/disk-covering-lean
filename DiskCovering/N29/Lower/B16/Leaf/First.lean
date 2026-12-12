module

public import DiskCovering.N29.Lower.B16.Leaf.Census
meta import DiskCovering.N29.Lower.B16.Leaf.Census

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census

def firstCut : Run→ℕ := ![0,2,0,1,1,1,1,1,1,1,7]
theorem first_cycle : address firstCut=(-1) ∧ width 0=2 ∧ reject firstCut 0=true ∧
    checkWord firstCut=true := by native_decide

def firstPlain : Run→ℕ := ![0,2,0,1,1,1,1,3,2,3,2]
def firstCore : Run→ℕ := ![0,2,0,1,1,2,2,2,2,2,2]
theorem original_addresses : address firstPlain=1 ∧ (∀ j,firstPlain j=originalWord 0 j) ∧ tag 0=0 ∧
    address firstCore=32 ∧ (∀ j,firstCore j=originalWord 31 j) ∧ tag 31=(-1) := by native_decide

end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census
