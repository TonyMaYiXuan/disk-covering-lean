module

public import DiskCovering.N29.Lower.B15.Bridge.Census
meta import DiskCovering.N29.Lower.B15.Bridge.Census

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census
def firstWord : Run→ℕ := ![0,2,0,0,1,1,1,2,2,2,2,2]
def firstCut : Run→ℕ := ![0,2,1,0,1,1,1,1,2,2,2,2]

theorem first_rows : (∀ j,firstWord j=originalWord 0 j) ∧ price 0=0 ∧ address firstWord=1 ∧
    address firstCut=(-1) ∧ width 0=2 ∧ reject firstCut 0=true ∧ reject firstWord 0=false ∧
    «matches» firstWord true=true ∧ «matches» firstCut false=true := by native_decide
end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census
