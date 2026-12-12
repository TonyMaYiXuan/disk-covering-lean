module

public import DiskCovering.N29.Lower.B17.MarkedSubdivision

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.MarkedLedger.Chart
structure ProfileCount where
  role : Fin 3
  oldMark : Bool
  newMark : Bool
  left : Nat
  empty : Nat
  sweep : Nat
  paid : Nat
def profileCounts : List ProfileCount := [⟨1,true,false,562,442,0,20⟩,
⟨1,false,true,352,442,0,230⟩,
⟨1,true,true,482,542,0,0⟩,
⟨1,false,false,274,204,0,546⟩,
⟨0,true,true,768,256,0,0⟩,
⟨0,false,false,768,178,78,0⟩,
⟨2,true,true,765,256,0,3⟩,
⟨2,false,false,689,178,78,79⟩]
def first32 : List (Fin 4) := [0,0,1,1,0,0,3,1,0,0,0,3,0,0,0,0,0,0,1,1,0,0,3,1,0,0,0,1,0,0,0,0]
def actualCounts : List (Nat × Nat × Nat) := [(6787,27,16381),(6787,28,16305),(12387,27,16381),(12387,28,16305),(45511,27,16381),(45511,28,16305),(57859,27,16381),(57859,28,16305)]
end DiskCovering.N29.Lower.B17.B17Unit22.MarkedLedger.Chart
