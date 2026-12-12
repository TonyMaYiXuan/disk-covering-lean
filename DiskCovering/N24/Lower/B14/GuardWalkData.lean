module

public import DiskCovering.N24.Lower.B14.StressPacket

@[expose] public section

namespace DiskCovering.N24.Lower.B14.GuardWindows

/-- Original pin labels for six-step walks between switches four places apart. -/
def candidates : ℕ → List (Fin 14 × List (Fin 80))
  | 42 => [(10,[11,48,21,39,0,24])]
  | 43 => [(10,[11,48,21,39,0,24])]
  | 148 => [(10,[11,49,22,40,0,24])]
  | 154 => [(5,[6,45,19,47,9,33])]
  | 202 => [(0,[1,41,16,43,4,28])]
  | 247 => [(2,[3,42,17,43,6,30])]
  | _ => []

end DiskCovering.N24.Lower.B14.GuardWindows
