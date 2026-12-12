module

public import DiskCovering.N29.Lower.B17.Fan.FinePath
public import DiskCovering.N29.Lower.B17.Fan.FinePathData
meta import DiskCovering.N29.Lower.B17.Fan.FinePath
meta import DiskCovering.N29.Lower.B17.Fan.FinePathData

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine
open DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct

def coarseOf (i : Fin 128) : Fin 32 := ⟨i.val/4,by omega⟩
def edgeMatrix (jump : Bool) := matrix 31 edgeTables (if jump then 1 else 0)
def rowCheck (jump : Bool) (i : Fin 128) :=
  (List.finRange 128).all fun h =>
    priceCheck jump i h (value (edgeMatrix jump) (coarseOf i) (coarseOf h))

def ordMatrix : Matrix 31 := edgeMatrix false
def jumpMatrix : Matrix 31 := edgeMatrix true
def rowCheckFast (m : Matrix 31) (jump : Bool) (i : Fin 128) :=
  (List.finRange 128).all fun h =>
    priceCheck jump i h (value m (coarseOf i) (coarseOf h))

/-- One independent original ordinary-radius row. -/
theorem representative : edgeTables.size=2 ∧ (∀ s∈edgeTables.toList,s.size=1024) ∧
    rowCheck false 19=true := by native_decide

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine
