module

public import DiskCovering.N30.Lower.B16.LongCells.EndpointBoxes
meta import DiskCovering.N30.Lower.B16.LongCells.EndpointBoxes

@[expose] public section

namespace DiskCovering.N30.Lower.B16.LongCells

/-- The full parameter domain takes 301 rational boxes. -/
theorem price31 : check 3 1 (13/40) 17 (9/2) 5 0 (1/3)=true := by
  native_decide

/-- The full parameter domain takes 65 rational boxes. -/
theorem price41 : check 4 1 (49/200) 17 (9/2) 5 0 (1/3)=true := by
  native_decide

/-- The full parameter domain takes 89 rational boxes. -/
theorem price42 : check 4 2 (49/100) 17 (9/2) 5 0 (1/3)=true := by
  native_decide

/-- The full parameter domain takes 177 rational boxes. -/
theorem price43 : check 4 3 (3/4) 17 (9/2) 5 0 (1/3)=true := by
  native_decide

end DiskCovering.N30.Lower.B16.LongCells
