module

public import DiskCovering.N29.Lower.Classification.AnnularChordBand

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price
open DiskCovering.N29.Lower.Classification.AnnularPrice DiskCovering.N29.Lower.Classification.AnnularPrice.Band
/-- The Band is for half the actual chord length. Thus its trigonometric
argument is exactly asin(d/4), as in the two-leg source table. -/
def ceiling (rate : ℚ) (b : Band) (dl : ℚ) : ℚ :=
  let piHi : ℚ := 3927/1250
  let back := if 2<dl then rate*(2*piHi-2*Aℓ b)-(dl-2)*dl*Cℓ b/2 else rate*(2*piHi)
  max (2*cu b*Cᵤ b+rate*(2*Aᵤ b)) (max (rate*piHi) back)

def check (rate dl fee : ℚ) (b : Band) := valid b && decide (0≤rate ∧ 0≤dl ∧ dl^2≤4*loSq b ∧ ceiling rate b dl≤fee)

end DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price
