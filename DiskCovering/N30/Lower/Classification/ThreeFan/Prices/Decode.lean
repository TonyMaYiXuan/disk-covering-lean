module

public import DiskCovering.N30.Lower.Classification.ThreeFan.Prices.Pricing

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ThreeFan.Prices
open TwoFan.Prices (precision)
open TwoFan.Prices.Radial (tupleOffset)

def readChart (B : Box) (t : Array Int) (off : ℕ) : Chart :=
  let atI := fun i => t.getD (off+i) 0
  let atQ := fun i => (atI i : ℚ)/precision
  {graph := ⟨fun e => (atI e.val).toNat,fun e => (atI (57+e.val)).toNat⟩,
   box := B,
   samples := fun e => let i := 94+8*e.val; ⟨⟨atQ i,atQ (i+1)⟩,⟨atQ (i+2),atQ (i+3)⟩⟩,
   lower := fun e a b' => atQ (98+8*e.val+(if a then 2 else 0)+(if b' then 1 else 0)),
   bonus := atQ 93,
   multiplier := fun k l => atQ (382+10*tupleOffset k l),
   refAngle := fun k l i => atQ (383+10*tupleOffset k l+i.val)}

end DiskCovering.N30.Lower.Classification.ThreeFan.Prices
