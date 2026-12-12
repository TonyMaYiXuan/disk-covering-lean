module

public import DiskCovering.N30.Lower.Classification.TwoFan.RadialPricing

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFan.Prices.Radial

def tupleOffset (k l : Fin 9) :=
  let i := min k.val l.val
  let j := max k.val l.val
  9*i - i*(i-1)/2 + (j-i)

def readChart (p : ℕ) (r : Fin 10) (t : Array Int) : Chart :=
  let atI := fun i => t.getD i 0
  let atQ := fun i => (atI i : ℚ)/precision
  {graph := ⟨zeroFace 0 p,fun e => (atI e.val).toNat,fun e => (atI (51+e.val)).toNat⟩,
   role := r,
   samples := fun e => let i := 88+8*e.val; ⟨⟨atQ i,atQ (i+1)⟩,⟨atQ (i+2),atQ (i+3)⟩⟩,
   lower := fun e a b' => atQ (92+8*e.val+(if a then 2 else 0)+(if b' then 1 else 0)),
   bonus := atQ 87,
   multiplier := fun k l => atQ (376+10*tupleOffset k l),
   refAngle := fun k l i => atQ (377+10*tupleOffset k l+i.val)}

end DiskCovering.N30.Lower.Classification.TwoFan.Prices.Radial
