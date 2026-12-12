module

public import DiskCovering.N25.Lower.B15.DoubleFan.BalancedModel

@[expose] public section

namespace DiskCovering.N25.Lower.B15.DoubleFan.Balanced

def proposed : Array Route := #[
  ⟨2,false,false⟩,
  ⟨7,true,false⟩,
  ⟨1,true,false⟩,
  ⟨10,false,true⟩,
  ⟨11,false,true⟩,
  ⟨6,true,false⟩,
  ⟨5,true,false⟩,
  ⟨3,false,false⟩,
  ⟨10,true,true⟩,
  ⟨9,true,true⟩,
  ⟨4,false,false⟩,
  ⟨5,false,false⟩,
  ⟨1,false,false⟩,
  ⟨8,true,true⟩,
  ⟨2,false,true⟩,
  ⟨6,false,false⟩,
  ⟨7,false,false⟩,
  ⟨0,false,false⟩,
  ⟨7,true,true⟩,
  ⟨6,true,true⟩,
  ⟨2,true,false⟩,
  ⟨8,false,false⟩,
  ⟨1,true,true⟩,
  ⟨5,true,true⟩,
  ⟨4,false,true⟩,
  ⟨9,false,false⟩,
  ⟨10,false,false⟩,
  ⟨3,false,true⟩,
  ⟨5,false,true⟩,
  ⟨6,false,true⟩,
  ⟨11,false,false⟩,
  ⟨10,true,false⟩,
  ⟨1,false,true⟩,
  ⟨7,false,true⟩,
  ⟨2,true,true⟩,
  ⟨9,true,false⟩,
  ⟨8,true,false⟩,
  ⟨0,false,true⟩,
  ⟨8,false,true⟩,
  ⟨9,false,true⟩]

def route (s : Shell) (l : Width) : Route := proposed[5*s.val+l.val]!

def transportCheck (_ : Unit) : Bool := (List.finRange 8).all fun s =>
  (List.finRange 5).all fun l => routeCheck s l (route s l)

attribute [irreducible] proposed
end DiskCovering.N25.Lower.B15.DoubleFan.Balanced
