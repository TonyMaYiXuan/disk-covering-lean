module

public import DiskCovering.N29.Lower.Residual.Nine.EarCanonicalFaces

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.PatchPrice
abbrev V := Fin 12
abbrev Tri := V×V×V
def coreRows : Vector (Vector Tri 13) 3 := #v[#v[(0,1,9),(0,8,11),(0,9,11),(1,2,9),(2,3,9),(3,4,10),(3,9,10),(4,5,10),(5,6,10),(6,7,11),(6,10,11),(7,8,11),(9,10,11)],
#v[(0,1,11),(0,8,11),(1,2,9),(1,9,11),(2,3,9),(3,4,9),(4,5,10),(4,9,10),(5,6,10),(6,7,10),(7,8,11),(7,10,11),(9,10,11)],
#v[(0,1,11),(0,8,11),(1,2,11),(2,3,9),(2,9,11),(3,4,9),(4,5,9),(5,6,10),(5,9,10),(6,7,10),(7,8,10),(8,10,11),(9,10,11)]]
def tip (f : Tri) (k : Fin 3) := if k=0 then f.1 else if k=1 then f.2.1 else f.2.2
def coreSites (a : Fin 3) (j : Fin 13) : Finset V :=
  let f:=(coreRows.get a).get j
  {f.1,f.2.1,f.2.2}
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.PatchPrice
