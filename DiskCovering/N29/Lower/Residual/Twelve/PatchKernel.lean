module

public import DiskCovering.N29.Lower.Residual.Twelve.PatchShape

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price DiskCovering.N29.Lower.Classification Classification.OriginalArea
open scoped BigOperators Classical Fin.NatCast
noncomputable section

abbrev N := Fin 74
abbrev E := Terms 74
def embed (i : Node) : N := ⟨i.val,by omega⟩
def off (p : Key) := if DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.isFan p then 70 else 69
def node : Vertex→N | none => 69 | some i => embed (Snode i)
def edgeN (t : Vertex×Vertex) : E := atom (.sq (node t.1) (node t.2))
def detN (a b : Vertex) : E := atom (.determinant (node a) (node b))
def triN (t : Trip) : E := weight (1/2) (detN t.1 t.2.1++detN t.2.1 t.2.2++detN t.2.2 t.1)
def wn (p : Key) (j : Fin (extraFaces p).length) : N := ((off p+j.val:ℕ):N)
def ax (p : Key) (j : Fin (extraFaces p).length) (k : Fin 3) : E :=
  atom (.sq (wn p j) (node (corner ((extraFaces p).get j) k)))
def spare (p : Key) (i : N) : Prop := off p+(extraFaces p).length≤ i.val
instance (p : Key) (i : N) : Decidable (spare p i) := by unfold spare;infer_instance
def pad (p : Key) : E := all fun i : N => if spare p i then atom (.scalar i i) else []
def addedArea (p : Key) : E := all fun j : Fin (extraFaces p).length => triN ((extraFaces p).get j)
def cut (p : Key) : CellN 74 :=
  ⟨lift embed (area Snode)++weight (-1) (addedArea p),((13:ℚ)-(extraFaces p).length)*faceCap,0,false⟩

def liftCell (p : Cell) : CellN 74 := ⟨lift embed p.form,p.radius,p.constant,p.signed⟩
def lengthExtra (p : Key) := (extraEdges p).length+(extraFaces p).length+1
def extraCell (p : Key) (u : ℕ) : CellN 74 :=
  let e := (extraEdges p).length
  let h := (extraFaces p).length
  if a : u<e then ⟨edgeN ((extraEdges p).get ⟨u,a⟩),4,0,false⟩
  else if _b : u<e+h then
    let j : Fin h := ⟨u-e,by omega⟩
    ⟨all (ax p j),3,0,false⟩
  else if _c : u=e+h then cut p
  else if _b : u<e+h+1+2*h then
    let j : Fin h := ⟨(u-(e+h+1))/2,by omega⟩
    let k : Fin 2 := ((u-(e+h+1):ℕ):Fin 2)
    ⟨ax p j k.succ++weight (-1) (ax p j 0),0,0,true⟩
  else ⟨pad p,0,0,true⟩
abbrev Tags (p : Key) := Fin (271+lengthExtra p+2*(extraFaces p).length+1)
def family (p : Key) (b : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Tags→Cell) (i : Tags p) : CellN 74 :=
  if h : i.val<271 then liftCell (b ⟨i.val,h⟩) else extraCell p (i.val-271)

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches
