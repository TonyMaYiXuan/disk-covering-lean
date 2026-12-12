module

public import DiskCovering.N29.Lower.Residual.Twelve.AreaConsumer

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price DiskCovering.N29.Lower.Classification Classification.OriginalArea
open scoped BigOperators Classical
noncomputable section

abbrev Key := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.PatchId
abbrev Vertex := Option S
abbrev Trip := Vertex×Vertex×Vertex
def deep : Vertex := none
def sh (s : S) : Vertex := some s
def marked (p : Key) := (List.finRange 9).filter (fun k => decide (k∈DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.mask p))
def start (p : Key) := ((List.finRange 9).find? (fun k : S => decide (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.mask p={k,k+1,k+2}))).getD 0
def extraEdges (p : Key) : List (Vertex×Vertex) :=
  if DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.isFan p then (marked p).map (fun a => (deep,sh a)) else
    let k := start p
    [(sh k,sh (k+1)),(sh (k+1),sh (k+2)),(sh (k+2),sh k)]
def extraFaces (p : Key) : List Trip :=
  if DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.isFan p then ((marked p).filter (fun k => decide (k+1∈DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.mask p))).map (fun a => (deep,sh a,sh (a+1)))
  else [(sh (start p),sh (start p+1),sh (start p+2))]

def shape (p : Key) := decide (1≤(extraFaces p).length ∧ (extraFaces p).length≤4 ∧
  (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.isFan p=false → DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.mask p={start p,start p+1,start p+2}))

def corner (t : Trip) (k : Fin 3) : Vertex := ![t.1,t.2.1,t.2.2] k

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches
