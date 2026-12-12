module

public import DiskCovering.N30.Lower.B18.K10.Hex.Orientation
public import DiskCovering.N30.Lower.B18.K10.Hex.Tariffs
public import DiskCovering.N30.Lower.B18.K10.Scalar.Flow
meta import DiskCovering.N30.Lower.B18.K10.Hex.Orientation
meta import DiskCovering.N30.Lower.B18.K10.Hex.Tariffs
meta import DiskCovering.N30.Lower.B18.K10.Scalar.Flow

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Hex.B18Actual.TenHexPlan
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry Four.B18Actual.TenFourPlan Separator.B18Actual.TenSeparatorSides DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral
open scoped BigOperators

def marked (t : Tile) := t.checkAny deep
def chain (C : Finset Tile) (i : Fin 6) : Fin 10 :=
  ((List.finRange 10).filter (fun s=>C.checkAny (fun t=>decide (shell s∈t) && marked t))).getD i.val 0
def q (C : Finset Tile) (i : Fin 6) := shell (chain C i)
def edge (C : Finset Tile) (i : Fin 6) : Tile:={q C i,q C (finRotate _ i)}
def edges (C : Finset Tile) := Finset.univ.image (edge C)
def receiver (C : Finset Tile) (i : Fin 6) : Tile×Site :=
  let a:=chain C i;let b:=chain C (finRotate _ i)
  if a+1=b then (Pairs.B18Actual.TenPairPlan.rim a,own a.val)
  else
    let v:=((List.finRange 10).find? (fun s=>decide (s≠a ∧ s≠b ∧ ({shell a,shell b,shell s}:Tile)∈C))).getD 0
    ({shell a,shell b,shell v},shell v)
def shares (C : Finset Tile) (t : Tile) (x : Site) : Int :=
  ∑i : Fin 6,if t=(receiver C i).1 ∧ x=(receiver C i).2 then 43302 else 0
def weight (t : Tile) : Int:=if marked t then 0 else 100000
def give (C F : Finset Tile) (t : Tile) (x : Site) : Int :=
  if !t.checkAll shellOnly || t.erase x∈edges C then 0
  else
    let double:=t.checkAny (fun v=>direct F t v shellOnly)
    let root:=t.checkAny (fun v=>decide (t.erase v∈edges C))
    if !double then -1600 else if direct F t x shellOnly then (if root then 14800 else 0)
      else if root then 2400 else -14200

def recipe (C F : Finset Tile) (t : Tile) : DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.Weights :=
  ⟨weight t,fun i=>corner (DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.order t i),fun i=>
    let x:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.order t i
    shares C t x+edgeTotal F (give C F) t x⟩
def ceiling (C : Finset Tile) :=
  let F:=Pairs.B18Actual.TenPairPlan.whole C
  ∑t∈F,DiskCovering.N30.Lower.B18.K10.Hex.B18Actual.TenHexTariffs.price (recipe C F t)
def selected (C : Finset Tile) := (DiskCovering.N30.Lower.B18.K10.Hex.B18Actual.TenHexOrientation.mesh C).filter fun t=>marked (labels t)=true
def «matches» (C : Finset Tile) :=
  let F:=Pairs.B18Actual.TenPairPlan.whole C;let R:=DiskCovering.N30.Lower.B18.K10.Hex.B18Actual.TenHexOrientation.mesh C;let E:=selected C
  decide (F.card=22 ∧ Function.Injective (q C) ∧ boundaryEdges E boundary=DiskCovering.N30.Lower.B18.K10.Hex.B18Actual.TenHexOrientation.loop (q C) ∧
     E.image labels=F.filter (fun t=>marked t=true)) &&
    F.checkAll DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.shaped && DiskCovering.N30.Lower.B18.K10.Hex.B18Actual.TenHexOrientation.valid C R &&
    E.checkAll (fun t=>(labels t).checkAll inside) && (List.finRange 6).all (fun i=>
      let p:=receiver C i
      decide (p.1∈F ∧ p.2∈p.1 ∧ p.1.erase p.2=edge C i ∧ q C i≠q C (finRotate _ i)))
def need (C : Finset Tile) : Nat:=if ceiling C<Four.B18Actual.TenFourPlan.floor then 0 else 2374
def verified (C : Finset Tile) :=
  «matches» C && decide (ceiling C<Four.B18Actual.TenFourPlan.floor+(need C:ℚ)/10000)

set_option maxRecDepth 200000 in
theorem complete : (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices 2 2).checkAll (fun c=>verified (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c))=true:=by
  native_decide

end DiskCovering.N30.Lower.B18.K10.Hex.B18Actual.TenHexPlan
