module

public import DiskCovering.N30.Lower.B18.K10.Scalar.Domain
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Directed.B18Actual.TenDirectedRoles
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry
abbrev Role:=List Int
abbrev Bank:=Std.HashMap Role Nat
def readEntry : StateT Exact.Certificate.CompactStream.Cursor Option (Role×Nat):=do return (←Exact.Certificate.CompactStream.readList Exact.Certificate.CompactStream.readInt,←Exact.Certificate.CompactStream.readNat)
def fees (chunks : List Exact.Certificate.CompactStream.Payload) : Bank :=
  chunks.foldl (fun h blob=>((Exact.Certificate.CompactStream.parse blob (Exact.Certificate.CompactStream.readList readEntry)).getD []).foldl
    (fun out entry=>out.insert entry.1 entry.2) h) {}
def incidence (C : Finset Tile) (i : Nat) :=(C.filter fun t=>shell (Fin.ofNat 10 i)∈t).card
def typ (C : Finset Tile) (r : Fans.B18Actual.FanChart.Ring) (v : Nat) : Int×Int :=
  if v≥46 then (-1,((v-46:Nat):Int)) else if v≥36 then ((r.steps.getD (v-36) 0:Int),(incidence C (v-36):Int)) else (-2,0)
def typSwap (C : Finset Tile) (r : Fans.B18Actual.FanChart.Ring) (v : Nat) : Int×Int :=
  if v≥46 then (-1,if v=46 then 1 else 0) else if v≥36 then ((r.steps.getD (v-36) 0:Int),(incidence C (v-36):Int)) else (-2,0)
def ordered (a b : Int×Int) : List Int :=
  if a.1<b.1 ∨ (a.1=b.1 ∧ a.2≤b.2) then [a.1,a.2,b.1,b.2] else [b.1,b.2,a.1,a.2]
structure Port where
  shell : Nat
  slot : Nat
  width : Nat
  deriving Inhabited
def portList (r : Fans.B18Actual.FanChart.Ring) :=
  let original:=r.steps.zipIdx.flatMap (fun (n,i)=>(List.range n).map (fun j=>(⟨i,j,n⟩:Port)))
  original.drop (Fans.B18Actual.FanChart.origin r) ++ original.take (Fans.B18Actual.FanChart.origin r)
def pins (C : Finset Tile) (p : Port) : List Role :=
  let n: Int:=p.width
  let d: Int:=incidence C p.shell
  [[0,n,d,p.slot],[0,n,d,p.width-1-p.slot]]
def outgoing (C : Finset Tile) (ear : Bool) (p : Port) (e : Nat) : List Role :=
  let n: Int:=p.width
  let d: Int:=incidence C p.shell
  let j: Int:=p.slot
  let k: Int:=p.width-1-p.slot
  if ear ∧ e<2 then (List.range 3).map fun s=>[1,e,s,n,j,d]
  else [[2,n,d,min j k],[3,n,d,j],[3,n,d,k]]
def outgoingMirror (C : Finset Tile) (ear : Bool) (p : Port) (e : Nat) : List Role :=
  let n: Int:=p.width
  let d: Int:=incidence C p.shell
  let j: Int:=p.slot
  let k: Int:=p.width-1-p.slot
  if ear ∧ e=0 then
    let j2: Int:=n-2-j
    [[1,0,2,n,j2,d],[1,0,1,n,j2,d],[1,0,0,n,j2,d]]
  else if ear ∧ e=1 then
    let j2: Int:=n-j
    [[1,1,0,n,j2,d],[1,1,2,n,j2,d],[1,1,1,n,j2,d]]
  else [[2,n,d,min j k],[3,n,d,j],[3,n,d,k]]
def collar (C : Finset Tile) (r : Fans.B18Actual.FanChart.Ring) (f : List Nat) : List Role :=
  let a:=typ C r (f.getD 0 0)
  let b:=typ C r (f.getD 2 0)
  [[4,a.1,a.2,b.1,b.2],5::ordered a b,[4,b.1,b.2,a.1,a.2]]
def central (C : Finset Tile) (r : Fans.B18Actual.FanChart.Ring) (f : List Nat) : List Role :=
  (List.range 3).map fun j=>
    let v:=typ C r (f.getD j 0)
    6::v.1::v.2::ordered (typ C r (f.getD ((j+1)%3) 0)) (typ C r (f.getD ((j+2)%3) 0))
def centralSwap (C : Finset Tile) (r : Fans.B18Actual.FanChart.Ring) (f : List Nat) : List Role :=
  (List.range 3).map fun j=>
    let v:=typSwap C r (f.getD j 0)
    6::v.1::v.2::ordered (typSwap C r (f.getD ((j+1)%3) 0)) (typSwap C r (f.getD ((j+2)%3) 0))
def rows (C : Finset Tile) (r : Fans.B18Actual.FanChart.Ring) := Fans.B18Actual.FanChart.outer r ++ Planar.Mesh.B18Actual.RawMesh.rows C
def keys (C : Finset Tile) (r : Fans.B18Actual.FanChart.Ring) : List Role :=
  let p:=portList r
  p.flatMap (pins C) ++ p.zipIdx.flatMap (fun (s,i)=>outgoing C r.ear.isSome s i) ++
    ((Fans.B18Actual.FanChart.outer r).drop 18).flatMap (collar C r) ++ (Planar.Mesh.B18Actual.RawMesh.rows C).flatMap (central C r)
def keysSwap (C : Finset Tile) (r : Fans.B18Actual.FanChart.Ring) : List Role :=
  let p:=portList r
  p.flatMap (pins C) ++ p.zipIdx.flatMap (fun (s,i)=>outgoing C r.ear.isSome s i) ++
    ((Fans.B18Actual.FanChart.outer r).drop 18).flatMap (collar C r) ++ (Planar.Mesh.B18Actual.RawMesh.rows C).flatMap (centralSwap C r)
def keysMirror (C : Finset Tile) (r : Fans.B18Actual.FanChart.Ring) : List Role :=
  let p:=portList r
  p.flatMap (pins C) ++ p.zipIdx.flatMap (fun (s,i)=>outgoingMirror C r.ear.isSome s i) ++
    ((Fans.B18Actual.FanChart.outer r).drop 18).flatMap (collar C r) ++ (Planar.Mesh.B18Actual.RawMesh.rows C).flatMap (central C r)
def keysMirrorSwap (C : Finset Tile) (r : Fans.B18Actual.FanChart.Ring) : List Role :=
  let p:=portList r
  p.flatMap (pins C) ++ p.zipIdx.flatMap (fun (s,i)=>outgoingMirror C r.ear.isSome s i) ++
    ((Fans.B18Actual.FanChart.outer r).drop 18).flatMap (collar C r) ++ (Planar.Mesh.B18Actual.RawMesh.rows C).flatMap (centralSwap C r)
def weights (book : Bank) (C : Finset Tile) (r : Fans.B18Actual.FanChart.Ring) := (keys C r).map (fun k=>book.getD k 1000)
def weightsSwap (book : Bank) (C : Finset Tile) (r : Fans.B18Actual.FanChart.Ring) := (keysSwap C r).map (fun k=>book.getD k 1000)
def weightsMirror (book : Bank) (C : Finset Tile) (r : Fans.B18Actual.FanChart.Ring) := (keysMirror C r).map (fun k=>book.getD k 1000)
def weightsMirrorSwap (book : Bank) (C : Finset Tile) (r : Fans.B18Actual.FanChart.Ring) := (keysMirrorSwap C r).map (fun k=>book.getD k 1000)
def frame (r : Fans.B18Actual.FanChart.Ring) : DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.Frame:=⟨Fin.ofNat 18 (Fans.B18Actual.FanChart.origin r),0,false⟩
end DiskCovering.N30.Lower.B18.K10.Directed.B18Actual.TenDirectedRoles
