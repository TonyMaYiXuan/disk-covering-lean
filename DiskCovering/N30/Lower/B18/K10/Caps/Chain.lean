module

public import DiskCovering.N30.Lower.B18.K10.Caps.Chain.Rates
public import DiskCovering.N30.Lower.B18.K10.ShellGeometry.Mass
public import DiskCovering.N30.Lower.B18.K10.Bare.Angle
public import DiskCovering.N30.Lower.B18.K10.Four.Geometry

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Caps.B18Actual.TenCapChain
open Chain.B18Actual.TenCapChainRates DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry

def low : Site:=.inr (.inr false)
def high : Site:=.inr (.inr true)
def deep : Site→Bool | .inr (.inr _)=>true | _=>false
def owner : Site→Bool | .inl _=>true | _=>false
def level (r : Row) : Site→ℚ
  | .inl _=> -(r.p:ℚ)/100000
  | .inr (.inl _)=>0
  | .inr (.inr false)=>(r.x:ℚ)/100000
  | .inr (.inr true)=>(r.y:ℚ)/100000
def tri (r : Row) : DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.Weights:=⟨100000,![r.x,r.y,0],![0,0,r.dd]⟩
def dds (r : Row) := DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.fare (tri r)-(r.dd:ℚ)/100000*((r.high:ℚ)/1000)^2
inductive Mark where
  | pair (x b y z : Site) (deal : ℚ×ℚ×ℚ)
  | outer (x y z : Site)
  | axial (s : Site)
  deriving DecidableEq

def Mark.faces : Mark→List Tile
  | .pair x b y z _=>[{x,y,z},{b,y,z}]
  | .outer x y z=>[{x,y,z}]
  | .axial s=>[{low,high,s}]
def Mark.cost (r : Row) : Mark→ℚ
  | .pair _ _ _ _ deal=>deal.2.2
  | .outer _ _ _=>Chain.B18Actual.TenCapChainRates.owner r
  | .axial _=>dds r
def Mark.paid (r : Row) : Mark→Bool
  | .pair x b y z s=>decide (s∈offers ∧ level r x=s.1 ∧ level r b= -s.2.1 ∧ level r y=0 ∧ level r z=0)
  | .outer x y z=>decide ((r.p=45000 ∨ r.p=50000) ∧ level r x= -(r.p:ℚ)/100000 ∧ level r y=0 ∧ level r z=0)
  | .axial s=>decide (level r s=0 ∧ r.dd≤0)
def options (r : Row) (F : Finset Tile) (t : Tile) :=
  let verts:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceLists.vertices
  let rest:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceLists.tiles (F.erase t)
  let pairs:=(verts t).flatMap fun x=>match verts (t.erase x) with
    | [y,z]=> rest.flatMap fun u=> (verts u).filterMap fun b=>
      if u.erase b=t.erase x ∧ !owner y ∧ !owner z ∧ !deep y ∧ !deep z then
        let a:=level r x
        let h:=level r b
        ((offers.find? (fun row=>row.1==max a h && row.2.1== -min a h)).map fun price=>
          if h≤a then Mark.pair x b y z price else Mark.pair b x y z price)
      else none
    | _=>[]
  let outside:=(verts t).filterMap fun x=> match verts (t.erase x) with
    | [y,z]=>if owner x then some (Mark.outer x y z) else none
    | _=>none
  let axial:=(verts t).filterMap fun s=>if t.erase s={low,high} then some (Mark.axial s) else none
  (axial++pairs++outside).filter (Mark.paid r)
def priority (t : Tile) : Nat:=
  if low∈t ∧ high∈t then 0 else if low∈t ∨ high∈t then 1 else if t.checkAny owner then 3 else 2
def assemble (r : Row) : Nat→Finset Tile→List Mark
  | 0,_=>[]
  | k+1,F=>
    let ts:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceLists.tiles F
    match (ts.mergeSort (fun f g=>decide (priority f≤priority g))).head? with
    | none=>[]
    | some t=>match (options r F t).find? (fun m=>m.faces.all (fun u=>decide (u∈F)) && decide (t∈m.faces)) with
      | none=>[]
      | some m=>m::assemble r k (F\m.faces.toFinset)
def ceiling (r : Row) (F : Finset Tile) :=
  let rows:=assemble r 22 F
  let use:=rows.flatMap Mark.faces
  if F.card=22 ∧ use.Nodup ∧ use.toFinset=F ∧ rows.all (Mark.paid r)=true then
    some ((rows.map (Mark.cost r)).sum-Stars.B18Actual.TenStarZero.floor r.x-Stars.B18Actual.TenStarZero.floor r.y)
  else none
def base (r : Row) :=Ears.B18Actual.TenEarCenterGate.plainBase+
  (if r.low=0 then 0 else (r.circle:ℚ)/1000-10/5000)
end DiskCovering.N30.Lower.B18.K10.Caps.B18Actual.TenCapChain
