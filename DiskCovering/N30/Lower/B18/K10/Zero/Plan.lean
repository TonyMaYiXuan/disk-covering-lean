module

public import DiskCovering.N30.Lower.B18.K10.FaceLists
public import DiskCovering.N30.Lower.B18.K10.Zero.Cost
public import DiskCovering.N30.Lower.B18.K10.Zero.Cells
public import DiskCovering.N30.Lower.B18.K10.Pairs.Receivers

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Zero.B18Actual.TenZeroPlan
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry DiskCovering.N30.Lower.B18.K10.Zero.B18Actual.TenZeroMount

def rate (q v : ℚ) : Site→ℚ
  | .inl _=> -1/2
  | .inr (.inl _)=>0
  | .inr (.inr false)=>q
  | .inr (.inr true)=>v

inductive Atom where
  | one (x y z : Site) (r : ℚ×ℚ)
  | pair (x a y z : Site) (r : ℚ×ℚ×ℚ)
  | corner (z : Corner) (r : ℚ×ℚ)

def Atom.cells : Atom→List Tile
  | .one x y z _=>[{x,y,z}]
  | .pair x a y z _=>[{x,y,z},{a,y,z}]
  | .corner z _=>(List.finRange 4).map z.row

def Atom.fare (q v : ℚ) : Atom→ℚ
  | .one _ y _ r=>r.2+((⌈1000000*rate q v y*Pairs.B18Actual.TenPairAxis.πend (rate q v y)⌉:Int):ℚ)/1000000
  | .pair _ _ _ _ r=>r.2.2
  | .corner _ r=>r.2+1.277634

def Atom.valid (q v : ℚ) (F : Finset Tile) : Atom→Bool
  | .one x y z r=>decide (r∈DiskCovering.N30.Lower.B18.K10.Zero.B18Actual.TenZeroCells.singles ∧ rate q v x=rate q v y+r.1 ∧ rate q v z=rate q v y)
  | .pair x a y z r=>decide (r∈DiskCovering.N30.Lower.B18.K10.Zero.B18Actual.TenZeroCells.pairs ∧ rate q v x=r.1 ∧ rate q v a= -r.2.1 ∧ rate q v y=0 ∧ rate q v z=0)
  | .corner z r=>z.valid F && decide (r∈DiskCovering.N30.Lower.B18.K10.Zero.B18Actual.TenZeroRates.rates ∧ rate q v z.hub=0 ∧ rate q v (z.link 0)=r.1 ∧
      rate q v (z.link 1)=0 ∧ rate q v (z.link 2)= -1/2 ∧ rate q v (z.link 3)=0)

def surfaceAtoms (q v : ℚ) (F : Finset Tile) :=
  let edges:=(DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceLists.tiles F).flatMap fun t=>(DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceLists.vertices t).flatMap fun x=>
    match DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceLists.vertices (t.erase x) with
    | [y,z]=>if rate q v y=0 ∧ rate q v z=0 then (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceLists.tiles (F.erase t)).flatMap fun s=>(DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceLists.vertices s).filterMap fun b=>
        if s.erase b≠t.erase x then none else
          (DiskCovering.N30.Lower.B18.K10.Zero.B18Actual.TenZeroCells.pairs.find? (fun r=>r.1==rate q v x && r.2.1== -rate q v b)).map (Atom.pair x b y z)
      else []
    | _=>[]
  let faces:=(DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceLists.tiles F).flatMap fun t=>(DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceLists.vertices t).filterMap fun x=>
    match DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceLists.vertices (t.erase x) with
    | [y,z]=>if rate q v y=rate q v z then
        (DiskCovering.N30.Lower.B18.K10.Zero.B18Actual.TenZeroCells.singles.find? (fun r=>r.1==rate q v x-rate q v y)).map (Atom.one x y z)
      else none
    | _=>none
  edges++faces

def atoms (q v : ℚ) (F : Finset Tile) (W : Word) :=
  let caps:=(List.finRange 10).flatMap fun i=>if steps W i=0 then
    ((List.finRange 10).map shell++([Sum.inr (Sum.inr false),Sum.inr (Sum.inr true)] : List Site)).filterMap fun x=>
      let z:=receiver W i x
      (DiskCovering.N30.Lower.B18.K10.Zero.B18Actual.TenZeroRates.rates.find? (fun t=>t.1==rate q v x)).bind fun r=>
        let a:=Atom.corner z r
        if a.valid q v F then some a else none
    else []
  caps++surfaceAtoms q v F

structure Choice where
  row : Atom
  mask : Nat
  cost : ℚ

abbrev Offer := ℚ×List Atom
abbrev Cache := Std.HashMap Nat (Option Offer)

def mask (all : List Tile) (s : Finset Tile) :=
  all.zipIdx.foldl (fun acc (t,i)=>if t∈s then acc+2^i else acc) 0

def compose (q v : ℚ) (F : Finset Tile) (options : List Atom) :=
  let fs:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceLists.tiles F
  let choices:=options.map (fun a=>(⟨a,mask fs a.cells.toFinset,a.fare q v⟩:Choice))
  (List.range fs.length).map (fun i=>choices.filter (fun c=>c.mask.testBit i)) |>.toArray

/-- Every selected atom removes a remaining face. A state stores the cheapest
complete partition of those faces, and the independent final check tests that partition. -/
def search (book : Array (List Choice)) : Nat→Nat→StateM Cache (Option Offer)
  | 0,rem=>pure (if rem=0 then some (0,[]) else none)
  | n+1,rem=>do
    if rem=0 then return some (0,[])
    if let some previous:=(←get)[rem]? then return previous
    let mut best : Option Offer:=none
    if let some i:=(List.range book.size).find? rem.testBit then
      for use in book.getD i [] do
        if (rem &&& use.mask)=use.mask then
          if let some (paid,rows)←search book n (rem ^^^ use.mask) then
            let value:=use.cost+paid
            if !(best.any (fun prior=>decide (prior.1≤value))) then best:=some (value,use.row::rows)
    modify (fun old=>old.insert rem best)
    return best

def accept (q v : ℚ) (F : Finset Tile) (limit : ℚ) (rows : List Atom) :=
  let all:=rows.flatMap Atom.cells
  decide (all.Nodup ∧ all.toFinset=F ∧ ((rows.map (Atom.fare q v)).sum)<limit) && rows.all (Atom.valid q v F)

def floor (W : Word) (q v : ℚ) := (8.09+q+v)*(2*3.141592)-18*1.5968+(Degrees.B18Actual.TenDegreeScore.score W:ℚ)/10000

def rates : List (ℚ×ℚ):=[(0.2,0),(0.2,0.2),(0.4,0.4),(0.27,0.27),(0.43,0.43),(0.65,0.65),
  (0.43,0),(0,0.43),(0.66,0),(0,0.66),(0,-0.83)]

def attempt (W : Word) (F : Finset Tile) (r : ℚ×ℚ) :=
  let maxCost:=floor W r.1 r.2
  let book:=atoms r.1 r.2 F W
  let options:=compose r.1 r.2 F book
  ((search options F.card (2^F.card-1) {}).1).any (fun z=>accept r.1 r.2 F maxCost z.2)

def blocked (C : Finset Tile) (W : Word) :=
  let F:=retained (Stars.B18Actual.TenStarBudget.region C W)
  (List.finRange 10).any (fun i=>decide (steps W i=0 ∧ (C.filter (fun t=>shell i∈t)).card=2)) &&
    rates.any (attempt W F)

end DiskCovering.N30.Lower.B18.K10.Zero.B18Actual.TenZeroPlan
