module

public import DiskCovering.N30.Lower.B18.K10.Single.Witness

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleIndex
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleWitness DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry Caps.B18Actual.CapRodPrice

/-- A price remains certified when retrieved from a finite index, even if several
registrations have the same relative positions of their shell-boundary owners. -/
structure Choice where
  price : Packet
  valid : accepts price=true
  q : Frame
  owner : Nat

abbrev Bucket := Std.HashMap Nat (List Choice)
abbrev Index := Std.HashMap (Bool × List Nat) Bucket

def relative (xs : List Nat) :=
  let o:=xs.headD 0
  xs.foldl (fun k v=>18*k+(v+18-o)%18) 0

def join (f : List Nat) : Option (Nat × Nat) := match f.mergeSort (·≤·) with
  | [o,s,t]=>if 18≤o ∧ o<36 ∧ 36≤s ∧ t<46 then
      if t=s+1 then some (s-36,o-18) else if s=36 ∧ t=45 then some (9,o-18) else none
    else none
  | _=>none

def register (C : Finset Tile) (p : Packet) (ok : accepts p=true) (book : Index) : Index:=Id.run do
  let needs:=(List.range 40).map (fun i=>charged p ⟨0,false,false⟩ (48+i))
  let inside:=needs.filter (fun row=>2≤row.length && row.all (36≤·))
  let mixed:=needs.filter (fun row=>row.length==3 && row.any (·<36))
  let mut out:=book
  for back in [false,true] do
    let center:=Terminal.B18Actual.TenTerminalGate.core (mount 0 back) C
    for s in List.finRange 10 do
      for swap in [false,true] do
        let q:Frame:=⟨s,false,swap⟩
        if inside.all (fun row=>center.any (fun t=>row.all (fun v=>t.contains (site q v)))) then
          let joins:=((mixed.filterMap (fun row=>join (row.map (site q)))).mergeSort (·≤·))
          if !joins.isEmpty then
            let header:=(back,joins.map Prod.fst)
            let owners:=joins.map Prod.snd
            let key:=relative owners
            let bits:=out.getD header {}
            let item:Choice:=⟨p,ok,q,owners.headD 0⟩
            out:=out.insert header (bits.insert key (item::bits.getD key []))
  return out

def prepare (pool : Terminal.B18Actual.TenTerminalRead.Block) (C : Finset Tile) : Index:=
  let rec go (b : Index) : (xs : List Packet) → xs.all accepts = true → Index
    | [], _ => b
    | p :: ps, h =>
      let ⟨hp, hps⟩ := Bool.and_eq_true_iff.mp h
      go (register C p hp b) ps hps
  go {} pool.val pool.property

/-- Owner at the end of the actual increasing rim edge, in the chart with owner origin zero. -/
def addresses (word : List Nat) (back : Bool) : Array Nat:=
  let marks:=((word.scanl (·+·) 0).map (·%18)).toArray
  (List.range 10).toArray.map (fun i=>if back then (18-marks.getD ((10-i)%10) 0)%18 else marks.getD (i+1) 0)

def applies (C : Finset Tile) (w : Word) (back : Bool) (base : Nat) (v : Choice) : Bool:=
  let j:=Fin.ofNat 18 (if back then v.owner+18-base else base+18-v.owner)
  let m:=mount j back
  let fs:=Terminal.B18Actual.TenTerminalGate.ring m C w
  DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.fits m.q (if back then Caps.B18Actual.CapMirror.faces fs else fs) (Stars.B18Actual.TenStarBudget.region C w) && fast v.price v.q fs

def hitList (groups : List ((Bool × List Nat) × Bucket)) (C : Finset Tile) (r : Fans.B18Actual.FanChart.Ring) : Bool:=
  r.ear.isNone && Id.run do
    let front:=addresses r.steps false
    let back:=addresses r.steps true
    return groups.any fun group=>
      let (rev,positions):=group.1
      let origins:=if rev then back else front
      let addr:=positions.map (fun i=>origins.getD i 0)
      (group.2.getD (relative addr) []).any (applies C (Fans.B18Actual.FanChart.word r) rev (addr.headD 0))

def hit (book : Index) (C : Finset Tile) (r : Fans.B18Actual.FanChart.Ring) : Bool:=
  hitList book.toList C r

noncomputable section
open scoped Classical
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification DiskCovering.Geometry.CentralPatch.CentralRootBlock
variable {ρ : ℝ} (M : StrictModel ρ)
variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "W" => originalWord M T.P T.ten T.whole
local notation "R" => Planar.B18Actual.MeasuredRing.measured W T.tag

include hb in
theorem physical (hm : M.diagram.m=30) (C : Finset Tile) (id : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (book : Index) : hit book C R=false:=by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨_,matched⟩:=Bool.and_eq_true_iff.mp yes
  obtain ⟨g,_,opts⟩:=List.any_eq_true.mp matched
  obtain ⟨v,_,cert⟩:=List.any_eq_true.mp opts
  obtain ⟨fit,rods⟩:=Bool.and_eq_true_iff.mp cert
  exact DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleWitness.physical M T hb hm C id v.price v.valid v.q _ fit rods

end
end DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleIndex
