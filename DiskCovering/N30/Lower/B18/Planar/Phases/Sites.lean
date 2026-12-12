module

public import DiskCovering.N30.Lower.B18.Planar.Phases.Paths
public import DiskCovering.N30.Lower.B18.K9.Shell.Balanced.Atlas
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseSites
open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseBounds DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseLines

/-- Lookup of a shared tangent by its exact integer argument. Every support is
checked against the named certified samples, including both concave endpoints. -/
def names (d : Array Four.B18Actual.FourData.Sample) : Std.HashMap Nat Nat := Id.run do
  let mut result : Std.HashMap Nat Nat:={}
  for i in [:d.size] do
    let value:=d.getD i default
    result:=result.insert value.tick i
  return result

structure Jet where
  value : Int
  low : Int
  high : Int
  deriving Inhabited

def piLo : Int := 314159265358979323846
def piHi : Int := 314159265358979323847
def jet (s : Four.B18Actual.FourData.Sample) : Jet :=
  let p:=(4*10^12:Int)
  let a:=p*piLo*s.sinLo
  let b:=p*piLo*s.sinHi
  let c:=p*piHi*s.sinLo
  let d:=p*piHi*s.sinHi
  ⟨2*((10^14:Int)-s.cosHi)*10^12/10^14,(min (min a b) (min c d))/10^34,
    -((-(max (max a b) (max c d)))/10^34)⟩

structure Grid where
  whereAt : Std.HashMap Nat Nat
  jets : Array Jet

def grid (samples : Array Four.B18Actual.FourData.Sample) : Grid := ⟨names samples,samples.map jet⟩

def index (g : Grid) (t : Int) := g.whereAt.getD t.toNat 0
def jetAt (g : Grid) (t : Int) := g.jets.getD (index g t) default

def line (g : Grid) (lo hi site : Int) : Line :=
  let slope:=(jetAt g (site%1000000)).low
  let top:=min 250000 hi
  let bot:=max 250000 lo
  let t:=min (max site lo) top
  let j:=jetAt g t
  let al:=j.low-slope
  let ah:=j.high-slope
  let a:=min (min (al*(lo-t)) (al*(top-t))) (min (ah*(lo-t)) (ah*(top-t)))
  let tangent:=1000000*j.value-slope*t+a
  let endpoints:=min (1000000*(jetAt g bot).value-slope*bot) (1000000*(jetAt g hi).value-slope*hi)
  let base:=if lo>top then endpoints else if bot>hi then tangent else min tangent endpoints
  ⟨lo,hi,slope,base,if lo≤top then index g t else 0,
    if bot≤hi then index g bot else 0,if bot≤hi then index g hi else 0⟩

inductive Tree where
  | leaf (sites : Array Int) (dual : Array Int)
  | fork (at_ : Chord) (tick_ : Int) (left right : Tree)
  deriving Inhabited

def leaf (sites dual : String) : Tree :=
  .leaf (DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseTree.integer sites).toArray (DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseTree.integer dual).toArray

structure Built where
  lines : Array Line
  tree : DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseTree.Tree
  deriving Inhabited

/-- Compile a phase tree from the sparse positive-conductance sites on each leaf.
The output indices point into its actual affine line array, in increasing arc order. -/
def build (g : Grid) (k : Chord→Nat) : Tree→Matrix→Array Line→Built
  | .leaf sites dual,M,pool=>Id.run do
    let mut quotes:=pool
    let mut codes:=#[]
    let mut index_:=0
    for a in List.finRange 153 do
      if k a=0 then codes:=codes.push 0
      else
        codes:=codes.push quotes.size
        quotes:=quotes.push (line g (lower M a) (upper M a) (sites.getD index_ 0))
        index_:=index_+1
    return ⟨quotes,.leaf ⟨codes,dual⟩⟩
  | .fork a t left right,M,pool=>
    let l:=build g k left (add M ⟨a,lower M a,t⟩) pool
    let r:=build g k right (add M ⟨a,t,upper M a⟩) l.lines
    ⟨r.lines,.fork a t l.tree r.tree⟩

structure Price where
  paths : List DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhasePaths.Path
  box : List Window
  tree : Tree
  deriving Inhabited

def terms (g : Grid) (p : Price) :=
  let tbl:=DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseRods.conductTable (DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhasePaths.wires (DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhasePaths.normalized p.paths))
  build g (fun a => tbl.getD a.val 0) p.tree (DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhasePaths.initial start p.box) #[]

def net (g : Grid) (p : Price) : DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhasePaths.Network :=
  ⟨p.paths,p.box,(terms g p).tree⟩

def approved (samples : Array Four.B18Actual.FourData.Sample) (g : Grid) (p : Price) :=
  let t:=terms g p
  t.lines.all (fast samples) && DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhasePaths.paid t.lines ⟨p.paths,p.box,t.tree⟩

def attaches (rows : List (List Nat)) (p : Price) :=
  DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhasePaths.realPaths rows p.paths && DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhasePaths.windowsOK rows p.box

noncomputable section

theorem excluded {n : Nat} {V : RadialStrictVoronoiCover n radius} {rows : List (List Nat)}
    (F : Lenses.B18Actual.LensWindows.Frame V.rho rows) (samples : Array Four.B18Actual.FourData.Sample)
    (bound : ∀i : Fin samples.size,(atSample samples[i]).check=true)
    (g : Grid) (p : Price) (paid : approved samples g p=true) (fit : attaches rows p=true) : False := by
  obtain ⟨lines,money⟩:=Bool.and_eq_true_iff.mp paid
  apply DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhasePaths.excluded (V:=V) F (terms g p).lines _ (net g p) money fit
  intro i t lo hi
  exact supported samples bound _ (Array.all_eq_true.mp lines i.val i.isLt) t ⟨lo,hi⟩

end

def readPathCS : Exact.Certificate.CompactStream.Reader DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhasePaths.Path := fun c => do
  let (u, c) ← Exact.Certificate.CompactStream.readNat c
  let (v, c) ← Exact.Certificate.CompactStream.readNat c
  let (d, c) ← Exact.Certificate.CompactStream.readNat c
  let (w, c) ← Exact.Certificate.CompactStream.readNat c
  return (⟨u, v, d, w⟩, c)

def readWindowCS : Exact.Certificate.CompactStream.Reader Window := fun c => do
  let (a, c) ← Exact.Certificate.CompactStream.readNat c
  let (lo, c) ← Exact.Certificate.CompactStream.readInt c
  let (hi, c) ← Exact.Certificate.CompactStream.readInt c
  if h : a < 153 then
    return (⟨⟨a, h⟩, lo, hi⟩, c)
  else
    none

def readTreeCS : Nat → Exact.Certificate.CompactStream.Reader Tree
  | 0, _ => none
  | fuel + 1, c => do
    let (tag, c) ← Exact.Certificate.CompactStream.readNat c
    if tag == 0 then
      let (sites, c) ← Exact.Certificate.CompactStream.readArray Exact.Certificate.CompactStream.readInt c
      let (dual, c) ← Exact.Certificate.CompactStream.readArray Exact.Certificate.CompactStream.readInt c
      return (.leaf sites dual, c)
    else
      let (a, c) ← Exact.Certificate.CompactStream.readNat c
      let (t, c) ← Exact.Certificate.CompactStream.readInt c
      let (l, c) ← readTreeCS fuel c
      let (r, c) ← readTreeCS fuel c
      if h : a < 153 then
        return (.fork ⟨a, h⟩ t l r, c)
      else
        none

def readPriceCS (fuel : Nat) : Exact.Certificate.CompactStream.Reader Price := fun c => do
  let (ps, c) ← Exact.Certificate.CompactStream.readList readPathCS c
  let (bx, c) ← Exact.Certificate.CompactStream.readList readWindowCS c
  let (tr, c) ← readTreeCS fuel c
  return (⟨ps, bx, tr⟩, c)

def decodePrices (p : Exact.Certificate.CompactStream.Payload) : List Price :=
  (Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList (readPriceCS (p.size + 1)))).getD []

end DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseSites
