module

public import DiskCovering.N28.Lower.B17.K10.Orientation
public import DiskCovering.N28.Lower.Classification.PatchBits

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K10.TenBodies
open Root (upperRadius)
open DiskCovering.N28.Lower.B17.K10.TenChart Exact.Certificate.CompactData Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open Classification.AnnularReading
open scoped BigOperators

abbrev Triangle:=Node×Node×Node
structure Body where
  key : Nat
  faces : List Triangle
deriving Inhabited, DecidableEq

def readNode : Reader Node:=fun c=>do
  let (i,c)←readNat c
  if h:i<11 then return (⟨i,h⟩,c) else none
def readTriangle : Reader Triangle:=fun c=>do
  let (a,c)←readNode c
  let (b,c)←readNode c
  let (d,c)←readNode c
  return ((a,b,d),c)
def readBody : Reader Body:=fun c=>do
  let (key,c)←readNat c
  let (ts,c)←readList readTriangle c
  return (⟨key,ts⟩,c)
def readIndex : Reader (Nat×Nat):=fun c=>do
  let (key,c)←readNat c
  let (v,c)←readNat c
  return ((key,v),c)

def place (flip : Bool) (t : Fin 10) (i : Node) : Node :=
  if h:i.val<10 then shell (if flip then t-⟨i.val,h⟩ else t+⟨i.val,h⟩) else 10

def image (B : Body) (flip : Bool) (t : Fin 10) : Finset Tile:=
  (B.faces.map (fun (a,b,c)=>({place flip t a,place flip t b,place flip t c}:Tile))).toFinset

def code (X : Finset Tile):Nat:=∑ f∈X,(1:Nat) <<< (∑ i∈f,Nat.choose i.val ((f.filter (fun j => j < i)).card+1))

def lookupKey (bs : Array Body) (ix : Std.HashMap Nat Nat) (k : Nat) : Option (Body×Bool×Fin 10):=do
  let v←ix[k]?
  let b←bs[v/20]?
  return (b,v%20≥10,Fin.ofNat 10 v)

def lookup (bs : Array Body) (ix : Std.HashMap Nat Nat) (X : Finset Tile):=lookupKey bs ix (code X)

def valid (bs : Array Body) (ix : Std.HashMap Nat Nat) (X : Finset Tile):Bool:=
  (lookup bs ix X).any (fun (b,r,t)=>decide (image b r t=X))

def accepted (bs : Array Body) (ix : Std.HashMap Nat Nat) (X : Finset Tile) :=
  !(DiskCovering.N28.Lower.B17.K10.TenChart.space.closed X && decide (4≤Classification.OneDeepPatch.internal X 10 ∧ Classification.OneDeepPatch.internal X 10≤8)) ||
    (valid bs ix X && decide (DiskCovering.N28.Lower.B17.K10.TenOrientation.Balanced X))

theorem extract (bs : Array Body) (ix : Std.HashMap Nat Nat) {X : Finset Tile} (v : valid bs ix X=true) :
    ∃ b∈bs.toList,∃ r t,image b r t=X :=by
  cases h:ix[code X]? with
  | none=>simp [valid,lookup,lookupKey,h] at v
  | some n=>
    cases b:bs[n/20]? with
    | none=>simp [valid,lookup,lookupKey,h,b] at v
    | some body=>
      have equal : image body (decide (n%20≥10)) (Fin.ofNat 10 n)=X:=by simpa [valid,lookup,lookupKey,h,b] using v
      have mem : body∈bs:=Array.mem_of_getElem? b
      exact ⟨body,by simpa using mem,_,_,equal⟩

def exhaustive (bs : Array Body) (ix : Std.HashMap Nat Nat) : Bool :=
  let p := Classification.OneDeepPatch.Fast.build space
  Classification.OneDeepPatch.Fast.run space p (accepted bs ix) 10 ∅ ⟨p.waiting,p.free⟩

noncomputable section
open scoped Classical
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}

theorem actual (bs : Array Body) (ix : Std.HashMap Nat Nat) (cert : exhaustive bs ix=true)
    (h17 : C.count=17) (h10 : A.rim.size=10) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (deg : 4≤(neighbors d A.root.val).card ∧ (neighbors d A.root.val).card≤8)
    {rev : Bool} (S : Reading 10 A.rim.size rev) (D : deepSites d={A.root.val}) :
    valid bs ix (Classification.OneDeepPatch.chart S D).patch=true ∧ DiskCovering.N28.Lower.B17.K10.TenOrientation.Balanced (Classification.OneDeepPatch.chart S D).patch := by
  let X := (Classification.OneDeepPatch.chart S D).patch
  have R := DiskCovering.N28.Lower.B17.K10.TenChart.represents S D h10 hu hn
  have pass := Classification.OneDeepPatch.Fast.sound space R (accepted bs ix) (by rw [DiskCovering.N28.Lower.B17.K10.TenChart.count S D h17 h10]; exact cert)
  have m := DiskCovering.N28.Lower.B17.K10.TenChart.degree S D
  have range : 4≤Classification.OneDeepPatch.internal X 10 ∧ Classification.OneDeepPatch.internal X 10≤8 := by rw [m]; exact deg
  have yes : valid bs ix X=true ∧ decide (DiskCovering.N28.Lower.B17.K10.TenOrientation.Balanced X)=true := by
    have closed : DiskCovering.N28.Lower.B17.K10.TenChart.space.closed X = true := space.closed_of_represents R
    change accepted bs ix X = true at pass
    unfold accepted at pass
    rw [closed, decide_eq_true range] at pass
    exact Bool.and_eq_true_iff.mp pass
  exact ⟨yes.1,of_decide_eq_true yes.2⟩

end
end DiskCovering.N28.Lower.B17.K10.TenBodies
