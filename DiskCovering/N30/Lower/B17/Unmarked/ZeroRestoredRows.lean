module

public import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroJointGram

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.ZeroRestoredRows
open DiskCovering.N30.Lower.B17.Unmarked.ZeroRestoredPhysical DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas Leaves.K9.LeafNineTariff Exact.Certificate.CompactStream Exact.Certificate.IndexedBlocks
open scoped Fin.NatCast

structure Annulus where
  widths : List Nat
  rods : List Nat
  phases : List Int
  polygon : List Nat
  knobs : List Nat
  tie : List Int
  central : Nat
  unit : Nat
  deriving Inhabited

structure Center where
  model : Nat
  /-- Amount per unit shell-area multiplier in consecutive sorted actual face corners.
  Both integer fields are suggestion coordinates, before projection onto the 1/1024 rod grid. -/
  raw : List (Nat×Nat)
  deriving Inhabited

def readAnnulus : Reader Annulus:=fun c=>do
  let (v,c)←readMany readNat 11 c
  let (w,c)←readMany readNat 118 c
  let (d,c)←readMany readInt 17 c
  let (p,c)←readMany readNat 3 c
  let (s,c)←readMany readNat 17 c
  let (t,c)←readMany readInt 17 c
  let (a,c)←readNat c
  let (b,c)←readNat c
  return (⟨v,w,d,p,s,t,a,b⟩,c)

def readPair : Reader (Nat×Nat):=fun c=>do
  let (x,c)←readNat c
  let (y,c)←readNat c
  return ((x,y),c)

def readCenter : Reader Center:=fun c=>do
  let (m,c)←readNat c
  let (a,c)←readMany readPair 39 c
  return (⟨m,a⟩,c)

def annuli (p : Payload):=parse p (readList readAnnulus)
def centers (p : Payload):=parse p (readList readCenter)

def tick (q : ℚ) : Nat:=(q*10000).floor.toNat
def key (s : Rings.RingMesh.Motion 11) (v : Nat) := if v<11 then (s.rimEquiv.symm (v:Fin 11)).val else v
def triple (s : Rings.RingMesh.Motion 11) (t : Triangle) :=
  let v:=([key s t.1,key s t.2.1,key s t.2.2]).mergeSort
  (v.getD 0 0,v.getD 1 0,v.getD 2 0)
def corners (t : Triangle) := [t.1,t.2.1,t.2.2]
def sorted (m : Fin 664) (s : Rings.RingMesh.Motion 11) := ((Eleven.ZeroElevenBase.core m).map (triple s)).mergeSort

def scaledLegs (m : Fin 664) (s : Rings.RingMesh.Motion 11) (c : Center) (a : Annulus) : List Nat:=
  let native:=Eleven.ZeroElevenBase.core m
  let old:=(native.zipIdx.flatMap fun (t,i)=>
    (corners t).zipIdx.map fun (v,j)=>
      ((triple s t,key s v),c.raw.getD (3*i+j) (0,1)))
  a.rods++(sorted m s).flatMap (fun t=>(corners t).map fun v=>
    let (x,y):=((old.find? (fun pair=>pair.1==(t,v))).map Prod.snd).getD (0,1)
    let top:=1024*a.central*x;let den:=a.unit*y
    (2*top+den)/(2*den))

def offer (m : Fin 664) (a : Annulus) : Offer:=
  let f:=Eleven.ZeroElevenBase.fee m
  ⟨⟨a.widths,[],0,tick f.2,[],[],a.polygon⟩,a.knobs,a.tie⟩

def shifts (r : Offer) (w : List Nat) (a : Annulus) : List Int:=
  let pp:=((DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.blocks 11 r.rate).zip r.rate.prices).map fun (b,t)=>b.2*t
  let fee:=(U^2/1024)*((w.sum:ℚ)+pp.sum+6*(r.reflected.sum:ℚ))
  let lim:=(BareCollar.ChordFloor.lower-fee-1/20000-1/10^10)*(2^44:ℚ)
  let offset:=(lim.floor-a.phases.sum)/17
  a.phases.map (·+offset)

def directOrGram (v : List Nat) (fs : List Triangle) (r : Offer) (w : List Nat) (a : Annulus)
    (search : Bool := true) : Bool :=
  let prior:=shifts r w a
  let test:=fun d=>check v fs r w d
  test prior || (search && Model.ZeroJointGram.accepts
    (Classification.UnifiedKernels.HermitianBudget.charged (system v fs r w prior) ++
      Classification.UnifiedKernels.HermitianBudget.scale (-1) DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.objective) prior
        (fun proposed=>test (shifts r w {a with phases:=proposed})))

theorem chosen {v : List Nat} {fs : List Triangle} {r : Offer} {w : List Nat} {a : Annulus} {search : Bool}
    (h:directOrGram v fs r w a search=true) : ∃d,check v fs r w d=true:=by
  rcases Bool.or_eq_true_iff.mp h with paid|later
  · exact ⟨_,paid⟩
  · obtain ⟨d,paid⟩:=Model.ZeroJointGram.search_sound (Bool.and_eq_true_iff.mp later).2
    exact ⟨_,paid⟩

def paid (m : Fin 664) (s : Rings.RingMesh.Motion 11) (c : Center) (a : Annulus) (search : Bool := true) :=
  let fs:=sorted m s
  let f:=Model.ZeroMovedDisk.transformed s (eleven m)
  let weights:=scaledLegs m s c a
  let r:=offer m a
  decide (DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart.Fits 11 a.widths fs f) &&
    directOrGram a.widths fs r weights a search

end DiskCovering.N30.Lower.B17.Unmarked.ZeroRestoredRows
