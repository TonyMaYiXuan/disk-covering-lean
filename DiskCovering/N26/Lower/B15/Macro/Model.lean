module

public import DiskCovering.N26.Lower.Classification.UniformTransport
public import DiskCovering.N26.Lower.Classification.AnchorFunctional
public import DiskCovering.N26.Lower.Candidate.ActualRootAngles
public import DiskCovering.N26.Lower.Exact.Kernels.AreaPrice
public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.Exact.Interval.RationalTrig50

@[expose] public section

namespace DiskCovering.N26.Lower.B15.Macro.Residual.B15Macro
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N26.Lower.Classification DiskCovering.N26.Lower.Candidate DiskCovering.N26.Lower.Exact.Kernels.AreaPrice Exact.Certificate.CompactStream DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators

abbrev Pin := Fin 15
abbrev Slot := Fin 16
abbrev Vertex := Fin 57

def pinIx (i : Pin) : Vertex := ⟨42+i.val,by omega⟩
def siteIx (j : Center) : Vertex := ⟨16+j.val,by omega⟩
def faceIx (j : Slot) : Vertex := ⟨j.val,by omega⟩
def centerOf (j : Nat) : Center := ⟨j%26,by omega⟩

/-- One entry per SSO boundary face. Extra indices identify a genuine rim chord
or three original inward faces with the same deep site. -/
structure Pattern where
  word : List Nat
  kind : Nat
  indices : List Nat
  deriving DecidableEq, Inhabited

def advanceBefore (w : List Nat) : Nat → Nat
  | 0 => 0
  | i+1 => advanceBefore w i+w[i]?.getD 0

def Pattern.faces (s : Pattern) : List (Finset Center) :=
  let k := s.word.length
  let rings := (List.range k).map fun i =>
    {centerOf ((advanceBefore s.word i)%15),centerOf (15+(i+k-1)%k),centerOf (15+i)}
  match s.kind,s.indices with
  | 1,[a,b] => rings ++ [{centerOf (15+a),centerOf (15+b)}]
  | 2,is => rings ++ is.map (fun j => {centerOf (15+j),centerOf (15+(j+1)%k),centerOf (15+k)})
  | _,_ => rings

structure Realization {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (s : Pattern) where
  arc : Pin ≃ Fin D.B
  forward : ∀ i, arc (finRotate 15 i)=D.boundary.next (arc i)
  label : Center → Fin D.m
  outer : ∀ i : Pin, label (centerOf i.val) = D.boundary.owner (arc i)
  faces : ∀ f ∈ s.faces, ∃ t : D.Face, ∀ v ∈ f, label v ∈ t.val

inductive Paid where
  | edgePin (i : Pin) (right : Bool)
  | corner (j : Slot) (v : Center)
  | norm (i : Pin) (neg : Bool)
  deriving DecidableEq

def rightSite (i : Pin) (right : Bool) := centerOf (if right then (finRotate 15 i).val else i.val)
def Paid.charge : Paid → Charge 57
  | .edgePin i b => .rod (pinIx i) (siteIx (rightSite i b))
  | .corner j v => .rod (faceIx j) (siteIx v)
  | .norm i neg => .pinUnit (pinIx i) neg

def cycleEdges : List (Vertex × Vertex) := List.ofFn fun i : Pin => (pinIx i,pinIx (finRotate 15 i))
def source : Source 57 := ⟨cycleEdges,[],[],0,0⟩
def chord (b : Bool) : ℚ := if b then 11/20 else 0
def floorPrice (b : Bool) : ℚ := if b then 3407149809/10^9 else 3027482628/10^9

structure Packet where
  pattern : Pattern
  pricedChord : Bool
  denominator : Nat
  paid : List (Nat × Paid)

def Packet.charges (p : Packet) : Prices 57 := p.paid.map fun x => (x.1,x.2.charge)
def possible (s : Pattern) : Paid → Bool
  | .corner j v => decide (v∈s.faces.getD j.val ∅)
  | _ => true

def Packet.verified (p : Packet) : Bool :=
  p.paid.all (fun x => possible p.pattern x.2) &&
  DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check source p.denominator (chord p.pricedChord) (floorPrice p.pricedChord) p.charges

def index (n : Nat) : Reader (Fin n) := fun c => do
  let (i,c) ← readNat c
  if h : i<n then return (⟨i,h⟩,c) else none

def readPaid : Reader (Nat × Paid) := fun c => do
  let (k,c) ← readNat c
  let (w,c) ← readNat c
  match k with
  | 0 | 1 => do
    let (i,c) ← index 15 c
    return ((w,.edgePin i (k==1)),c)
  | 2 => do
    let (j,c) ← index 16 c
    let (v,c) ← index 26 c
    return ((w,.corner j v),c)
  | 3 | 4 => do
    let (i,c) ← index 15 c
    return ((w,.norm i (k==4)),c)
  | _ => none

def readPacket : Reader Packet := fun c => do
  let (word,c) ← readList readNat c
  let (kind,c) ← readNat c
  let (indices,c) ← readList readNat c
  let (b,c) ← index 2 c
  let (den,c) ← readNat c
  let (p,c) ← readList readPaid c
  return (⟨⟨word,kind,indices⟩,b.val==1,den,p⟩,c)

def unpack (blob : Payload) := parse blob (readList readPacket)
def accepted (blob : Payload) : Bool :=
  match unpack blob with
  | some ps => ps.all Packet.verified
  | none => false

noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {s : Pattern} (T : Realization D s)

def pinPoint (i : Pin) := D.boundary.switch (T.arc i)

theorem pin_sum (c : Point → Point → ℝ) :
    (∑ i : Pin, c (pinPoint T i) (pinPoint T (finRotate 15 i))) =
    ∑ i, c (startPin D i) (startPin D (D.boundary.next i)) := by
  have hq (i : Pin) : pinPoint T i=startPin D (D.boundary.next (T.arc i)) :=
    D.boundary.switch_eq_next_start _
  simp_rw [hq,T.forward,(DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary)]
  exact (T.arc.sum_comp (fun i => c (startPin D (finRotate D.B i))
    (startPin D (finRotate D.B (finRotate D.B i))))).trans
    (Equiv.sum_comp (finRotate D.B) (fun i => c (startPin D i) (startPin D (finRotate D.B i))))

end
end DiskCovering.N26.Lower.B15.Macro.Residual.B15Macro
