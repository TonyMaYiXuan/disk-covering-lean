module

public import DiskCovering.N29.Lower.B17.K10.SecondCircle
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas
open Geometry.Basic (length)
open DiskCovering.Exact.Certificate
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster Zero.Classification.SeventeenTen.FanLength.ZeroSource
open scoped BigOperators Classical Fin.NatCast

abbrev Shape := Fin 471
abbrev Face := Fin 12
abbrev RimIndex := Fin 10
structure Step where
  a : RimIndex
  b : RimIndex
  inner : Face
  outer : Fin 22
  deriving Inhabited, DecidableEq

structure Row where
  flags : List Bool
  omitted : Nat
  walk : List Step
  deriving Inhabited

structure Book where
  key : Shape
  rows : List Row
  deriving Inhabited

def readStep : CompactStream.Reader Step := fun c=>do
  let (q,c)←CompactStream.readNat c
  if q<26400 then
    return (⟨(q%10:Nat),((q/10)%10:Nat),((q/100)%12:Nat),(q/1200:Nat)⟩,c)
  else none

def readRow : CompactStream.Reader Row := fun c=>do
  let (n,c)←CompactStream.readNat c
  let (v,c)←CompactStream.readNat c
  let (mask,c)←CompactStream.readNat c
  let (w,c)←CompactStream.readList readStep c
  return (⟨(List.range n).map v.testBit,mask,w⟩,c)

def readBook : CompactStream.Reader Book := fun c=>do
  let (k,c)←CompactStream.readNat c
  let (rows,c)←CompactStream.readList readRow c
  if h:k<471 then return (⟨⟨k,h⟩,rows⟩,c) else none

def decode (data : CompactStream.Payload) := (CompactStream.parse data (CompactStream.readList readBook)).getD []

def corners (k : Shape) (i : Face) := verts (corner k i)
def pureFaces (k : Shape) := (List.finRange 12).filter fun f=>decide (10∉corners k f ∧ 11∉corners k f)
def hot (k : Shape) (bits : List Bool) (f : Face) := bits.getD ((pureFaces k).idxOf f) true
def sideCorners (j : Fin 22) (k : Shape) : Finset Face :=
  if j.val<12 then corners k (j.val:Nat) else let a:RimIndex:=(j.val-12:Nat)
    {Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex a,Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex (a+1)}
def cold (k : Shape) (bits : List Bool) (j : Fin 22) :=
  if j.val<12 then !(hot k bits (j.val:Nat)) else true

def discarded (r : Row) := Finset.univ.filter fun f : Face=>r.omitted.testBit f.val
def border (r : Row) (e : Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Pair) : ℤ :=
  ∑ j : Fin r.walk.length, Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.edge (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex (r.walk.get j).a) (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex (r.walk.get j).b) e
def fullBorder (e : Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Pair) : ℤ := ∑ j : RimIndex,Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.edge (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex j) (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex (j+1)) e
def chain (k : Shape) (r : Row) := decide ((∀ f∈discarded r,∀ v∈corners k f,v.val<10) ∧
  ∀ e,fullBorder e=border r e+∑ f∈discarded r,Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.cycle k f e)

def faceDirect (k : Shape) (j : RimIndex) (f : Face) :=
  (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex j,Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex (j+1))∈DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.edges (corner k f) ∧
  (10∈corners k f ∨ 11∈corners k f)
instance (k j f) : Decidable (faceDirect k j f):=by unfold faceDirect;infer_instance
def represents (r : Row) (i : Fin r.walk.length) (j : RimIndex) (f : Face) :=
  let e:=r.walk.get i
  e.a=j ∧ e.b=j+1 ∧ e.inner=f ∧ e.outer.val=j.val+12
instance (r i j f) : Decidable (represents r i j f):=by unfold represents;infer_instance

def trace (r : Row) (i : Fin r.walk.length) (n : Nat) := (finRotate r.walk.length)^[n] i
def ranges (k : Shape) (r : Row) := decide (
  (∀ j f,faceDirect k j f→∃ i,represents r i j f) ∧
  ∀ (i j : Fin r.walk.length) (h : Fin 6),0<h.val →
    (r.walk.get j).a=(r.walk.get i).a+(h.val:RimIndex) →
    ∃ l : Fin 6,l.val≤h.val ∧ r.walk.length-l.val≤10-h.val ∧ l.val≤r.walk.length ∧
      trace r i l.val=j ∧ Function.Injective (fun s : Fin l.val=>trace r i s.val))

def valid (k : Shape) (r : Row) := decide (5≤r.walk.length ∧ r.walk.length≤10 ∧
    chain k r=true ∧ ranges k r=true ∧ (r.walk.map Step.a).Nodup ∧ r.walk.map Step.b=(r.walk.map Step.a).rotate 1 ∧
    (∀ j, (r.walk.get j).b = (r.walk.get (finRotate r.walk.length j)).a) ∧
    (∀ i j : Fin r.walk.length,
       ({(r.walk.get i).a,(r.walk.get i).b}:Finset RimIndex)={(r.walk.get j).a,(r.walk.get j).b} → i=j) ∧
    (∀ e∈r.walk,e.a≠e.b) ∧
    ∀ e∈r.walk,hot k r.flags e.inner=true ∧ cold k r.flags e.outer=true ∧
      ∀ t∈[e.a,e.b],Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex t∈corners k e.inner ∧ Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex t∈sideCorners e.outer k)
def words : Nat→List (List Bool)
  | 0=>[[]]
  | n+1=>(words n).flatMap fun w=>[false::w,true::w]
theorem represented (b : List Bool) : b∈words b.length := by
  induction b with
  | nil=>simp [words]
  | cons a xs ih=>
    apply List.mem_flatMap.mpr
    refine ⟨xs,ih,?_⟩
    cases a <;> simp

def acceptable (book : Book) :=
  book.rows.all (valid book.key) &&
  (words (pureFaces book.key).length).all (fun b=>book.rows.any fun r=>decide (r.flags=b))

theorem select (x : Book) (ok : acceptable x=true) (bs : List Bool) (len : bs.length=(pureFaces x.key).length) :
    ∃ r∈x.rows,r.flags=bs ∧ valid x.key r=true := by
  obtain ⟨paid,full⟩:=Bool.and_eq_true_iff.mp ok
  have list:=represented bs
  rw [len] at list
  obtain ⟨r,hit,eq⟩:=List.any_eq_true.mp (List.all_eq_true.mp full bs list)
  exact ⟨r,hit,of_decide_eq_true eq,List.all_eq_true.mp paid r hit⟩
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas
