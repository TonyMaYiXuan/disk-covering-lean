module

public import DiskCovering.N24.Lower.B14.StressTerminal
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N24.Lower.B14.AnnularPacket
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B14.StressTerminal Exact.Certificate.CompactStream DiskCovering.N24.Lower.B14.NoAttachment DiskCovering.N24.Lower.B14.PlacedStress

structure Ticket where
  size : ℕ
  digits : ℕ
  ear : ℕ
  stress : Fin 1439

def read : Reader Ticket := fun c=>do
  let (k,c) ← readNat c
  let (w,c) ← readNat c
  let (e,c) ← readNat c
  let (s,c) ← readNat c
  if h : s<1439 then return (⟨k,w,e,⟨s,h⟩⟩,c) else none

def decode (p : Payload) := parse p (readList read)

def Ticket.word (t : Ticket) : List ℕ := List.ofFn (fun i : Fin t.size=>(t.digits/4^i.val)%4)

def code (a b c : ℕ) : ℕ :=
  let low := min a (min b c)
  let high := max a (max b c)
  (low*24+(a+b+c-low-high))*24+high

def Ticket.stripFaces (t : Ticket) (s h : ℕ) : List ℕ :=
  let start := (t.word.take s).sum
  let a := (start+h)%14
  let b := (start+(h+1))%14
  let c := (start+(h+2))%14
  if t.ear=b+1 then [code a b c,code a c (14+s)]
  else if t.ear=a+1 then [] else [code a b (14+s)]

/-- The ticket describes an integer annulus by its cyclic advance word
and an optional ear midpoint. Every group key is checked against these
regenerated original faces. -/
def Ticket.faces (t : Ticket) : List ℕ := (List.range t.size).flatMap (fun s=>
  let start := (t.word.take s).sum
  let v := 14+s
  let head := code (start%14) (14+(s+t.size-1)%t.size) v
  head :: (List.range (t.word.getD s 0)).flatMap (t.stripFaces s))

def Ticket.check (t : Ticket) :=
  (((decide ((t.size=8 ∨ t.size=9) ∧ t.word.sum=14 ∧ t.ear≤14) &&
    (decide (t.ear=0) || (List.range t.size).any (fun s =>
      (List.range (t.word.getD s 0-1)).any (fun h =>
        decide (((t.word.take s).sum+h+1)%14+1=t.ear))))) &&
    (List.range t.size).all (fun s => (List.range (t.word.getD s 0)).all (fun h =>
      decide (((t.word.take s).sum+h+1)%14+1=t.ear → h+2≤t.word.getD s 0)))) &&
  decide ((row t.stress).word=t.word)) && valid (row t.stress) t.size t.faces

noncomputable section

theorem Ticket.sound (t : Ticket) (ok : t.check=true) {R : ℝ} (D : RadialStrictVoronoiCover 24 R)
    (C : CentralGeometry D) (hs : t.size=C.rim.size) (hb : D.B=14)
    (hm : D.m=24) (ha : (outerNonowners C).card=0) (hr : D.rho≤comparisonRadius)
    (P : Placement D C) (L : Labels D C P.O P.S) (actual : ∀ a∈t.faces,a∈source D C L) : False :=
  DiskCovering.N24.Lower.B14.StressTerminal.sound D C t.stress hs hb hm ha hr P L t.faces actual (Bool.and_eq_true_iff.mp ok).2

end
end DiskCovering.N24.Lower.B14.AnnularPacket
