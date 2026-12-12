module

public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedBook

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.MarkedQuotes
open DiskCovering.N30.Lower.B17.MarkedEars.MarkedLayout DiskCovering.N30.Lower.B17.MarkedEars.MarkedRoles DiskCovering.N30.Lower.B17.MarkedEars.MarkedGram Exact.Certificate.CompactStream Exact.Certificate.IndexedBlocks

structure Quote where
  groupDen : Nat
  multipliers : Array Nat
  individual : Array Nat
  pinDen : Nat
  pin : Array Int
  deriving Inhabited

def read : Reader Quote := fun c=>do
  let (s,c)←readNat c
  let (groups,c)←readList readNat c
  let (wire,c)←readList readNat c
  let (g,c)←readNat c
  let (d,c)←readList readInt c
  return (⟨s,groups.toArray,wire.toArray,g,d.toArray⟩,c)

def priceRows (p : Payload) := parse p (readList read)
def directionRows (p : Payload) := parse p (readList (readList readNat))
def initial : Quote := ⟨1,#[],#[],1,#[]⟩

def quoteAt (w : Rings.RingMesh.Code 11) : Nat :=
  (List.finRange 11).foldl (fun a i=>(5*a+Rings.RingMesh.advance w i)%4093) 0

def weights (q : Quote) (w : Rings.RingMesh.Code 11) (fs : List Triangle) :=
  if q.individual.size=157 then q.individual else
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedRoles.weighted DiskCovering.N30.Lower.B17.MarkedEars.MarkedBook.book w fs q.groupDen q.multipliers

def applyQuote (w : Rings.RingMesh.Code 11) (fs : List Triangle) (q : Quote) : Option (Array Nat × ZRow) :=
  let wt:=weights q w fs
  let given:=if q.pin.size=17 then [q.pin.map (fun x=>x*(grid:Int)/(q.pinDen:Int))] else []
  (fit w fs DiskCovering.N30.Lower.B17.MarkedEars.MarkedBook.seed wt given).map fun d=>(wt,d)

theorem applyQuote_sound {w : Rings.RingMesh.Code 11} {fs : List Triangle} {q : Quote} {t : Array Nat × ZRow}
    (ok : applyQuote w fs q=some t) : DiskCovering.N30.Lower.B17.MarkedEars.MarkedGram.accepts w fs t.1 t.2=true := by
  let ws:=weights q w fs
  let given:=if q.pin.size=17 then [q.pin.map (fun x=>x*(grid:Int)/(q.pinDen:Int))] else []
  change (fit w fs DiskCovering.N30.Lower.B17.MarkedEars.MarkedBook.seed ws given).map (fun d=>(ws,d))=some t at ok
  cases eq:fit w fs DiskCovering.N30.Lower.B17.MarkedEars.MarkedBook.seed ws given with
  | none => simp [eq] at ok
  | some d =>
    simp only [eq,Option.map_some,Option.some.injEq] at ok
    subst t
    exact fit_sound eq

def search (w : Rings.RingMesh.Code 11) (fs : List Triangle) (source : List Quote) :=
  source.findSome? (applyQuote w fs)

theorem search_sound {w : Rings.RingMesh.Code 11} {fs : List Triangle} {source : List Quote}
    {t : Array Nat × ZRow} (h : search w fs source=some t) : DiskCovering.N30.Lower.B17.MarkedEars.MarkedGram.accepts w fs t.1 t.2=true := by
  induction source with
  | nil => simp [search] at h
  | cons q qs ih =>
    simp only [search,List.findSome?_cons] at h
    cases pq:applyQuote w fs q with
    | some val => simp only [pq,Option.some.injEq] at h;subst val;exact applyQuote_sound pq
    | none => exact ih (by simpa only [pq,search] using h)

end DiskCovering.N30.Lower.B17.MarkedEars.MarkedQuotes
