module

public import DiskCovering.Energy.Graph.PhysicalGramSound
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B17.K11.Star.ElevenLow
open Energy.Graph.IntegerGram

abbrev Key := Fin 6
abbrev Node := Fin 9

def degree (k : Key) := 4+k.val
def coefficient (k : Key) : ℕ := match k.val with
  | 0=>25001 | 1=>34410 | 2=>43302 | 3=>51914 | 4=>60356 | _=>68687

def named {k : Key} (i : Fin (degree k)) : Node := ⟨i.val,by have hi : i.val<4+k.val:=i.isLt;have lim:=k.isLt;omega⟩
def cycle (k : Key) : List (Energy.Graph.Physical.Edge 9) :=
  (List.finRange (degree k)).map fun i=>(named (k:=k) i,named (k:=k) (finRotate _ i))

def edgeForm (k : Key) (e : Energy.Graph.Physical.Edge 9) : Form 18 :=
  Energy.Graph.Physical.rod (e,coefficient k) ++ scale (-100000) (Energy.Graph.Physical.turn e)
def form (k : Key) : Form 18 := (cycle k).flatMap (edgeForm k) ++ Energy.Graph.Physical.diagonal (n := 9) (0, 100000)

structure Row where
  key : Key
  scaleSq : ℤ
  columns : List (Energy.Graph.IntegerGram.Vector 18)

abbrev Parser (α : Type) := StateT Exact.Certificate.CompactStream.Cursor Option α

def finite {n : ℕ} (u : ℕ) : Exact.Certificate.CompactStream.Reader (Fin n) := fun c=>
  if h:u<n then some (⟨u,h⟩,c) else none

def readEntry : Parser (Entry 18) := do
  let i : Fin 18 ← finite (←Exact.Certificate.CompactStream.readNat)
  return (i,←Exact.Certificate.CompactStream.readInt)

def readRow : Parser Row := do
  let k : Key←finite (←Exact.Certificate.CompactStream.readNat)
  let bits←Exact.Certificate.CompactStream.readNat
  if bits>48 then
    (fun _=>none : Parser Row)
  else
    let cols ← Exact.Certificate.CompactStream.readList (Exact.Certificate.CompactStream.readList readEntry)
    return ⟨k,2^(2*bits),cols⟩

def decode (p : Exact.Certificate.CompactStream.Payload) := Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList readRow)
def valid (r : Row) := Energy.Graph.IntegerGram.check r.scaleSq (form r.key) r.columns
def accept (p : Exact.Certificate.CompactStream.Payload) : Bool := match decode p with
  | none=>false
  | some rs=>decide (rs.map Row.key=List.finRange 6) && rs.all valid

theorem checked (p : Exact.Certificate.CompactStream.Payload) (ok : accept p=true) (k : Key) :
    ∃r : Row,r.key=k ∧ valid r=true:=by
  cases h:decode p with
  | none=>simp [accept,h] at ok
  | some rs=>
    obtain ⟨idx,all⟩:=Bool.and_eq_true_iff.mp (by simpa only [accept,h] using ok)
    have along : k∈rs.map Row.key:=(of_decide_eq_true idx).symm ▸ List.mem_finRange k
    obtain ⟨r,mem,e⟩:=List.mem_map.mp along
    exact ⟨r,e,List.all_eq_true.mp all r mem⟩

end DiskCovering.N30.Lower.B17.K11.Star.ElevenLow
