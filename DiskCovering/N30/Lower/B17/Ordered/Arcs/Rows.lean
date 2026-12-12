module

public import DiskCovering.N30.Lower.B17.Ordered.Arcs.Meta
public import DiskCovering.N30.Lower.B17.Ordered.Catalog
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Ordered.Arcs
open Geometry.Basic (length)

open scoped BigOperators
open DiskCovering.Energy Energy.Graph
open Energy.Graph.RoundedSchurAngles (Sample)
open B18.OrderedChordEnergy (Line Transport)
abbrev Anchor := Fin 17

structure Local where
  lo : Int
  hi : Int
  slope : Int
  intercept : Int
  tangent : Sample
  left : Sample
  right : Sample
  upperPath : List Nat
  lowerPath : List Nat

def emptySample : Sample := ⟨0,⟨0,0⟩,⟨1,1⟩⟩
def emptyLocal : Local := ⟨0,0,0,0,emptySample,emptySample,emptySample,[],[]⟩

structure Row where
  id : Nat
  locals : Array Local
  moves : Array (Nat × Nat)

def Row.meta (r : Row) : Fin 41 × List Limit := metadata[r.id]?.getD (0,[])
def Row.bank (r : Row) := r.meta.1
def Row.context (r : Row) := r.meta.2
def weights (k : Fin 41) : List Nat := (priceBanks[k.val]?.getD (0,[])).2
def price (k : Fin 41) (i : Fin 136) : ℚ := ((weights k).getD i.val 0 : ℚ)/scale
def Row.localAt (r : Row) (i : Fin 136) := r.locals.getD i.val emptyLocal

def Row.line (r : Row) (i : Fin 136) : Line 17 :=
  let e := r.localAt i
  let p : Energy.Graph.RoundedSchurAngles.Piece := ⟨e.tangent,e.left,e.right⟩
  ⟨⟨src i,dst i⟩,price r.bank i,e.slope/money,e.intercept/money,wrap i,
    e.lo/turn,e.hi/turn,⟨p,p,p⟩⟩

def Row.transport (r : Row) (j : Fin r.moves.size) : Transport 17 :=
  let m := r.moves[j]
  let e := r.context.getD m.1 default
  ⟨⟨e.src,e.dst⟩,m.2/money,e.cost⟩

def Row.paths (r : Row) (i : Fin 136) : Prop :=
  let a := r.localAt i
  follow r.context (src i) a.upperPath = some (dst i,a.hi-wrap i*1000000) ∧
  follow r.context (dst i) a.lowerPath = some (src i,wrap i*1000000-a.lo)

instance (r : Row) (i : Fin 136) : Decidable (r.paths i) := by unfold DiskCovering.N30.Lower.B17.Ordered.Arcs.Row.paths; infer_instance

def checkRow (r : Row) : Bool :=
  decide (r.id<68 ∧ r.locals.size=136 ∧ (∀ i,r.paths i) ∧
    ∀ j : Fin r.moves.size, r.moves[j].1<r.context.length) &&
  (B18.OrderedChordEnergy.accepts r.line r.transport &&
    decide (radius^2 < B18.OrderedChordEnergy.paidLower r.line r.transport))

abbrev Reader (α : Type) := StateT Exact.Certificate.CompactStream.Cursor Option α

def sample : Reader Sample := do
  let t ← Exact.Certificate.CompactStream.readInt
  let sl ← Exact.Certificate.CompactStream.readInt
  let su ← Exact.Certificate.CompactStream.readInt
  let cl ← Exact.Certificate.CompactStream.readInt
  let cu ← Exact.Certificate.CompactStream.readInt
  return ⟨t/turn,⟨sl/money,su/money⟩,⟨cl/money,cu/money⟩⟩

def readLocal (ss : Array Sample) : Reader Local := do
  let a ← Exact.Certificate.CompactStream.readInt
  let b ← Exact.Certificate.CompactStream.readInt
  let m ← Exact.Certificate.CompactStream.readInt
  let c ← Exact.Certificate.CompactStream.readInt
  let x ← Exact.Certificate.CompactStream.readNat
  let y ← Exact.Certificate.CompactStream.readNat
  let z ← Exact.Certificate.CompactStream.readNat
  let p ← Exact.Certificate.CompactStream.readList Exact.Certificate.CompactStream.readNat
  let q ← Exact.Certificate.CompactStream.readList Exact.Certificate.CompactStream.readNat
  return ⟨a,b,m,c,ss.getD x emptySample,ss.getD y emptySample,ss.getD z emptySample,p,q⟩

def readRow : Reader Row := do
  let id ← Exact.Certificate.CompactStream.readNat
  let ss ← Exact.Certificate.CompactStream.readArray sample
  let ls ← Exact.Certificate.CompactStream.readMany (readLocal ss) 136
  let readMove : Reader (Nat × Nat) := do
    let source ← Exact.Certificate.CompactStream.readNat
    let destination ← Exact.Certificate.CompactStream.readNat
    return (source, destination)
  let fs ← Exact.Certificate.CompactStream.readArray readMove
  return ⟨id,ls.toArray,fs⟩

def decode (p : Exact.Certificate.CompactStream.Payload) : Option (List Row) :=
  Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList readRow)

def accepts (p : Exact.Certificate.CompactStream.Payload) (ids : List Nat) : Bool :=
  match decode p with
  | none => false
  | some rs => decide (rs.map DiskCovering.N30.Lower.B17.Ordered.Arcs.Row.id=ids) && rs.all checkRow
abbrev Checked := {l : List Row // l.all checkRow=true}

def checked (p : Exact.Certificate.CompactStream.Payload) (ids : List Nat) (h : accepts p ids=true) : Checked := by
  refine ⟨(decode p).getD [],?_⟩
  cases hr : decode p with
  | none => simp [accepts,hr] at h
  | some rs => rw [accepts,hr] at h; exact (Bool.and_eq_true_iff.mp h).2

theorem checked_ids (p : Exact.Certificate.CompactStream.Payload) (ids : List Nat) (h : accepts p ids=true) :
    (checked p ids h).val.map DiskCovering.N30.Lower.B17.Ordered.Arcs.Row.id=ids := by
  cases hr : decode p with
  | none => simp [accepts,hr] at h
  | some rs =>
    have hp:=h
    rw [accepts,hr] at hp
    simpa [checked,hr] using (of_decide_eq_true (Bool.and_eq_true_iff.mp hp).1 : rs.map DiskCovering.N30.Lower.B17.Ordered.Arcs.Row.id=ids)

noncomputable def arcEnergy (k : Fin 41) (x : Anchor→ℝ) : ℝ :=
  ∑ i : Fin 136, Energy.Graph.RoundedSchurAngles.energy (price k i) (x (dst i)-x (src i)+wrap i)

theorem leaf_lower (r : Row) (hh : checkRow r=true) (x : Anchor→ℝ) (hx : Allows r.context x) :
    (radius : ℝ)^2 < arcEnergy r.bank x := by
  obtain ⟨hf,hh⟩ := Bool.and_eq_true_iff.mp hh
  obtain ⟨hl,hb⟩ := Bool.and_eq_true_iff.mp hh
  obtain ⟨_,_,hp,hm⟩ := of_decide_eq_true hf
  have bounds (i : Fin 136) : ((r.line i).lo : ℝ) ≤ B18.OrderedChordEnergy.physicalTurn x (r.line i) ∧
      B18.OrderedChordEnergy.physicalTurn x (r.line i) ≤ ((r.line i).hi : ℝ) := by
    have hu := follow_sound r.context x hx _ _ _ _ (hp i).1
    have hd := follow_sound r.context x hx _ _ _ _ (hp i).2
    dsimp [DiskCovering.N30.Lower.B17.Ordered.Arcs.Row.line,B18.OrderedChordEnergy.physicalTurn,turn] at *
    push_cast at *
    constructor <;> linarith
  have tcost (j : Fin r.moves.size) : x (r.transport j).arc.dst-x (r.transport j).arc.src ≤
      ((r.transport j).cost : ℝ) := by
    have h := hm j
    have he : r.context.getD r.moves[j].1 default∈r.context := by
      simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some] using
        List.getElem_mem (l := r.context) h
    exact hx _ he
  have hn := B18.OrderedChordEnergy.paid_lower r.line r.transport hl x bounds tcost
  have hstrict : (radius : ℝ)^2 < (B18.OrderedChordEnergy.paidLower r.line r.transport : ℝ) := by
    exact_mod_cast (of_decide_eq_true hb : radius^2 < B18.OrderedChordEnergy.paidLower r.line r.transport)
  exact hstrict.trans_le hn

end DiskCovering.N30.Lower.B17.Ordered.Arcs
