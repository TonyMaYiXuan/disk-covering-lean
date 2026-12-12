module

public import DiskCovering.N30.Lower.B16.Individual.HermitianSound
public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.Exact.Certificate.DecodedBlocks
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B16.Leaf.Price
open Geometry.Basic (length)
open Individual.Hermitian
open Energy.Graph.IntegerGram

abbrev Site := Fin 96
abbrev Tri := Nat × Nat × Nat
abbrev Vec := Energy.Graph.IntegerGram.Vector 96
abbrev QForm := Energy.Graph.IntegerGram.Form 192

def node (a : ℕ) : Site:=⟨a%96,Nat.mod_lt _ (by decide)⟩
def pin (a : ℕ) := node (a%16)
def own (a : ℕ) := node (16+a%16)
def leg (a b : Site) : Vec:=[(a,1),(b,-1)]
def formRod (v : Vec) (scaleBy : Int:=8) : QForm:=(⟨0,v,scaleBy⟩ : Incidence 96).form
def diag (a : Site) : QForm:=(⟨a,a,8,0⟩ : Atom 96).form
def side (a b : Site) : QForm:=(⟨a,b,0,-2⟩ : Atom 96).form
def triangle (v : Tri) : QForm:=side (node v.1) (node v.2.1) ++
  side (node v.2.1) (node v.2.2) ++ side (node v.2.2) (node v.1)
def cycle (v : Nat→Site) : QForm:=(List.range 16).flatMap fun i=>side (v i) (v (i+1))
def objective : QForm:=cycle pin ++ (List.range 16).flatMap fun i=>formRod (leg (pin i) (pin (i+1))) 1

/-- Columns use raw original witness nodes and squared lengths at the original switches.
The fields of the tag are interpreted below before any numerical matrix is accepted. -/
structure Coupon where
  code : ℕ
  a : ℕ
  b : ℕ
  price : ℤ
  deriving DecidableEq

def Coupon.form (e : Coupon) (faces : List Tri) : QForm:=
  let q:=pin e.a
  let A:=own e.a
  let B:=own (e.a+15)
  match e.code with
  | 0=>diag q
  | 1=>formRod (leg q A)
  | 2=>formRod (leg q B)
  | 3=>formRod (leg q B) ++ formRod (leg q A) (-8)
  | 4=>formRod (leg (node e.a) (node e.b))
  | 5=>formRod [(q,1),(node e.b,1),(A,-1),(B,-1)] ++ formRod (leg q A) 40
  | 6=>diag A ++ scale (-1) (diag (pin 0))
  | 7=>(faces.take 4).flatMap triangle
  | 8=>cycle own
  | 9=>cycle own ++ scale (-1) (faces.flatMap triangle)
  | 10=>scale (-1) (cycle own) ++ faces.flatMap triangle
  | _=>scale (-1) (triangle ((faces[e.a]?).getD (0,0,0)))

def triCap : ℚ:=12990382/10000000
def unitCap : ℚ:=218039432/1000000000
def floorCap : ℚ:=3365949/1000000
def den : ℤ:=1000000000000

def Coupon.bias (e : Coupon) : ℚ:=if e.code=0 then 1 else 0
def Coupon.tariff (e : Coupon) (f : ℕ) : ℚ:=match e.code with
  | 1 | 2 | 4=>1
  | 5=>6
  | 6=> -1
  | 7=>4
  | 8=>4+38*triCap
  | 9=>(42-(f:ℚ))*triCap
  | _=>0

def Coupon.legal (e : Coupon) : Bool:=decide (e.code≤11 ∧ (e.code=0 ∨ e.code=3 ∨ 0≤e.price))

structure Row where
  slots : List Nat
  faces : List Tri
  coupons : List Coupon
  bits : ℕ
  cols : List (Energy.Graph.IntegerGram.Vector 192)

def Row.word (r : Row) := r.slots.length::(r.slots ++ r.faces.flatMap fun f=>[f.1,f.2.1,f.2.2])

def bias (es : List Coupon) := (es.map fun e=>(e.price:ℚ)*e.bias).sum
def tariff (es : List Coupon) (f : ℕ) := (es.map fun e=>(e.price:ℚ)*e.tariff f).sum
def Row.form (r : Row) : QForm:=(r.coupons.flatMap fun e=>scale e.price (e.form r.faces)) ++ scale (-den) objective

def corners (f : Tri) := [f.1,f.2.1,f.2.2]

def Uses (r : Row) (e : Coupon) : Prop:=match e.code with
  | 4=> e.a<96 ∧ e.b<96 ∧ ∃ j∈List.range r.faces.length, r.slots[e.a]?=some (100+j) ∧
      e.b∈corners ((r.faces[j]?).getD (0,0,0))
  | 5=> e.a<16 ∧ e.b<96 ∧ ∃ f∈r.faces, e.b∈corners f ∧ 16+e.a∈corners f ∧
      16+(e.a+15)%16∈corners f ∧ e.b≠16+e.a ∧ e.b≠16+(e.a+15)%16
  | 11=> e.a<r.faces.length
  | _=>True

instance (r : Row) (e : Coupon) : Decidable (Uses r e):=by
  unfold Uses
  split <;> infer_instance

def localOK (r : Row) : Bool:=
  decide (r.slots.take 34=List.range 34 ∧ r.coupons.all (fun e=>decide (Uses r e))=true)

def checkRow (r : Row) : Bool:=
  decide (localOK r=true ∧ r.coupons.all Coupon.legal=true ∧
    bias r.coupons+unitCap^2*max 0 (tariff r.coupons r.faces.length)<(den:ℚ)*floorCap) &&
    DiskCovering.N30.Lower.Energy.IntegerGramSchur.checkForm 1 r.form

abbrev ReaderCS (α : Type) := StateT Exact.Certificate.CompactStream.Cursor Option α
def demandCS (b : Bool) : ReaderCS Unit := fun c=>if b then some ((),c) else none
def readTriCS : ReaderCS Tri:=do
  let a←Exact.Certificate.CompactStream.readNat
  let b←Exact.Certificate.CompactStream.readNat
  let c←Exact.Certificate.CompactStream.readNat
  demandCS (decide (a<96 ∧ b<96 ∧ c<96))
  return (a,b,c)
def readCouponCS : ReaderCS Coupon:=do
  let c←Exact.Certificate.CompactStream.readNat
  let a←Exact.Certificate.CompactStream.readNat
  let b←Exact.Certificate.CompactStream.readNat
  let p←Exact.Certificate.CompactStream.readInt
  return ⟨c,a,b,p⟩
def readRowCS : ReaderCS Row:=do
  let key←Exact.Certificate.CompactStream.readList Exact.Certificate.CompactStream.readNat
  let faces←Exact.Certificate.CompactStream.readList readTriCS
  let coupons←Exact.Certificate.CompactStream.readList readCouponCS
  return ⟨key,faces,coupons,0,[]⟩

def decode (p : Exact.Certificate.CompactStream.Payload) : Option (List Row) :=
  Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList readRowCS)

def accepts (p : Exact.Certificate.CompactStream.Payload) (ws : List (List Nat)) : Bool :=
  match decode p with
  | none=>false
  | some rows=>decide (rows.map Row.word=ws) && rows.all checkRow

abbrev Checked := {rows : List Row // rows.all checkRow=true}

def checked (p : Exact.Certificate.CompactStream.Payload) (ws : List (List Nat)) (h : accepts p ws=true) : Checked:=by
  refine ⟨(decode p).getD [],?_⟩
  cases hr : decode p with
  | none=>simp [accepts,hr] at h
  | some rows=>rw [accepts,hr] at h;exact (Bool.and_eq_true_iff.mp h).2

theorem checked_words (p : Exact.Certificate.CompactStream.Payload) (ws : List (List Nat)) (h : accepts p ws=true) :
    (checked p ws h).val.map Row.word=ws:=by
  cases hr : decode p with
  | none=>simp [accepts,hr] at h
  | some rows=>
    have H:=h
    rw [accepts,hr] at H
    simpa [checked,hr] using (of_decide_eq_true (Bool.and_eq_true_iff.mp H).1 : rows.map Row.word=ws)

def readCouponScaledCS (sc : Int) : ReaderCS Coupon:=do
  let c←Exact.Certificate.CompactStream.readNat
  let a←Exact.Certificate.CompactStream.readNat
  let b←Exact.Certificate.CompactStream.readNat
  let p←Exact.Certificate.CompactStream.readInt
  return ⟨c,a,b,p*sc⟩

def readRowScaledCS : ReaderCS Row:=do
  let scale←Exact.Certificate.CompactStream.readNat
  demandCS (decide (0<scale))
  let key←Exact.Certificate.CompactStream.readList Exact.Certificate.CompactStream.readNat
  let faces←Exact.Certificate.CompactStream.readList readTriCS
  let coupons←Exact.Certificate.CompactStream.readList (readCouponScaledCS (scale:Int))
  return ⟨key,faces,coupons,0,[]⟩

def decodeScaledCS (p : Exact.Certificate.CompactStream.Payload) : Option (List Row) :=
  Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList readRowScaledCS)

def acceptsScaledCS (p : Exact.Certificate.CompactStream.Payload) (ws : List (List Nat)) : Bool :=
  match decodeScaledCS p with
  | none=>false
  | some rows=>decide (rows.map Row.word=ws) && rows.all checkRow

def checkedScaledCS (p : Exact.Certificate.CompactStream.Payload) (ws : List (List Nat))
    (h : acceptsScaledCS p ws=true) : Checked:=by
  refine ⟨(decodeScaledCS p).getD [],?_⟩
  cases hr : decodeScaledCS p with
  | none=>simp [acceptsScaledCS,hr] at h
  | some rows=>rw [acceptsScaledCS,hr] at h;exact (Bool.and_eq_true_iff.mp h).2

theorem checkedScaledCS_words (p : Exact.Certificate.CompactStream.Payload) (ws : List (List Nat))
    (h : acceptsScaledCS p ws=true) :
    (checkedScaledCS p ws h).val.map Row.word=ws:=by
  cases hr : decodeScaledCS p with
  | none=>simp [acceptsScaledCS,hr] at h
  | some rows=>
    have H:=h
    rw [acceptsScaledCS,hr] at H
    simpa [checkedScaledCS,hr] using (of_decide_eq_true (Bool.and_eq_true_iff.mp H).1 : rows.map Row.word=ws)

def decodeWordsCS (p : Exact.Certificate.CompactStream.Payload) : List (List Nat) :=
  (Exact.Certificate.CompactStream.parse p
    (Exact.Certificate.CompactStream.readList
      (Exact.Certificate.CompactStream.readList Exact.Certificate.CompactStream.readNat))).getD []

end DiskCovering.N30.Lower.B16.Leaf.Price
