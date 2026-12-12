module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Ledgers.Charges
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Ledgers
open scoped BigOperators

structure Witness where
  address : ℕ
  slope : ℤ
  faces : Array ℕ
  edges : Array ℕ

structure FaceTap where
  t : DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Mesh.Tri
  x : ℕ
  y : ℕ
  z : ℕ
  index : ℕ
  r : DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Faces.Row

structure EdgeTap where
  j : Fin 18
  rev : Bool
  index : ℕ
  r : DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Edges.Row

@[noinline] def faceBank:=DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Faces.bank.val.toArray
@[noinline] def edgeBank:=DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Edges.bank.val.toArray

def FaceTap.atCode (t : DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Mesh.Tri) (c : ℕ):FaceTap:=
  let r:=faceBank[c/6]?.getD ⟨0,0,0,0,0,0,0,0⟩
  match c%6 with
  | 0=>⟨t,t.a,t.b,t.c,c/6,r⟩
  | 1=>⟨t,t.a,t.c,t.b,c/6,r⟩
  | 2=>⟨t,t.b,t.a,t.c,c/6,r⟩
  | 3=>⟨t,t.b,t.c,t.a,c/6,r⟩
  | 4=>⟨t,t.c,t.a,t.b,c/6,r⟩
  | _=>⟨t,t.c,t.b,t.a,c/6,r⟩

def EdgeTap.atCode (j : Fin 18) (c : ℕ):EdgeTap:=
  ⟨j,decide (c%2=1),c/2,edgeBank[c/2]?.getD ⟨0,0,0,0,0,0⟩⟩

def EdgeTap.x (e : EdgeTap):Fin 18:=if e.rev then after e.j else e.j
def EdgeTap.y (e : EdgeTap):Fin 18:=if e.rev then e.j else after e.j

def FaceTap.check (s : FaceTap) (w : ℕ→ℤ):Bool:=decide (
    faceBank[s.index]?=some s.r ∧ s.t.names={s.x,s.y,s.z} ∧ s.x≠s.y ∧ s.x≠s.z ∧ s.y≠s.z ∧
    w s.x=s.r.wx ∧ w s.y=s.r.wy ∧ w s.z=s.r.wz)

def EdgeTap.check (e : EdgeTap) (m : ℤ) (w : ℕ→ℤ):Bool:=decide (
    edgeBank[e.index]?=some e.r ∧ e.r.cut=large e.j ∧ (e.r.l=true → e.x=0) ∧
    (e.r.r=true → e.y=0) ∧ e.r.m=m ∧ w e.x.val=e.r.a ∧ w e.y.val=e.r.b)

def FaceTap.terms (s : FaceTap):List Term:=
  [⟨pair s.y s.z,s.r.kx⟩,⟨pair s.x s.z,s.r.ky⟩,⟨pair s.x s.y,s.r.kz⟩]

def EdgeTap.terms (e : EdgeTap):List Term:=[⟨pair e.j.val (after e.j).val,-e.r.k⟩]

def FaceTap.put (a : Array ℤ) (s : FaceTap):Array ℤ:=
  ((a.setIfInBounds s.x s.r.wx).setIfInBounds s.y s.r.wy).setIfInBounds s.z s.r.wz

structure Booking where
  m : ℤ
  fs : List FaceTap
  es : List EdgeTap
  weights : Array ℤ

def Booking.w (B : Booking) (v : ℕ):ℤ:=B.weights[v]?.getD 0
def Booking.sides (B : Booking):=B.fs.flatMap FaceTap.terms++B.es.flatMap EdgeTap.terms
def Booking.fare (B : Booking):=foldSum B.fs (fun s=>s.r.fare)+foldSum B.es (fun e=>e.r.bound)
def Booking.sumRate (B : Booking):=B.m+∑i∈inner,B.w i

def Booking.scope (B : Booking) (g : Fin 9→ℕ) (p : Fin 3):Bool:=decide (
    (B.fs.map FaceTap.t).Nodup ∧ (B.fs.map FaceTap.t).toFinset=triangles g p ∧
    (B.es.map EdgeTap.j).Nodup ∧ (B.es.map EdgeTap.j).toFinset=live)

def Booking.priced (B : Booking) (g : Fin 9→ℕ) (p : Fin 3):Bool:=
  B.scope g p && ((B.fs.all (fun r=>r.check B.w)) && ((B.es.all (fun r=>r.check B.m B.w)) &&
    (balanced B.sides && decide (10000*B.fare<2*B.sumRate*(if 0≤B.sumRate then 3141592 else 3141593)))))

def Witness.g (s : Witness):=DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.WordIndex.read (s.address%703125)
def Witness.p (s : Witness):Fin 3:=Fin.ofNat 3 (s.address/703125)

def Witness.booking (s : Witness):Booking:=
  let fs:=(DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Mesh.all s.g s.p).zipWith FaceTap.atCode s.faces.toList
  let es:=((List.finRange 18).filter (fun j=>decide (j∈live))).zipWith EdgeTap.atCode s.edges.toList
  ⟨s.slope,fs,es,fs.foldl FaceTap.put (Array.replicate 30 0)⟩

def check (s : Witness):Bool:=s.booking.priced s.g s.p

def readWitnessStream : StateT Exact.Certificate.CompactStream.Cursor Option Witness := do
  return ⟨←Exact.Certificate.CompactStream.readNat,←Exact.Certificate.CompactStream.readInt,
    ←Exact.Certificate.CompactStream.readArray Exact.Certificate.CompactStream.readNat,
    ←Exact.Certificate.CompactStream.readArray Exact.Certificate.CompactStream.readNat⟩

def decodeStream (p : Exact.Certificate.CompactStream.Payload) : Option (List Witness) :=
  Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList readWitnessStream)

def acceptsStream (p : Exact.Certificate.CompactStream.Payload) : Bool :=
  ((decodeStream p).map (fun l => l.all check)).getD false

def certifiedStream (p : Exact.Certificate.CompactStream.Payload) (ok : acceptsStream p = true) :
    {l : List Witness // l.all check = true} := by
  refine ⟨(decodeStream p).getD [], ?_⟩
  cases e : decodeStream p with
  | none => simp [acceptsStream, e] at ok
  | some l => simpa only [acceptsStream, e, Option.map_some, Option.getD_some] using ok

end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Ledgers
