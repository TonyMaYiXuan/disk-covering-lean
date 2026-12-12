module

public import DiskCovering.N28.Lower.B17.K10.PortPayment
public import DiskCovering.N28.Lower.B17.K10.Symmetry

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K10.TenEvidence
open DiskCovering.N28.Lower.B17.K10.TenChart DiskCovering.N28.Lower.B17.K10.TenPortShape DiskCovering.N28.Lower.Energy.Area.Network Exact.Certificate.CompactData


structure Source where
  slot : Nat
  fee : Nat
  faces : List DiskCovering.N28.Lower.B17.K10.TenOrientation.Triple
deriving Inhabited

structure Info where
  key : Nat
  source : Source
deriving Inhabited

def decodeTriangle (v : Nat) : DiskCovering.N28.Lower.B17.K10.TenOrientation.Triple :=
  (Fin.ofNat 11 (v/121),Fin.ofNat 11 (v/11),Fin.ofNat 11 v)
def reader : Reader Source := fun c => do
  let (a,c) ← readNat c
  let (n,c) ← readNat c
  let (fs,c) ← readList readNat c
  return (⟨a,n,fs.map decodeTriangle⟩,c)
def decode (p : Payload) := (Exact.Certificate.CompactData.parse p (readList reader)).getD []
def word (key : Nat) := key / (256 ^ (Nat.log 256 key+1-10))
def digits (key : Nat) (i : Fin 10) := Classification.WordKey.digit 10 key i.val
def spec (s : Source) : Spec := ⟨s.faces,(s.fee:ℚ)/10000⟩
def atRow {ks : List Nat} (b : Block ks) (s : Source) : Option Info :=
  b.rows[s.slot]?.map (fun r => ⟨r.key,s⟩)
def audit {ks : List Nat} (b : Block ks) (s : Source) :=
  b.rows[s.slot]?.any (fun r=>r.charges.all (shape (spec s) (digits (word r.key))))
def Physical (s : Info) : Prop :=
  ∃ r : Row,check r=true ∧ r.charges.all (shape (spec s.source) (digits (word s.key)))=true

theorem physical {ks : List Nat} (B : Block ks) (ss : List Source) (checked : ss.all (audit B)=true)
    {s : Info} (member : s∈ss.filterMap (atRow B)) : Physical s := by
  obtain ⟨v,hv,e⟩ := List.mem_filterMap.mp member
  have ok := List.all_eq_true.mp checked v hv
  cases get : B.rows[v.slot]? with
  | none => simp [audit,get] at ok
  | some r =>
    have ident : Info.mk r.key v=s := by simpa [atRow,get] using e
    exact ident ▸ ⟨r,B.checked_rows r (List.mem_of_getElem? get),by simpa [audit,get] using ok⟩

end DiskCovering.N28.Lower.B17.K10.TenEvidence
