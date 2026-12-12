module

public import DiskCovering.N28.Lower.B17.OneEar.Excludes

@[expose] public section

namespace DiskCovering.N28.Lower.B17.OneEar.Core.Evidence
open Exact.Certificate.CompactData DiskCovering.N28.Lower.Energy.Area.Network K10.TenChart K10.TenBodies K10.TenOrientation
structure Item where
  slot : Nat
  key : Nat
  spec : Spec
deriving Inhabited
def readMark : Reader (Fin 10):=fun c=>do
  let (v,c)←readNat c
  if h:v<10 then return (⟨v,h⟩,c) else none
def readChild : Reader (Fin 4):=fun c=>do
  let (v,c)←readNat c
  if h:v<4 then return (⟨v,h⟩,c) else none
def readItem : Reader Item:=fun c=>do
  let (b,c)←readNat c
  let body←K10.TenBodies.Original.bodies[b]?
  let (i,c)←readNat c
  let (k,c)←readNat c
  let (marks,c)←readList readMark c
  let (face,c)←readNat c
  let (path,c)←readList readChild c
  let (moment,c)←readNat c
  let (tick,c)←readNat c
  return (⟨i,k,body,marks.toFinset,face<10,body.faces[face]?.getD default,path,moment=1,(tick:ℚ)/10^8⟩,c)
def readItems (p : Payload):=(Exact.Certificate.CompactData.parse p (readList readItem)).getD []
def atBlock {ks} (b : Block ks) (p : Item):=b.rows[p.slot]?.any (fun r=>r.key==p.key && inspect p.spec r)
def TrueRow (p : Item):Prop:=∃ r : Row,check r=true ∧ inspect p.spec r=true ∧ r.key=p.key
theorem trueRow {ks} (b : Block ks) (p : Item) (hp : atBlock b p=true):TrueRow p:=by
  cases eq:b.rows[p.slot]? with
  | none=>simp [atBlock,eq] at hp
  | some r=>
    obtain ⟨key,physical⟩:=Bool.and_eq_true_iff.mp (by simpa only [atBlock,eq,Option.any_some] using hp)
    exact ⟨r,b.checked_rows r (List.mem_of_getElem? eq),physical,beq_iff_eq.mp key⟩
end DiskCovering.N28.Lower.B17.OneEar.Core.Evidence
