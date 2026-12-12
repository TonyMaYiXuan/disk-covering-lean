module

public import DiskCovering.N29.Lower.B17.K10.Single.SevenNodes
public import DiskCovering.N29.Lower.B17.K10.Single.SevenStars
public import DiskCovering.N29.Lower.B17.K10.Single.PairExit
public import DiskCovering.N29.Lower.B17.K10.Twin.Form
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven.Cash
open Geometry.Basic (cross length)
open DiskCovering.Exact.Certificate
open DiskCovering.Energy.Schur.Exact.HermitianSchur Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Zero.Classification.SeventeenTen.FanLength.ZeroSource
open scoped Fin.NatCast
abbrev Base := DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Node
abbrev Ring := Fin 10
def embed (x:Base):Node:=Fin.castAdd 4 x
def shift (t:Slot) (x:Nat):=shellAt (decide (x/2=1)) (decide (x%2=1)) (9+t)
def members (mask:Nat) := (List.finRange 10).filter (fun i=>mask.testBit i.val)
structure Model where
  zero : Nat
  ordinary : Nat
  pose : Nat
  deriving Inhabited
def Model.swap (s:Model):=decide (s.pose/2=1)
def Model.rev (s:Model):=decide (s.pose%2=1)
def Model.station (s:Model) (k:Nat):= shift (((members s.ordinary)[k]?).getD 0) s.pose
def Model.fuse (s:Model) (x:Node):Node:=
  let j:=shift (((members s.zero)[0]?).getD 0) s.pose
  if s.zero≠0 ∧ x=embed (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.ownerNode j) then embed (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.ownerNode (j-1)) else x
def Model.nodes (s:Model):List Node:=(List.finRange 58).filter (fun i=>decide (i.val<54+2*(members s.ordinary).length ∧ s.fuse i=i))
def Model.book (s:Model) : DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Book:=⟨470,s.swap,[],[]⟩
def leaf : DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Leaf:=⟨1,2,1,0,[],[]⟩
def scope (s:Model) (a:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Rule):Bool:=a.valid 470 && DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.roles 470 s.swap a &&
    DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.surface a 470 && DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.edgeScope a s.book leaf &&
    decide (1≤a.kind ∧ a.kind≤10 ∨ 24≤a.kind ∧ a.kind≤51)

def push {n m:Nat} (f:Fin n→Fin m) (xs:Terms n):Terms m:=xs.map fun (q,a)=>
  (q,match a with | .norm i=>.norm (f i) | .rod i j=>.rod (f i) (f j) | .cross i j=>.cross (f i) (f j))
def norm (v:Node):Polynomial:=[(1,.norm v)]
def rod (u v:Node):Polynomial:=[(1,.rod u v)]
def wedge (u v:Node):Polynomial:=[(1,.cross u v)]
def triangle (i j k:Node):Polynomial:=times (1/2) (wedge i j++wedge j k++wedge k i)
def parallel (a b c e:Node):Polynomial:=wedge b e++times (-1) (wedge b c)++times (-1) (wedge a e)++wedge a c

structure Fee where
  mode : Nat
  common : DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Rule
  i : Nat
  j : Nat
  equality : Bool
  cost : ℚ
  deriving Inhabited

def Fee.lines (r:Fee) (s:Model) : Polynomial:=
  let j:=s.station r.i;let x:=embed (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.ownerNode (j-1));let y:=embed (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.ownerNode j)
  let a:=embed (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.shellNode j);let w:Node:=((54+r.i:Nat):Node);let p:Node:=((54+(members s.ordinary).length+r.i:Nat):Node)
  match r.mode with
  | 0=>push embed (r.common.terms 470)
  | 1=>s.nodes.flatMap norm
  | 2=>times (-1) ((s.nodes.filter (fun x=>x.val<10)).flatMap norm)
  | 3=>times (-1/2) ((List.finRange 10).flatMap (fun j=>wedge (embed (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.crossNode j)) (embed (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.crossNode (j+1)))))
  | 4=>push embed (r.common.terms 470)
  | 5=>let j:Ring:=r.i;let z:=embed (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.crossNode j)
       rod z (embed (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.shellNode (j+1)))++times (-1) (rod z (embed (r.j:Base)))
  | 6=>rod w x++rod w y++rod w a
  | 7=>rod p x++rod p y
  | 8=>rod p (if r.j/22=0 then x else y)++times (-1) (rod p (embed ((r.j%22:Nat):Base)))
  | 9=>times (-1) (parallel x y p w)
  | 10=>times (-1) (triangle a x y)
  | 11=>triangle a x y
  | 12=>rod w x++times (-1) (rod w y)
  | 13=>rod w (if r.j=0 then x else y)++times (-1) (rod w a)
  | 14=>rod p x++times (-1) (rod p y)
  | 15=>norm p
  | _=>[]

def Fee.ok (r:Fee) (s:Model):Bool:=
  match r.mode with
  | 0=>scope s r.common && decide (r.equality=r.common.equality ∧ r.cost=r.common.cost)
  | 1=>decide (r.equality=false ∧ (s.nodes.length:ℚ)*(q+1)^2≤r.cost)
  | 2=>decide (r.equality=false ∧ -((s.nodes.filter (fun x=>x.val<10)).length:ℚ)*(q-1)^2≤r.cost)
  | 3=>decide (r.equality=false ∧ -(177711/10000:ℚ)≤r.cost)
  | 4=>decide (r.equality=false ∧ r.common.kind=45 ∧ (r.common.i=20 ∨ r.common.i=21) ∧
       (if r.common.j.val=1 then 17781/1000 else 889/100:ℚ)≤r.cost)
  | 5=>decide (r.equality=false ∧ r.i<10 ∧ r.j<22 ∧ 0≤r.cost)
  | _=>decide (6≤r.mode ∧ r.mode≤15 ∧ r.i<(members s.ordinary).length ∧ r.equality=decide (12≤r.mode) ∧
       (r.mode=6→3≤r.cost) ∧ (r.mode=7→2≤r.cost) ∧ (8≤r.mode ∧ r.mode≤10→0≤r.cost) ∧
       (r.mode=11→ Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.faceHi≤r.cost) ∧ (12≤r.mode ∧ r.mode≤14→ r.cost=0) ∧ (r.mode=15→ r.cost=q^2))

def Fee.receipt (r:Fee) (s:Model):Rule:=⟨r.equality,r.cost,push s.fuse (r.lines s)⟩
structure Sheet where
  model : Model
  items : List (Fee×Int)
  deriving Inhabited
def Sheet.book (s:Sheet):Book:=⟨s.model.zero,s.model.ordinary,s.items.map (fun (r,w)=>(r.receipt s.model,w))⟩
def Sheet.ok (s:Sheet):=s.book.valid && s.items.all (fun (r,_)=>r.ok s.model) &&
  decide (s.model.pose<4 ∧ (members s.model.zero).length≤1 ∧ (members s.model.ordinary).length≤2)
def readFee : CompactStream.Reader (Fee×Int):=fun a=>do
  let (mode,a)←CompactStream.readNat a
  let (w,a)←CompactStream.readInt a
  if mode=0 ∨ mode=4 then
    let (r,a)←DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.readRule a
    return ((⟨mode,r,0,0,r.equality,r.cost⟩,w),a)
  else
    let (i,a)←CompactStream.readNat a
    let (j,a)←CompactStream.readNat a
    let (q,a)←Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.readQ a
    return ((⟨mode,default,i,j,decide (12≤mode),q⟩,w),a)
def readSheet : CompactStream.Reader Sheet:=fun a=>do
  let (z,a)←CompactStream.readNat a;let (o,a)←CompactStream.readNat a;let (p,a)←CompactStream.readNat a
  let (items,a)←CompactStream.readList readFee a
  return (⟨⟨z,o,p⟩,items⟩,a)
def parse (a:CompactStream.Payload):=(CompactStream.parse a (CompactStream.readList readSheet)).getD []

noncomputable section
theorem push_value {n m:Nat} (f:Fin n→Fin m) (V:Fin m→Point) (xs:Terms n):
    eval V (push f xs)=eval (V∘f) xs:=by
  induction xs with
  | nil=>rfl
  | cons a as ih=>
    rcases a with ⟨q,t⟩
    change _ = (q:ℝ)*t.eval (V∘f) + eval (V∘f) as
    rw [←ih]
    cases t <;> rfl

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven.Cash
