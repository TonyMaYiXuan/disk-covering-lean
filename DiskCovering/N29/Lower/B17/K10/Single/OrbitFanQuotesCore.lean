module

public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansDominance
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitWords
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes
open DiskCovering.Exact.Certificate
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans DiskCovering.N29.Lower.B17.B17Unit22 Fan.B17Unit22.FanProduct

theorem below_meet {n:Nat} (f:Fin (n+1)→Int) (v:Int) (all:∀ j,v≤f j):v≤meet f:=
  Fan.B17Unit22.FanProduct.le_meet f v all

theorem attained {n:Nat} (f:Fin (n+1)→Int):∃ j,meet f=f j:=by
  obtain ⟨j,_,h⟩:=Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨j,le_antisymm (meet_le f j) (below_meet f _ (fun k=>h k (Finset.mem_univ k)))⟩

theorem compose_value {n:Nat} (A B:Matrix n) (i k:Fin (n+1)):
    value (compose A B) i k=meet (fun j=>value A i j+value B j k):=by
  change ((Vector.ofFn fun (i' : Fin (n+1)) => Vector.ofFn fun (k' : Fin (n+1)) =>
    meet (fun j => value A i' j+value B j k'))[i.val])[k.val]=_
  simp only [Vector.getElem_ofFn]

theorem product_assoc {n:Nat} (A B C:Matrix n):compose (compose A B) C=compose A (compose B C):=by
  apply Vector.ext;intro i hi;apply Vector.ext;intro k hk
  let a:Fin (n+1):=⟨i,hi⟩;let b:Fin (n+1):=⟨k,hk⟩
  change value (compose (compose A B) C) a b=value (compose A (compose B C)) a b
  apply le_antisymm
  · obtain ⟨j,jbest⟩:=attained (fun j=>value A a j+value (compose B C) j b)
    rw [←compose_value A (compose B C) a b] at jbest
    obtain ⟨t,tbest⟩:=attained (fun t=>value B j t+value C t b)
    rw [←compose_value B C j b] at tbest
    linarith only [jbest,tbest,compose_le (compose A B) C a t b,compose_le A B a j t]
  · obtain ⟨t,tbest⟩:=attained (fun t=>value (compose A B) a t+value C t b)
    rw [←compose_value (compose A B) C a b] at tbest
    obtain ⟨j,jbest⟩:=attained (fun j=>value A a j+value B j t)
    rw [←compose_value A B a t] at jbest
    linarith only [jbest,tbest,compose_le A (compose B C) a j b,compose_le B C j t b]

theorem product_append {n:Nat} (a b:Matrix n) (xs ys:List (Matrix n)):
    compose (accumulate a xs) (accumulate b ys)=accumulate a (xs++b::ys):=by
  induction xs generalizing a with
  | nil=>rfl
  | cons x tail ih=>
    change compose (compose a (accumulate x tail)) (accumulate b ys)=compose a (accumulate x (tail++b::ys))
    rw [product_assoc,ih]

abbrev Flags:=List Bool
abbrev Route:=List Flags
def cost (seams:Bool):Route→Int
  | []=>0
  | a::as=>lower (quoteFor seams a) (as.map (quoteFor seams))
def signature (w:List Int):Route:=(groups w).map (flags w)
theorem cost_lap (seams:Bool) (w:List Int):cost seams (signature w)=lapFor seams w:=by
  cases eq:groups w <;> simp [cost,signature,lapFor,eq,List.map_map,Function.comp_def]
def digit (fs:Flags):Nat:=fs.foldl (fun n b=>2*n+b.toNat) 1
def key (p:Route):Nat:=p.foldl (fun v f=>16*v+digit f) 1
def undigit (v:Nat):Flags:=
  if v<4 then [v.testBit 0] else if v<8 then [v.testBit 1,v.testBit 0]
  else [v.testBit 2,v.testBit 1,v.testBit 0]
def unkeyAux:Nat→Nat→Route
  | 0,_=>[]
  | n+1,v=>if v≤1 then [] else unkeyAux n (v/16)++[undigit (v%16)]
def unkey (v:Nat):Route:=unkeyAux 10 v

structure Segment (seams:Bool) where
  start:Flags
  rest:Route
  matrix:Matrix 63
  proof:matrix=accumulate (quoteFor seams start) (rest.map (quoteFor seams))
def Segment.seq {s:Bool} (p:Segment s):Route:=p.start::p.rest
def atom (s:Bool) (d:Nat):Segment s:=⟨undigit d,[],quoteFor s (undigit d),rfl⟩
def join {s:Bool} (a b:Segment s):Segment s:=
  ⟨a.start,a.rest++b.seq,compose a.matrix b.matrix,by
    rw [a.proof,b.proof,product_append];simp only [Segment.seq,List.map_append,List.map_cons]⟩
abbrev Op:=Nat×Nat×Nat
def run (s:Bool) (ops:List Op):Array (Segment s):=ops.foldl (fun acc x=>
  if x.1=0 then acc.push (atom s x.2.1)
  else match acc[x.2.1]?,acc[x.2.2]? with
    | some a,some b=>acc.push (join a b)
    | _,_=>acc.push (atom s 2)) #[]
def charge (A B:Matrix 63):Int:=meet (fun i=>meet (fun j=>value A i j+value B j i))
theorem join_charge {s:Bool} (a b:Segment s):charge a.matrix b.matrix=cost s (a.seq++b.seq):=by
  have form:charge a.matrix b.matrix=meet (fun i=>value (compose a.matrix b.matrix) i i):=by simp only [charge,compose_value]
  rw [form,a.proof,b.proof,product_append]
  simp only [cost,Segment.seq,List.cons_append,List.map_append,List.map_cons,lower]

structure Row where
  code:Nat
  left:Nat
  right:Nat
  bill:Int
  deriving Inhabited
def readOp:CompactStream.Reader Op:=fun c=>do
  let (tag,c)←CompactStream.readNat c;let (a,c)←CompactStream.readNat c;let (b,c)←CompactStream.readNat c
  return ((tag,a,b),c)
def readRow:CompactStream.Reader Row:=fun c=>do
  let (k,c)←CompactStream.readNat c;let (a,c)←CompactStream.readNat c;let (b,c)←CompactStream.readNat c
  let (v,c)←CompactStream.readInt c;return (⟨k,a,b,v⟩,c)
def valid {s:Bool} (table:Array (Segment s)) (r:Row):Bool:=
  match table[r.left]?,table[r.right]? with
  | some a,some b=>decide (a.seq++b.seq=unkey r.code ∧ r.bill=charge a.matrix b.matrix)
  | _,_=>false
theorem payment {s:Bool} (table:Array (Segment s)) (r:Row) (paid:valid table r=true):r.bill=cost s (unkey r.code):=by
  cases left:table[r.left]? with
  | none=>simp [valid,left] at paid
  | some a=>
    cases right:table[r.right]? with
    | none=>simp [valid,left,right] at paid
    | some b=>
      have validated:a.seq++b.seq=unkey r.code ∧ r.bill=charge a.matrix b.matrix:=by
        exact of_decide_eq_true (by simpa only [valid,left,right] using paid)
      exact validated.2.trans ((join_charge a b).trans (congrArg (cost s) validated.1))

end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes
