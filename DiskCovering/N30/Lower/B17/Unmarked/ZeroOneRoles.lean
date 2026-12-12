module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroTerminalPrices

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.ZeroOneRoles
open DiskCovering.Geometry.Basic (length)
open MarkedEars.MarkedLayout Rings.RingMesh DiskCovering.N30.Lower.B17.Unmarked.ZeroTerminalRod Exact.Certificate.CompactStream Exact.Certificate.IndexedBlocks
open scoped Fin.NatCast

abbrev Label:=List Nat
abbrev Feature:=List Label
abbrev Prices:=Std.HashMap Label (Nat×Nat)

def corners (t : Triangle) := [t.1,t.2.1,t.2.2]
def degrees (fs : List Triangle) : Array Nat:=(List.finRange 13).toArray.map fun v=>
  (((fs.filter (fun f=>(corners f).contains v)).flatMap corners).eraseDups.filter (fun j=>j != v)).length

def lev (typ : Nat) (xs : List Label) : Feature:=xs.zipIdx.map (fun (a,i)=>i::typ::a)
def outerLeg (typ n b : Nat) (f : Label) : Feature:=
  lev typ [[b+1,n+1],(b+1)::f.take 2,(b+1)::f.take 4,(b+1)::f]
def shellLeg (typ m : Nat) (f h : Label) : Feature:=
  lev typ [f.take 2,f.take 2++h.take 2,f.take 4++h.take 4,(m+1)::(f++h)]
def cornerLeg (n b c : Nat) (f g : Label) : Feature:=
  let z:=[min b c+1,n+1]
  let l:=min ((b+1)::f) ((c+1)::g)
  lev 2 [z,z++f.take 2,l.take 5,l]

def field (m : Fin 664) (w : Code 11) (fs : List Triangle) : List Feature:=
  let hd:=degrees fs
  let value (v : Fin 13):=[if v.val<11 then advance w (v.val:Fin 11)+1 else 0,hd.getD v.val 0+1]
  let finger (i : Fin 11) (back : Bool) :=
    let step:Fin 11:=if back then -1 else 1
    [i,i+step,i-step].flatMap (fun j=>value (j.val:Fin 13))
  let shell:=List.finRange 11
  let pos:=shell.flatMap fun i=>(List.range (advance w i)).map (i,·)
  let pins:=pos.flatMap fun (i,b)=>
    let n:=advance w i
    [outerLeg 0 n b (finger i false),outerLeg 0 n (n-1-b) (finger i true)]
  let rim:=shell.flatMap fun i=>
    let f:=finger i false;let g:=finger (i+1) true
    [shellLeg 3 m.val f g,shellLeg 3 m.val g f,shellLeg 4 m.val (min f g) (max f g)]
  let center:=fs.flatMap fun t=>
    let points:=corners t
    let n:=(points.filter (fun x=>decide (11≤x.val))).length
    points.map fun j=>
      let rest:=(((points.filter (·!=j)).map value).mergeSort).flatten
      let base:=(m.val+1)::(points.map (fun x=>x.val+1))++[j.val+1]++value j
      lev 5 [(n+1)::value j,(n+1)::(value j++rest),base,base++rest]
  let ext:=pos.flatMap fun (i,b)=>
    let n:=advance w i;let other:=n-1-b;let f:=finger i false;let g:=finger i true
    [cornerLeg n b other f g,outerLeg 1 n b f,outerLeg 1 n other g]
  pins++rim++center++ext

def tariff (t : Prices) (f : Feature) :=
  let v:=(t.getD (f.headD []) (2000,1)).1
  max 1 (f.tail.foldl (fun old name=>match t[name]? with
    | some (a,n)=>(a*n+old*9)/(n+9)
    | none=>old) v)

structure Choice where
  table : Nat
  step : Nat
  amount : Nat
  unit : Nat
  signed : List Int
  deriving Inhabited

def weights (fs : List Feature) (tbl : Prices) (c : Choice) : Array Nat:=
  let un:=10000*c.step
  let w:=fs.map (fun f=>(2*1024*c.amount*tariff tbl f+un)/(2*un))
  (w.take 67++w.drop 106++(w.drop 67).take 39).toArray

def diagonal (w : Array Nat) (c : Choice) : MarkedEars.MarkedGram.ZRow:=
  shifted w ((c.signed.map fun v=>v*(c.unit:Int)*(MarkedEars.MarkedGram.grid:Int)/(1000000:Int)).toArray)

def named (w : Code 11) (fs : List Triangle) (ww : Array Nat) (c : Choice) :=
  accepts w fs ww (diagonal ww c)

def readPrice : Reader (Label×(Nat×Nat)):=fun c=>do
  let (key,c)←readList readNat c
  let (p,c)←readNat c
  let (n,c)←readNat c
  return ((key,p,n),c)

def readChoice : Reader Choice:=fun c=>do
  let (a,c)←readNat c
  let (b,c)←readNat c
  let (m,c)←readNat c
  let (d,c)←readNat c
  let (v,c)←readMany readInt 17 c
  return (⟨a,b,m,d,v⟩,c)

def prices (p : Payload):=parse p (readList readPrice)
def choices (p : Payload):=parse p (readList readChoice)

end DiskCovering.N30.Lower.B17.Unmarked.ZeroOneRoles
