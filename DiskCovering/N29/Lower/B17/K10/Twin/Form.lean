module

public import DiskCovering.N29.Lower.B17.K10.Twin.Rays
public import DiskCovering.Energy.Schur.HermitianSchur
public import DiskCovering.N29.Lower.B17.HermitianSchurBridge
meta import DiskCovering.N29.Lower.B17.HermitianSchurBridge
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (outside testR)
open Zero.Classification.SeventeenTen.FanLength.ZeroSource (outer)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (holds)
open Geometry.Basic (cross length)
open DiskCovering.Exact.Certificate

open DiskCovering.Energy.Schur.Exact.HermitianSchur B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven
open scoped Fin.NatCast
abbrev Vertex := Fin 44
abbrev Face := List Vertex
abbrev QuadForm := Terms 44

structure Row where
  fan : Nat
  left : Nat
  right : Nat
  mask : Nat
  copies : Nat
  groupCount : Nat
  groups : Array Nat
  code : Nat
  weightedRatio : Bool
  radialFloor : ℚ
  empty : List (Nat × Nat)
  weights : List Int
  deriving Inhabited

def witness (j : Nat) : Vertex:=(j:Nat)
def owner (j : Nat) : Vertex:=(22+j:Nat)
def shell (j : Nat) : Vertex:=(32+j%10:Nat)
def X : Vertex:=42
def Y : Vertex:=43
def nextPairs {α} (xs : List α) := xs.zip xs.tail
def cyclePairs {α} (xs : List α) := xs.zip (xs.tail++xs.take 1)
def shellRing : Face := (List.range 10).map shell
def Row.leftPath (s : Row) := (path s.left).map Fin.val
def Row.rightPath (s : Row) := (path s.right).map Fin.val
def Row.rim (s : Row) := s.leftPath.dropLast++s.rightPath.dropLast
def Row.center (s : Row) : List Face :=
  let fan (i : Vertex) (v : List Nat) : List Face :=(nextPairs v).map fun (a,b)=>[i,shell a,shell b]
  fan X s.leftPath++fan Y s.rightPath++[[X,shell (s.leftPath.getLastD 0),Y],[X,Y,shell (s.leftPath.headD 0)]]
def Row.outer (s : Row) : List Face := (List.range 10).map fun j=>[shell (j+1),shell j,owner (s.groups.getD j 0)]
def step (a b : Nat) := (b+10-a)%10
def Row.ears (s : Row) : List Face := (cyclePairs s.rim).filterMap fun (a,b)=>
  if step a b=2 then some [shell a,shell (a+1),shell b] else none
def Row.faces (s : Row) := s.center++s.outer++s.ears
def Row.supporters (s : Row) := (List.range s.groupCount).map owner
def Row.sourceVertex (s : Row) (j : Nat) : Vertex :=
  if j<s.groupCount then owner j else if j<s.groupCount+10 then shell (j-s.groupCount) else if j=s.groupCount+10 then X else Y

def area (v : Face) : QuadForm := (cyclePairs v).map fun (i,j)=>(1/2,.cross i j)
def times (k : ℚ) (ts : QuadForm) : QuadForm:=ts.map fun (v,a)=>(k*v,a)
def rods (j : Nat) (f : Face) : QuadForm:=f.map fun i=>(1,.rod (witness j) i)
def radial (v : Vertex) : QuadForm:=[(1,.norm v)]
def faceLo : ℚ:=12990381056/10^10
def faceHi : ℚ:=12990381057/10^10
def loss : ℚ:=33/40
def budget : ℚ:=22*faceLo-loss

structure Rule where
  terms : QuadForm
  cost : ℚ
  exactPrice : Bool:=false
  deriving Inhabited

def difference (j : Nat) (a b : Vertex) (exactPrice := false) : Rule:=
  ⟨[(1,.rod (witness j) a),(-1,.rod (witness j) b)],0,exactPrice⟩

def sectorRules (s : Row) : List Rule := (cyclePairs s.rim).flatMap fun (a,b)=>
  let h:=step a b
  let v:=area ((List.range (h+1)).map (fun j=>shell (a+j)))
  if h≤1 then [] else [⟨v,((h-1:Nat):ℚ)*faceHi,false⟩,⟨times (-1) v,(22-((h-1:Nat):ℚ))*faceHi-budget,false⟩]

def Row.ratioTerms (s : Row) : QuadForm:=
  let z:=DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.boxAt 20 s.code
  let h:=(z.a+z.b)/2
  let k:=(z.c+z.d)/2
  let c:=h^2+k^2
  let e:=((z.b-z.a)^2+(z.d-z.c)^2)/4
  let re:=e-h-c
  [(1+2*h+c-e+re,.norm X),(c-e+re,.norm Y),(-re,.rod X Y),(2*k,.cross X Y)]

def Row.ratioRules (s : Row) : List Rule:=
  if s.weightedRatio then
    let ray:=(DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.bank.find? (fun v=>decide (v.code=s.code))).getD default
    [⟨s.ratioTerms,0,false⟩,⟨[(1,.rod X Y)],ray.upper^2,false⟩]
  else []

def Row.probes (s : Row) : List Rule:=s.faces.zipIdx.map fun (f,j)=>⟨rods j f,3,false⟩
def nearRule : Rule:=⟨radial X,1-testR^2,false⟩
def Row.regions (s : Row) : List Rule:=
  let core:=s.center
  let outside:=s.outer.flatMap area
  let inside:=area shellRing
  let ledger:List Rule:=[
    ⟨times (-1) (inside++outside),-budget,false⟩,⟨times (-1) inside,10*faceHi-budget,false⟩,
    ⟨times (-1) outside,12*faceHi-budget,false⟩,⟨times (-1) inside,10*faceHi-budget,false⟩,
    ⟨inside++times (-1) (core.flatMap area),((10-s.rim.length:Nat):ℚ)*faceHi,false⟩,
    ⟨inside,12*faceHi,false⟩]
  let stars:List Rule:=[X,Y].map fun d=>
    let st:=core.filter (fun f=>f.contains d)
    ⟨st.flatMap area,(st.length:ℚ)*faceHi,false⟩
  ledger++sectorRules s++stars

def Row.moment (s : Row) : Rule:=⟨times (-1) (s.supporters.flatMap radial),-s.radialFloor,false⟩
def perp : List Rule:=[(-1:ℚ),1].map fun sign=>⟨[(1,.norm X),(testR*sign,.cross X Y)],1-testR^2,false⟩
def Row.radials (s : Row) : List Rule:=(s.supporters++shellRing).map fun i=>
  ⟨times (-1) (radial i),-(if i.val<32 then (q-1)^2 else (q-3)^2),false⟩
def Row.vacant (s : Row) := s.empty.map fun (j,i)=>difference j ((s.faces[j]?.getD []).headD 0) (s.sourceVertex i)
def Row.equidistant (s : Row) := s.faces.zipIdx.flatMap fun (f,j)=>f.tail.map fun i=>difference j i (f.headD 0) true

def Row.rules (s : Row) : List Rule :=
  s.probes++[nearRule]++s.regions++[s.moment]++perp++s.radials++s.vacant++s.ratioRules++s.equidistant

def Row.items (s : Row) := s.rules.zip s.weights
def Row.terms (s : Row) := s.items.flatMap (fun (r,w)=>times (w:ℚ) r.terms)
def Row.bill (s : Row) := (s.items.map (fun (r,w)=>r.cost*(w:ℚ))).sum
def Row.valid (s : Row) : Bool:=
  decide (s.groupCount≤10 ∧ s.faces.length≤22 ∧ s.weights.length=s.rules.length ∧ s.bill<0) &&
  s.items.all (fun (r,w)=>r.exactPrice || decide (0≤w)) &&
  (!s.weightedRatio || DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.bank.any (fun v=>decide (v.code=s.code))) && DiskCovering.Energy.Schur.Exact.HermitianSchur.check s.terms

def readPair : CompactStream.Reader (Nat×Nat) := fun p=>do
  let (a,p)←CompactStream.readNat p
  let (b,p)←CompactStream.readNat p
  return ((a,b),p)

def readRow : CompactStream.Reader Row := fun p=>do
  let (f,p)←CompactStream.readNat p
  let (l,p)←CompactStream.readNat p
  let (r,p)←CompactStream.readNat p
  let (m,p)←CompactStream.readNat p
  let (d,p)←CompactStream.readNat p
  let (n,p)←CompactStream.readNat p
  let (g,p)←CompactStream.readList CompactStream.readNat p
  let (c,p)←CompactStream.readNat p
  let (b,p)←CompactStream.readNat p
  let (lo,p)←DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.readQ p
  let (e,p)←CompactStream.readList readPair p
  let (w,p)←CompactStream.readList CompactStream.readInt p
  return (⟨f,l,r,m,d,n,g.toArray,c,decide (b=1),lo,e,w⟩,p)

noncomputable section
def Rule.holds (v : Fin 44→Point) (r : Rule) :=
  if r.exactPrice then eval v r.terms=(r.cost:ℝ) else eval v r.terms≤(r.cost:ℝ)

theorem eval_add (v : Fin 44→Point) (a b : QuadForm) : eval v (a++b)=eval v a+eval v b:=by
  induction a with
  | nil=>simp [eval]
  | cons x xs ih=>rcases x with ⟨w,t⟩;simp [eval,ih,add_assoc]

theorem eval_times (v : Fin 44→Point) (w : ℚ) (a : QuadForm) : eval v (times w a)=(w:ℝ)*eval v a:=by
  induction a with
  | nil=>simp [eval,times]
  | cons x xs ih=>rcases x with ⟨c,t⟩;simp only [times,List.map_cons,eval] at ih ⊢;push_cast;rw [ih];ring

theorem ledger (v : Fin 44→Point) (items : List (Rule×Int))
    (signs : ∀ r∈items,r.1.exactPrice=true ∨ 0≤r.2)
    (actual : ∀ r∈items,r.1.holds v) :
    eval v (items.flatMap (fun (r,w)=>times (w:ℚ) r.terms))≤
      (((items.map (fun (r,w)=>r.cost*(w:ℚ))).sum:ℚ):ℝ):=by
  induction items with
  | nil=>simp [eval]
  | cons x xs ih=>
    rcases x with ⟨r,w⟩
    have h:=actual (r,w) List.mem_cons_self
    have paid : (w:ℝ)*eval v r.terms≤(r.cost:ℝ)*(w:ℝ):=by
      by_cases eq:r.exactPrice=true
      · have same:eval v r.terms=(r.cost:ℝ):=by simpa [Rule.holds,eq] using h
        rw [same,mul_comm]
      · have low:eval v r.terms≤(r.cost:ℝ):=by simpa [Rule.holds,eq] using h
        have non:=((signs _ List.mem_cons_self).resolve_left eq)
        simpa only [mul_comm (r.cost:ℝ)] using mul_le_mul_of_nonneg_left low (show (0:ℝ)≤w by exact_mod_cast non)
    have tail:=ih (fun r hr=>signs r (List.mem_cons_of_mem _ hr)) (fun r hr=>actual r (List.mem_cons_of_mem _ hr))
    simpa only [List.flatMap_cons,List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_mul,Rat.cast_intCast,
      eval_add,eval_times] using add_le_add (show ((w:ℚ):ℝ)*eval v r.terms≤((r.cost*(w:ℚ):ℚ):ℝ) by exact_mod_cast paid) tail

theorem excluded (s : Row) (checked : s.valid=true) (v : Fin 44→Point)
    (actual : ∀ r∈s.rules,r.holds v) : False:=by
  simp only [Row.valid,Bool.and_eq_true] at checked
  obtain ⟨⟨⟨shape,signs⟩,_⟩,psd⟩:=checked
  have pos:=DiskCovering.Energy.Schur.Exact.HermitianSchur.check_sound s.terms psd v
  have pay:=ledger v s.items (fun r hr=>by
    have h:=List.all_eq_true.mp signs r hr
    simpa using h) (fun r hr=>actual r.1 (List.of_mem_zip hr).1)
  have bad : (s.bill:ℝ)<0:=by exact_mod_cast (of_decide_eq_true shape).2.2.2
  exact (not_lt_of_ge (le_trans pos pay) bad).elim
end
end DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form
