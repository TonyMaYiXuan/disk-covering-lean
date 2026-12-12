module

public import DiskCovering.N29.Lower.B17.K10.Single.PairPhysical
public import DiskCovering.N29.Lower.B17.K10.Twin.FormBank
public import DiskCovering.N29.Lower.B17.K10.Single.GammaData
public import DiskCovering.N29.Lower.B17.K10.Single.ArcData
public import DiskCovering.N29.Lower.B17.HermitianSchurBridge
meta import DiskCovering.N29.Lower.B17.HermitianSchurBridge
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (shellR testR)
open Geometry.Basic (cross length)
open DiskCovering.Exact.Certificate
open DiskCovering.Energy.Schur.Exact.HermitianSchur DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster Zero.Classification.SeventeenTen.FanLength.ZeroSource K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord
open scoped BigOperators Fin.NatCast

abbrev Polynomial:=Terms 54
def rod (a b : Node) : Polynomial:=[(1,.rod a b)]
def norm (a : Node) : Polynomial:=[(1,.norm a)]
def re (a b : Node) : Polynomial:=[(1/2,.norm a),(1/2,.norm b),(-1/2,.rod a b)]
def im (a b : Node) : Polynomial:=[(1,.cross a b)]
def times (q : ℚ) (a : Polynomial) : Polynomial:=a.map (fun (w,t)=>(q*w,t))
def det (t : Trio Node) : Polynomial:= [(1/2,.cross t.1 t.2.1),(1/2,.cross t.2.1 t.2.2),(1/2,.cross t.2.2 t.1)]
def probes (f : Face) (t : Trio Node) : Polynomial:=rod (faceNode f) t.1++rod (faceNode f) t.2.1++rod (faceNode f) t.2.2
def allCore (k:Cell):Polynomial:=(List.finRange 12).flatMap (fun f=>det (named k (faceCore f)))
def allSide (k:Cell):Polynomial:=(List.finRange 10).flatMap (fun f=>det (named k (faceSide f)))
def shellEdges:Polynomial:=(List.finRange 10).flatMap (fun j=>rod (shellNode j) (shellNode (j+1)))
def providerRing:Polynomial:=(List.finRange 10).flatMap (fun j=>times (1/2) (im (ownerNode j) (ownerNode (j+1))))
def providerNorm:Polynomial:=(List.finRange 10).flatMap (fun j=>norm (ownerNode j))
def directFace (k:Cell) (j:Slot10) (f:Core):Prop:=
    (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex j,Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex (j+1))∈DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.edges (corner k f) ∧
      (10∈verts (corner k f) ∨ 11∈verts (corner k f))
instance (k j f) : Decidable (directFace k j f):=by unfold directFace;infer_instance
def active (k:Cell):List Node:=(List.finRange 54).filter (fun v=>decide (v.val<44 ∨ ∃ f:Core,directFace k ((v.val-44:Nat):Slot10) f))
def chief (k:Cell) (j:Slot10):Core:=((List.finRange 12).find? (fun f=>decide (directFace k j f))).getD 0
def beside (k:Cell) (v:Node) (j:Face):Face:=((List.finRange 22).find? (fun f=>decide (f≠j ∧ verts (named k j)\{v}⊆verts (named k f)))).getD j
def star (k:Cell) (v:Node) (both:Bool):List Face:=
  let first:=(List.finRange 22).filter (fun j=>decide (v∈verts (named k j)))
  if both then first++first.map (beside k v) else first
def products (a b:List (ℚ×Node)) (op:Node→Node→Polynomial):Polynomial:=
  a.flatMap (fun (u,i)=>b.flatMap (fun (v,j)=>times (u*v) (op i j)))
def difference (a b:Node):List (ℚ×Node):=[(1,a),(-1,b)]
def edgeTri (x y j:Node):List (ℚ×Node):=[(1,j),(-1/2,x),(-1/2,y)]
def directedSeam (k:Cell) (f:Face) (x:Node) (j:Node):ℚ:=if (j,x)∈edges (named k f) then 1 else -1
def eta (b:Bool):ℚ:=if b then 9/20 else 1/4
def gammaFloor (b:Bool):ℚ:=if b then 232568/10000 else 2484265/100000
def priceL (k:Cell):ℚ:=if Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low k=5 ∧ Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high k=6 then 105/100 else if Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low k=6 ∧ Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high k=6 then 1 else if Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low k=7 then 7/5 else 115/100
def slope (k:Cell):ℚ:=if 7/5≤priceL k then 511/1000 else if 115/100≤priceL k then 73/100 else 87/100
structure Rule where
  kind : Nat
  f : Face
  i : Node
  j : Node
  src : Polynomial
  cap : ℚ
  equality : Bool
  deriving Inhabited

def Rule.terms (a : Rule) (k : Cell) : Polynomial:=
  let f:=a.f;let t:=named k f;let v:=faceNode f
  let j:Slot10:=a.i.val;let z:=crossNode j;let s:=shellNode j;let h:=shellNode (j+1)
  match a.kind with
  | 1=>probes f t
  | 2=>rod v a.i++times (-1) (rod v a.j)
  | 3=>det t
  | 4=>times (-1) (det t)
  | 5=>rod z s++rod z h
  | 6=>rod z s++times (-1) (rod z h)
  | 7=>norm z
  | 8=>times (-1) (norm (faceNode (faceSide j)))
  | 9=>times (-1) (re z (faceNode (faceSide j)))
  | 10=>rod z s++times (-1) (rod z a.j)
  | 24|26=>times (-1) (norm a.i)
  | 25|27|28|35|36=>norm a.i
  | 29=>norm a.i++times (-1) (norm a.j)
  | 30=>times shellR (norm a.i)++times eccentricity (norm a.j)
  | 31=>norm a.i++norm a.j
  | 32=>rod a.i a.j
  | 33=>norm a.i++times (-testR) (im a.i a.j)
  | 34=>norm a.i++times testR (im a.i a.j)
  | 37=>(active k).flatMap norm
  | 38=>times (-1) providerNorm
  | 39=>times (-1) providerRing
  | 40=>times (-1) (allCore k)
  | 41=>times (-1) (allCore k++allSide k)
  | 42=>allCore k
  | 43=>allSide k
  | 44=>let i:Gamma.Mode:=a.i.val;let b:=decide (a.j.val=1)
         times (-1) (allCore k++allSide k)++times (eta b) (times (Gamma.areaWeight.get i) (allSide k)++times (Gamma.edgeWeight.get i) shellEdges)
  | 45=>(star k a.i (decide (a.j.val=1))).flatMap (fun u=>det (named k u))
  | 46=>times (-1) (rod a.i a.j)
  | 47=>norm a.i++norm a.j
  | 48=>let x:=a.i;let y:=if x=coreNode 10 then coreNode 11 else coreNode 10
         let e:=difference y x;let t:=edgeTri x y a.j
         products t t re++times (-1/4) (rod x y)++times (-2*slope k*directedSeam k f x a.j) (products e t im)
  | 49|50=>let u:=faceNode (faceCore (chief k j));let v:=faceNode (faceSide j)
           let t:=if a.kind=49 then difference u z else difference z v
           times (-1) (products (difference h s) t im)
  | 51=>let u:Fin 5:=a.j.val;let p:=Arc.bank.get u;let v:=crossNode (j+((Arc.step u).val:Slot10))
        times (-p.cosine) (re z v)++times (-p.sine) (im z v)
  | _=>a.src

def Rule.cost (a : Rule) : ℚ:=
  match a.kind with
  | 1=>3 | 2=>0 | 3=>Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.faceHi | 4=>0 | 5=>2 | 6=>0
  | 7=>(q-2)^2 | 8|9=> -(q-2)^2 | 10=>0
  | 24=> -(q-1)^2 | 25=>(441631/100000)^2 | 26=> -shellR^2 | 27=>shellR^2
  | 28|33|34=>1-testR^2 | 29=>0 | 30=>2*shellR*eccentricity | 31=>shellR^2+eccentricity^2 | 32=>4
  | 35|36=>a.cap | _=>a.cap

def Rule.valid (a : Rule) (k : Cell) :=decide (
  (a.kind=1 ∨ a.kind=3 ∨ a.kind=4 → a.equality=false) ∧
  (a.kind=2 → a.i∈verts (named k a.f) ∧ a.j∈verts (named k a.f) ∧ a.equality=true) ∧
  (5≤a.kind ∧ a.kind≤10 →
    let j : Slot10:=a.i.val
    let f : Core:=a.f.val
    (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex j,Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex (j+1))∈DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.edges (corner k f) ∧
    (10∈verts (corner k f) ∨ 11∈verts (corner k f)) ∧
    (a.kind=10 → a.j.val<22) ∧ a.equality=decide (a.kind=6 ∨ a.kind=7)))

structure Leaf where
  path : Nat
  radius : ℚ
  u : ℚ
  v : ℚ
  extra : List Rule
  weights : List Int
  deriving Inhabited
structure Book where
  key : Cell
  swap : Bool
  laws : List Rule
  leaves : List Leaf
  deriving Inhabited

def Leaf.items (v : Leaf) (s : Book) := (s.laws++v.extra).zip v.weights
def Leaf.terms (v : Leaf) (s : Book) := (v.items s).flatMap (fun (r,w)=>times (w:ℚ) (r.terms s.key))
def Leaf.bill (v : Leaf) (s : Book) := ((v.items s).map (fun (r,w)=>r.cost*(w:ℚ))).sum
def Leaf.valid (v : Leaf) (s : Book) := decide (v.weights.length=s.laws.length+v.extra.length ∧ v.bill s<0) &&
  v.extra.all (fun a=>a.valid s.key) && (v.items s).all (fun (a,w)=>a.equality || decide (0≤w)) && DiskCovering.Energy.Schur.Exact.HermitianSchur.check (v.terms s)
def Book.valid (s : Book) := s.laws.all (fun a=>a.valid s.key) && s.leaves.all (fun v=>v.valid s)

def readMono : CompactStream.Reader (Nat×Int):=fun p=>do
  let (a,p)←CompactStream.readNat p;let (b,p)←CompactStream.readInt p;return ((a,b),p)
def readRule : CompactStream.Reader Rule:=fun p=>do
  let (tag,p)←CompactStream.readNat p;let (args,p)←CompactStream.readNat p
  let f:Face:=((args%22 : Nat) : Face);let i:Node:=(((args/22)%54 : Nat) : Node);let j:Node:=(((args/1188)%54 : Nat) : Node)
  let e:=decide (args/64152=1)
  if tag≤10 || (24≤tag && tag≤34) then return (⟨tag,f,i,j,[],0,e⟩,p)
  if tag=35 || tag=36 || (37≤tag && tag≤51) then
    let (c,p)←Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.readQ p
    return (⟨tag,f,i,j,[],c,e⟩,p)
  let (c,p)←Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.readQ p;let (den,p)←CompactStream.readNat p
  let (w,p)←CompactStream.readList readMono p
  let t:=w.map (fun (n,z)=>
    let a:Node:=((n%54 : Nat) : Node);let b:Node:=(((n/54)%54 : Nat) : Node)
    let atom : Atom 54:=if n<2916 then .norm a else if n<5832 then .rod a b else .cross a b
    ((z:ℚ)/den,atom))
  return (⟨tag,f,i,j,t,c,e⟩,p)
def readLeaf : CompactStream.Reader Leaf:=fun p=>do
  let (c,p)←CompactStream.readNat p;let (r,p)←Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.readQ p;let (u,p)←Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.readQ p;let (v,p)←Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.readQ p
  let (a,p)←CompactStream.readList readRule p
  let (w,p)←CompactStream.readList CompactStream.readInt p
  return (⟨c,r,u,v,a,w⟩,p)
def readBook : CompactStream.Reader Book:=fun p=>do
  let (k,p)←CompactStream.readNat p;let (b,p)←CompactStream.readNat p
  let (a,p)←CompactStream.readList readRule p;let (v,p)←CompactStream.readList readLeaf p
  return (⟨(k:Nat),decide (b=1),a,v⟩,p)

noncomputable section
def Rule.holds (r : Rule) (k : Cell) (v : Node→Point) := if r.equality then eval v (r.terms k)=(r.cost:ℝ) else eval v (r.terms k)≤(r.cost:ℝ)
theorem eval_add (v : Node→Point) (a b : Polynomial) : eval v (a++b)=eval v a+eval v b:=by
  induction a with
  | nil=>simp [eval]
  | cons x xs ih=>rcases x with ⟨w,t⟩;simp [eval,ih,add_assoc]

theorem eval_times (v : Node→Point) (w : ℚ) (a : Polynomial) : eval v (times w a)=(w:ℝ)*eval v a:=by
  induction a with
  | nil=>simp [eval,times]
  | cons x xs ih=>rcases x with ⟨c,t⟩;simp only [times,List.map_cons,eval] at ih ⊢;push_cast;rw [ih];ring

theorem ledger (k : Cell) (v : Node→Point) (items : List (Rule×Int))
    (signs : ∀ r∈items,r.1.equality=true ∨ 0≤r.2)
    (actual : ∀ r∈items,r.1.holds k v) :
    eval v (items.flatMap (fun (r,w)=>times (w:ℚ) (r.terms k)))≤
      (((items.map (fun (r,w)=>r.cost*(w:ℚ))).sum:ℚ):ℝ):=by
  induction items with
  | nil=>simp [eval]
  | cons x xs ih=>
    rcases x with ⟨r,w⟩
    have h:=actual (r,w) List.mem_cons_self
    have paid : (w:ℝ)*eval v (r.terms k)≤(r.cost:ℝ)*(w:ℝ):=by
      by_cases eq:r.equality=true
      · have same:eval v (r.terms k)=(r.cost:ℝ):=by simpa [Rule.holds,eq] using h
        rw [same,mul_comm]
      · have low:eval v (r.terms k)≤(r.cost:ℝ):=by simpa [Rule.holds,eq] using h
        have non:=((signs _ List.mem_cons_self).resolve_left eq)
        simpa only [mul_comm (r.cost:ℝ)] using mul_le_mul_of_nonneg_left low (show (0:ℝ)≤w by exact_mod_cast non)
    have tail:=ih (fun r hr=>signs r (List.mem_cons_of_mem _ hr)) (fun r hr=>actual r (List.mem_cons_of_mem _ hr))
    simpa only [List.flatMap_cons,List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_mul,Rat.cast_intCast,
      eval_add,eval_times] using add_le_add (show ((w:ℚ):ℝ)*eval v (r.terms k)≤((r.cost*(w:ℚ):ℚ):ℝ) by exact_mod_cast paid) tail


theorem impossible (s : Book) (v : Leaf) (ok : v.valid s=true) (V : Node→Point)
    (actual : ∀ a∈s.laws++v.extra,a.holds s.key V) : False:=by
  simp only [Leaf.valid,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨budget,_⟩,signs⟩,check⟩:=ok
  have non:=DiskCovering.Energy.Schur.Exact.HermitianSchur.check_sound (v.terms s) check V
  have bound:=ledger s.key V (v.items s) (fun item m=>by simpa using List.all_eq_true.mp signs item m)
    (fun item m=>actual _ (List.of_mem_zip m).1)
  have neg : (v.bill s:ℝ)<0:=by exact_mod_cast (of_decide_eq_true budget).2
  exact (not_lt_of_ge (le_trans non bound) neg).elim

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair
