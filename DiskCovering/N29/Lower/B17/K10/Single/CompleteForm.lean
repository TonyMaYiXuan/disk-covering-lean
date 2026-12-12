module

public import DiskCovering.N29.Lower.B17.K10.Single.CompleteSites
meta import DiskCovering.N29.Lower.B17.K10.Single.CompleteSites
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.CompleteFrontier
open DiskCovering.N29.Lower.Exact.CirclePhaseSupport
def ownerArcs:Vector Phase 5:=#v[⟨(0/1),(19291/100000),(41095374901/50000000000),(56962098337/100000000000),(651/1000000000000000),(3659/1000000000000000),(821907498019349/1000000000000000)⟩,⟨(0/1),(19291/50000),(1755319353/5000000000),(93635151453/100000000000),(427/500000000000000),(2071/1000000000000000),(351063870600853/1000000000000000)⟩,⟨(0/1),(57873/100000),(-3060293037/12500000000),(96956767777/100000000000),(431/250000000000000),(9/10000000000000),(-244823442958277/1000000000000000)⟩,⟨(0/1),(19291/25000),(-9418853969/12500000000),(65743837387/100000000000),(1253/500000000000000),(927/250000000000000),(-150701663503499/200000000000000)⟩,⟨(709/20000),(19291/20000),(-1/1),(0/1),(0/1),(0/1),(-487648038177249/500000000000000)⟩]
structure RotationPrice where
  phase:ℚ
  cosine:ℚ
  sine:ℚ
  ce:ℚ
  se:ℚ
  deriving Inhabited
def rotationPrices:Vector RotationPrice 5:=#v[⟨(0/1),(1/1),(0/1),(0/1),(0/1)⟩,⟨(1/20),(9510565163/10000000000),(30901699437/100000000000),(4847/1000000000000000),(1237/250000000000000)⟩,⟨(1/10),(80901699437/100000000000),(58778525229/100000000000),(1237/250000000000000),(1237/500000000000000)⟩,⟨(3/20),(58778525229/100000000000),(80901699437/100000000000),(1237/500000000000000),(1237/250000000000000)⟩,⟨(19291/100000),(1755319353/5000000000),(93635151453/100000000000),(427/500000000000000),(2071/1000000000000000)⟩]
def rays:Vector (ℚ×ℚ×ℚ) 12:=#v[((1/1),(0/1),(1/25)),((1/1),(0/1),(3/50)),((1/1),(0/1),(7/100)),((1/1),(0/1),(9/100)),((1/1),(0/1),(3/25)),((0/1),(1/1),(1/4)),((0/1),(1/1),(1/2)),((0/1),(1/1),(3/4)),((0/1),(1/1),(1/1)),((0/1),(1/1),(3/2)),((1/1),(1/20),(1/10)),((1/1),(1/10),(3/20))]
theorem ownerArc_valid : ∀ h:Fin 5,let p:=ownerArcs.get h;let k:=h.val+1
    supported p=true ∧ p.lo=max 0 (1-((10-k:Nat):ℚ)*ownerCap) ∧ p.hi=min 1 (k*ownerCap):=by native_decide
theorem rotation_valid : ∀ h:Fin 5,let p:=rotationPrices.get h
    DiskCovering.Exact.Interval.RationalTrig50.checkCosPi (2*p.phase) ⟨p.cosine-p.ce,p.cosine+p.ce⟩=true ∧
    DiskCovering.Exact.Interval.RationalTrig50.checkSinPi (2*p.phase) ⟨p.sine-p.se,p.sine+p.se⟩=true ∧ 0≤p.ce ∧ 0≤p.se:=by native_decide
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.CompleteFrontier
end

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.CompleteFrontier
open Geometry.Basic (length)
open DiskCovering.Exact.Certificate
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster Zero.Classification.SeventeenTen.FanLength.ZeroSource
open B17Unit22.SecondFrontier DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle
open DiskCovering.Energy.Schur.Exact.HermitianSchur
open scoped BigOperators Classical Fin.NatCast

structure Charge where
  kind:Nat
  j:Nat
  h:Nat
  deriving Inhabited
abbrev Law:=Sum Rule Charge
structure Chart where
  shape:Fin 4
  path:Nat
  radius:ℚ
  u:ℚ
  v:ℚ
  invoice:List (Law×Int)
  deriving Inhabited

def cyc (s:Chart):=cycle s.shape
def position (s:Chart) (i:Nat) := (cyc s).getD i default
def xNode (s:Chart) (i:Nat):=crossNode (position s i).a
def fullRange (s:Chart):List Node:=(List.finRange 54).filter (fun v=>decide (v.val<44 ∨ v∈(cyc s).map (fun e=>crossNode e.a)))
def rimTerms (xs:List Node):Polynomial:=(xs.zip (xs.rotate 1)).flatMap (fun (a,b)=>times (1/2) (im a b))
def edgeArea (x y z:Node):=det (x,y,z)
def fullShell (s:Chart):=(cyc s).map (fun e=>shellNode e.a)
def fullEvent (s:Chart):=(cyc s).map (fun e=>crossNode e.a)
def allShell:List Node:=(List.finRange 10).map shellNode
def error (j:Fin 5):ℚ:=let p:=rotationPrices.get j;20*(441631/100000)^2*(p.ce+p.se)
def negVariation (j:Fin 5):Polynomial:=
  let p:=rotationPrices.get j
  (List.finRange 10).flatMap (fun i=>let a:=ownerNode i;let b:=ownerNode (i+1)
    times (-1) (norm a)++times (-1) (norm b)++times (2*p.cosine) (re a b)++times (2*p.sine) (im a b))

def adjacentCore (z:Core):List Core:=(List.finRange 12).filter (fun i=>decide (i≠z ∧
  ∃ f:Core,i∈verts (corner 421 f) ∧ z∈verts (corner 421 f)))
def deepIndex (j:Nat):Core:=if j=0 then 10 else 11
def shellFloor:ℚ:=268416/10000-10*Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.faceHi
def normalFloor:ℚ:=1306/10
def jointFloor:ℚ:=13960/100
def rayFloor (j:Fin 12):ℚ:=
  let (a,b,c):=rays.get j;let t:=min b (2*c)
  a*shellFloor+(b-t)*normalFloor+t*jointFloor

def Charge.parameters (a:Charge) (s:Chart):Polynomial:=
  let j:=a.j;let h:=a.h;let e:=position s j
  let x:=shellNode e.a;let y:=shellNode e.b;let z:=crossNode e.a
  let u:=faceNode (faceCore e.inner);let v:=faceNode e.outer
  match a.kind with
  | 1=>(fullRange s).flatMap norm
  | 2=>norm z
  | 3=>rod z x++times (-1) (rod z y)
  | 4=>rod z x++rod z y
  | 5=>norm u
  | 6=>times (-1) (norm v)
  | 7=>times (-1) (re z v)
  | 8=>times (-1) (products (difference y x) (difference u z) im)
  | 9=>times (-1) (products (difference y x) (difference z v) im)
  | 10=>times (-1) (products (difference z u) (difference v z) re)
  | 11=>edgeArea u x z++edgeArea u y z
  | 12=>edgeArea v x z++edgeArea v y z
  | 13=>rod z x++times (-1) (rod z (h:Node))
  | 14=>(fullShell s).flatMap norm
  | 15=>times (-1) ((fullShell s).flatMap norm)
  | 16=>times (-1) (rimTerms (fullEvent s))
  | 17=>let p:=arc (cyc s).length (h-j);let t:=xNode s h
        times (-p.cosine) (re z t)++times (-p.sine) (im z t)
  | 18=>let p:=ownerArcs.get ((h-1:Nat):Fin 5);let left:= ownerNode (j:Slot10);let right:= ownerNode ((j:Slot10)+(h:Slot10))
        times (-p.cosine) (re left right)++times (-p.sine) (im left right)
  | 19=>times (-1) ((List.finRange 10).flatMap (fun i=>rod (ownerNode i) (ownerNode (i+1))))
  | 20=>negVariation (j:Fin 5)
  | 21=>let i:=deepIndex j;(adjacentCore i).flatMap (fun t=>times (3446/10000) (rod (coreNode i) (coreNode t)))
  | 22=>let (a,b,c):=rays.get (j:Fin 12)
        times (-a) (rimTerms allShell)++times (-b) providerNorm++times c (negVariation 2)
  | _=>[]

def Charge.fee (a:Charge) (s:Chart):ℚ:=
  let j:=a.j;let h:=a.h;let N:=(cyc s).length
  match a.kind with
  | 1=>(fullRange s).length*(q+1)^2
  | 2|5=>(q-2)^2
  | 4=>2
  | 6|7=> -(q-2)^2
  | 14=>N*(q-1)^2
  | 15=> -(N:ℚ)*(q-3)^2
  | 16=> -177711/10000
  | 17=>(q-2)^2*(arc N (h-j)).intercept
  | 18=>DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.ProviderArc.ceiling (ownerArcs.get ((h-1:Nat):Fin 5))
  | 20=>error (j:Fin 5)
  | 21=>(adjacentCore (deepIndex j)).length*4*(3446/10000)
  | 22=> -(rayFloor (j:Fin 12))+(rays.get (j:Fin 12)).2.2*error 2
  | _=>0
def Charge.equality (a:Charge):Bool:=a.kind==2 || a.kind==3 || a.kind==11 || a.kind==12
def Charge.rule (a:Charge) (s:Chart):Rule:=⟨999,0,0,0,a.parameters s,a.fee s,a.equality⟩
def asRule (s:Chart):Law→Rule
  | .inl a=>a
  | .inr t=>t.rule s
def Chart.base (s:Chart):Book:=⟨421,false,s.invoice.map (fun row=>asRule s row.1),[]⟩
def Chart.leaf (s:Chart):Leaf:=⟨s.path,s.radius,s.u,s.v,[],s.invoice.map Prod.snd⟩
def chargeScope (s:Chart) (a:Charge):=decide (1≤a.kind ∧ a.kind≤22 ∧
  (2≤a.kind ∧ a.kind≤13 → a.j<(cyc s).length) ∧ (a.kind=13→a.h<22) ∧
  (a.kind=17→a.j<a.h ∧ a.h<(cyc s).length) ∧ (a.kind=18→a.j<10 ∧ 1≤a.h ∧ a.h≤5) ∧
  (a.kind=20→a.j<5) ∧ (a.kind=21→a.j<2) ∧ (a.kind=22→a.j<12))
def scope (s:Chart):Law→Bool
  | .inl a=> a.valid 421 && roles 421 false a && surface a 421 && edgeScope a s.base s.leaf &&
      rectangleValid a s.base s.leaf && decide (1≤a.kind ∧ a.kind≤10 ∨ 24≤a.kind ∧ a.kind≤57)
  | .inr a=>chargeScope s a
def Chart.valid (s:Chart):=s.leaf.valid s.base && radiusGood s.leaf && s.invoice.all (fun row=>scope s row.1)

def readLine:CompactStream.Reader (Law×Int):=fun p=>do
  let (t,p)←CompactStream.readNat p
  if t=0 then
    let (a,p)←readRule p;let (w,p)←CompactStream.readInt p;return ((.inl a,w),p)
  else if t=1 then
    let (k,p)←CompactStream.readNat p;let (j,p)←CompactStream.readNat p;let (h,p)←CompactStream.readNat p
    let (w,p)←CompactStream.readInt p;return ((.inr ⟨k,j,h⟩,w),p)
  else none
def readChart:CompactStream.Reader Chart:=fun p=>do
  let (a,p)←CompactStream.readNat p;let (path,p)←CompactStream.readNat p
  let (r,p)←Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.readQ p;let (u,p)←Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.readQ p;let (v,p)←Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.readQ p
  let (lines,p)←CompactStream.readList readLine p
  if h:a<4 then return (⟨⟨a,h⟩,path,r,u,v,lines⟩,p) else none

end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.CompleteFrontier
