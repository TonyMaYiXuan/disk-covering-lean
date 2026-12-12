module

public import DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxMany
public import DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxSelector
public import Std.Data.HashMap.Basic

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFlux
open Whole.Eleven.ElevenGraph Whole.Eleven.ElevenCatalog DeepGeometry.Flux.DeepFlux B18.K9.Shell.Ears.NinePath.Ring B18.K9.Shell.Ears.NinePath.Ring.Ledgers
open scoped Fin.NatCast

structure Profile where
  dx : Nat
  dy : Nat
  dz : Nat
  ax : Int
  ay : Int
  az : Int
  px : Nat
  py : Nat
  pz : Nat
  fees : List (Nat × Int)
  deriving Inhabited

abbrev Direction := List (Int × Int)
abbrev Index := Std.HashMap Direction Nat
def directions (rs : List B18.K9.Shell.Ears.NinePath.Ring.Faces.Row) : Index :=
  rs.zipIdx.foldl (fun bank (r,i)=>bank.insert [(r.wx,r.kx),(r.wy,r.ky),(r.wz,r.kz)] i) {}
def books (r : List B18.K9.Shell.Ears.NinePath.Ring.Faces.Row) := r.toArray
def emptyRow : B18.K9.Shell.Ears.NinePath.Ring.Faces.Row := ⟨0,0,0,0,0,0,0,0⟩
def atPrice (rs : Array B18.K9.Shell.Ears.NinePath.Ring.Faces.Row) (f : FacePayment) := rs.getD f.ref emptyRow
def supports (rs : Array B18.K9.Shell.Ears.NinePath.Ring.Faces.Row) (R : Rates) (f : FacePayment) : Bool :=
  decide (f.ref<rs.size) && coversRow R f (atPrice rs f)

def terms (q : Profile) (j : Rim) : List StarTerm :=
  [⟨.inr 0,((q.dx-4:Nat):Fin 6),q.ax,q.px⟩,
   ⟨.inr 1,((q.dy-4:Nat):Fin 6),q.ay,q.py⟩,
   ⟨.inl j,((q.dz-4:Nat):Fin 6),q.az,q.pz⟩]

def role (j : Rim) (i : Site) : Nat := if i=shellIndex j then 4 else kind i
def word (letters : List Nat) : Nat := (letters.mergeSort (fun a b=>decide (a≤b))).foldl (fun n a=>5*n+a) 0

def fees (q : Profile) (j : Rim) (ts : Finset Tile) (t : Tile) (a b : Site) : Int :=
  let tag (s : Tile):=word ((pointsOf s).map (role j))
  let u:=tag t
  ∑s∈ts,if a∈s ∧ b∈s then
    let v:=tag s
    if u=v then 0 else
      let key:=(word [role j a,role j b]*125+min u v)*125+max u v
      let d:=((q.fees.find? (fun a=>decide (a.1=key))).map Prod.snd).getD 0
      if u<v then d else -d
  else 0

def tap (q : Profile) (lookup : Index) (j : Rim) (ts : Finset Tile) (R : Rates) (t : Tile) : Option FacePayment := do
  let [a,b,c]:=pointsOf t | none
  let h:ℚ:=ceiling R t
  let charge (i : Site) (s : Int) : (Int × Int) × (Site × Int) :=
    ((⌈(10000:ℚ)*(R.angle i:ℚ)/h⌉,⌈(40000:ℚ)*((s:ℚ)+R.side i)/h⌉),(i,s))
  let rows:=[charge a (fees q j ts t b c),charge b (fees q j ts t a c),charge c (fees q j ts t a b)]
  let sorted:=rows.mergeSort (fun a b=>decide (a.1.1 < b.1.1 ∨ a.1.1 = b.1.1 ∧ a.1.2 ≤ b.1.2))
  let ref←lookup[sorted.map Prod.fst]?
  let [(_,x,u),(_,y,v),(_,z,w)]:=sorted | none
  return ⟨x,y,z,u,v,w,ref⟩

def fullFare (bank : Array B18.K9.Shell.Ears.NinePath.Ring.Faces.Row) (R : Rates) (es : List FacePayment) :=
  (es.map (fun f=>ceiling R f.tile*(atPrice bank f).fare)).sum

def lowTurn (ss : List StarTerm) : ℚ :=
  let k:=(ss.map DeepGeometry.Flux.DeepFlux.StarTerm.angle).sum
  2*(k:ℚ)*(if 0≤k then 3.141592 else 3.141593)

def accepts (bank : Array B18.K9.Shell.Ears.NinePath.Ring.Faces.Row) (ss : List StarTerm) (m : Fin 1038) (ear : Bool) (es : List FacePayment) : Bool :=
  let ts:=es.map DeepGeometry.Flux.DeepFlux.FacePayment.tile
  let R:=starring ss
  decide (ts.Nodup ∧ ts.toFinset=tiles m ∧ (fullFare bank R es:ℚ)/1000000<100000*floor ear+lowTurn ss) &&
    (ss.all (fun s=>decide ((meeting m s.site).card=K11.Star.ElevenLow.degree s.key)) &&
      (es.all (supports bank R) && balanced (es.flatMap DeepGeometry.Flux.DeepFlux.FacePayment.terms)))

def candidate (q : Profile) (lookup : Index) (j : Rim) (m : Fin 1038) : Option (List FacePayment) :=
  let ts:=tiles m
  let R:=starring (terms q j)
  (ordered m).mapM (tap q lookup j ts R)

def eligible (profiles : List Profile) (bank : Array B18.K9.Shell.Ears.NinePath.Ring.Faces.Row) (lookup : Index)
    (m : Fin 1038) (j : Rim) (ear : Bool) : Bool :=
  let x:=(incident m 0).card
  let y:=(incident m 1).card
  let z:=(meeting m (shellIndex j)).card
  decide (max x y≤(if ear then 8 else 9)) &&
    profiles.any fun q=>decide ((q.dx,q.dy,q.dz)=(x,y,z)) &&
      (candidate q lookup j m).any (accepts bank (terms q j) m ear)

end DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFlux
