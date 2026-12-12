module

public import DiskCovering.N25.Lower.Classification.B14OrientedForm

@[expose] public section

/-! One rounded signed rod triple per original Voronoi face. The shared
witness is eliminated before the rational matrix is built. Original-face
orientation is separately certified on the physical side. -/

namespace DiskCovering.N25.Lower.Classification.B14AnnularForm
open Geometry.Basic (cross length)

open DiskCovering.N25.Lower.Classification.B14OrientedForm

abbrev V := Fin 39
abbrev I := Fin 14
abbrev T := Terms 39
def floorArea : ℚ := 3020959951/1000000000
def U : ℚ := 23914631173811/100000000000000
def cap : ℚ := (129903811/100000000)*U^2
def Z (i : I) : V := ⟨i.val,by omega⟩
def O (i : I) : V := ⟨14+i.val,by omega⟩

def cycle (v : I → V) : T := (List.finRange 14).map fun i => (1/2,.cross (v i) (v (i+1)))

structure Face where
  a : V
  b : V
  c : V
  u : Int
  v : Int
  w : Int
  uv : Int
  vw : Int
  uw : Int

def price (a : Int) : ℚ := (a:ℚ)/10000000000
def clipped (a : Int) : ℚ := (a:ℚ)/40000000000000000

def Face.total (f : Face) : ℚ := price f.u+price f.v+price f.w

def Face.check (f : Face) : Bool := decide (0<f.total ∧
  clipped f.uv*f.total≤price f.u*price f.v ∧ clipped f.vw*f.total≤price f.v*price f.w ∧
  clipped f.uw*f.total≤price f.u*price f.w)

def Face.item (f : Face) : Item 39 :=
  ⟨[(clipped f.uv,.rod f.a f.b),(clipped f.vw,.rod f.b f.c),(clipped f.uw,.rod f.a f.c)],
    f.total*U^2,false,1⟩

def Face.area (f : Face) : T := [(1/2,.cross f.a f.b),(1/2,.cross f.b f.c),(1/2,.cross f.c f.a)]

structure Row where
  first : Array Int
  last : Array Int
  unit : Array Int
  band : List Face
  core : List Face
  allPrice : Int
  bandPrice : Int
  corePrice : Int
  energetic : Bool

abbrev Triangle := V × V × V

structure Shape where
  band : List Triangle
  core : List Triangle
  chargeCore : Bool
  deriving DecidableEq

def Face.triangle (f : Face) : Triangle := (f.a,f.b,f.c)

def footprint (r : Row) : Shape :=
  ⟨r.band.map Face.triangle,r.core.map Face.triangle,decide (r.corePrice≠0)⟩

def switchItem (r : Row) (i : I) : Item 39 :=
  let p := price r.first[i.val]!
  let q := price r.last[i.val]!
  ⟨[(p,.rod (Z i) (O i)),(q,.rod (Z i) (O (i+1)))],(p+q)*U^2,false,1⟩

def normItem (r : Row) (i : I) : Item 39 :=
  ⟨[(1,.norm (Z i))],1,true,price r.unit[i.val]!⟩

def remaining (faces : List Face) : T := cycle O++scale (-1) (faces.flatMap Face.area)

def areaItem (faces : List Face) (p : Int) : Item 39 :=
  ⟨remaining faces,(34-(faces.length:ℚ))*cap,false,price p⟩

def active (r : Row) : List Face := if r.corePrice=0 then r.band else r.band++r.core

def chords : T := (List.finRange 14).map fun i => (1/5,.rod (Z i) (Z (i+1)))

def objective (r : Row) : T := if r.energetic then cycle Z++chords else cycle Z
def lowerTarget (r : Row) : ℚ := if r.energetic then 359/100 else floorArea

def items (r : Row) : List (Item 39) :=
  (List.finRange 14).map (switchItem r) ++ (List.finRange 14).map (normItem r) ++
    ((r.band++r.core).map Face.item) ++ [areaItem [] r.allPrice,areaItem r.band r.bandPrice,
    areaItem (active r) r.corePrice]

def check (r : Row) : Bool :=
  (decide (r.first.size=14 ∧ r.last.size=14 ∧ r.unit.size=14) &&
  (List.finRange 14).all (fun i => decide (0≤price r.first[i.val]!+price r.last[i.val]!)) &&
  (r.band++r.core).all Face.check) && budgetCheck (objective r) (items r) (lowerTarget r)

structure PublicBlock where
  shapes : List Shape
  rows : List Row
  checked : rows.all check = true
  aligned : rows.map footprint=shapes

end DiskCovering.N25.Lower.Classification.B14AnnularForm
