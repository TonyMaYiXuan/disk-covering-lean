module

public import DiskCovering.N14.Root.PolynomialSemantics
public import DiskCovering.N14.Root.RodBinding

@[expose] public section

/-! The single, division-free root16 program, with the original physical
node labels and original 44 edge order. Every equality is constructed from
these tables, rather than supplied as an unrelated zero polynomial. -/
namespace DiskCovering.N14.Root.Program
open Geometry.Basic (length)
open PolynomialSemantics

def z : Expr := .atom [0,1]
def a : Expr := .atom Input.a
def b : Expr := .atom Input.b
def d : Expr := .atom Input.d
def inverseRadius : Expr := .atom Input.inverseRadius
def u : Expr := .atom Input.u
def v : Expr := .atom Input.v
def c : Expr := inverseRadius + 1
def h : Expr := (c-a) * .const (1/2)

def points : List (Expr × Expr) :=
  [(c,1), (u+a,v+1-b), (0,inverseRadius),
   (-u-a,v+1-b), (-c,1), (-c,-1),
   (-u-a,-v-1+b), (0,-inverseRadius), (u+a,-v-1+b), (c,-1),
   (c,0), (a+h,1+d), (u,v), (-u,v), (-a-h,1+d),
   (-c,0), (-a-h,-1-d), (-u,-v), (u,-v), (a+h,-1-d),
   (a,0), (0,b), (-a,0), (0,-b),
   (h,b+d), (a,1), (-h,b+d), (-a,1),
   (-h,-b-d), (-a,-1), (h,-b-d), (a,-1)]

def point (i : ℕ) : Expr × Expr := points[i]?.getD (0,0)
def givenOrbitWeights : List Expr := Input.orbitWeights.map Expr.atom
def orbitWeights : List Expr := givenOrbitWeights ++
  [.const (1/4) - givenOrbitWeights.foldr (fun a b => a+b) 0]

def weight (i : ℕ) : Expr :=
  ((Input.weightOrbits.zip orbitWeights).find? (fun p => decide (i ∈ p.1))).map Prod.snd
    |>.getD 0

def weights : List Expr := (List.range 44).map weight

def squaredDistance (p q : Expr × Expr) : Expr :=
  z*(p.1-q.1)*(p.1-q.1) + (p.2-q.2)*(p.2-q.2)

def rod (e : ℕ × ℕ) : Expr := squaredDistance (point e.1) (point e.2) - 1

def forceCoordinate (i : ℕ) (coordinate : Bool) : Expr :=
  ((List.range 44).zip Input.activeEdges).foldr (fun item rest =>
    let edge := item.2
    let p := point edge.1
    let q := point edge.2
    let value := weight item.1 * (if coordinate then p.2-q.2 else p.1-q.1)
    (if i = edge.1 then value else 0) - (if i = edge.2 then value else 0) + rest) 0

def radiusBinding : List Expr := [inverseRadius*(1-z)-(1+z)]
def normalization : List Expr := [weights.foldr (fun a b => a+b) 0 - 1]
def rods : List Expr := Input.activeEdges.map rod

def anchors : List Expr := (List.range 10).map fun i =>
  let p := point i
  z*p.1*p.1+p.2*p.2-inverseRadius*inverseRadius

def inactiveWitnesses : List Expr :=
  [ squaredDistance (a+h,d) (point 10) - 1,
    squaredDistance (a+h,d) (point 11) - 1,
    squaredDistance (a+h,d) (point 20) - 1,
    squaredDistance (0,b-1) (point 20) - 1,
    squaredDistance (0,b-1) (point 21) - 1,
    squaredDistance (0,b-1) (point 22) - 1 ]

def freeStationarity : List Expr := (List.range 22).flatMap fun i =>
  [forceCoordinate (10+i) false, forceCoordinate (10+i) true]

def anchorTangency : List Expr := (List.range 10).map fun i =>
  (point i).1 * forceCoordinate i true - (point i).2 * forceCoordinate i false

def identities : List Expr := radiusBinding ++ normalization ++ rods ++ anchors ++
  inactiveWitnesses ++ freeStationarity ++ anchorTangency

theorem points_length : points.length = 32 := by rfl

theorem identities_length : identities.length = 116 := by decide +kernel

end DiskCovering.N14.Root.Program
