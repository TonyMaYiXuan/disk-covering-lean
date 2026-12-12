module

public import DiskCovering.N14.Upper.Input
public import DiskCovering.N14.Root.Realization

@[expose] public section

namespace DiskCovering.N14.Upper
open Root (chartVariable)
open Geometry.Basic (vsmul)
open Root.PolynomialSemantics
open Geometry.Rod.MeshCertificate

def orientationExpr (a b c : ℕ) : Expr :=
  let p := Root.Program.point a
  let q := Root.Program.point b
  let r := Root.Program.point c
  (q.1-p.1)*(r.2-p.2) - (q.2-p.2)*(r.1-p.1)

def positiveExpressions : Step → List Expr
  | .insert a b c u => [orientationExpr a b c, orientationExpr a b u,
      orientationExpr b c u, orientationExpr c a u]
  | .flip a b c d => [orientationExpr a b c, orientationExpr a c d,
      orientationExpr a b d, orientationExpr b c d]
  | .edge a b c u | .merge a b c u =>
      [orientationExpr a b c, orientationExpr a u c, orientationExpr u b c]

def zeroExpressions : Step → List Expr
  | .edge a b _ u | .merge a b _ u => [orientationExpr a b u]
  | _ => []

def meshPositive : List Expr := Input.steps.flatMap positiveExpressions
def meshZero : List Expr := Input.steps.flatMap zeroExpressions

/-- One fixed rational witness replaces the divided circumcenter formula. -/
def witnessList : List (Expr × Expr) :=
  let a := Root.Program.a
  let b := Root.Program.b
  let d := Root.Program.d
  let h := Root.Program.h
  let p := Root.Program.point
  let eta : Expr := .const (2138592/1000000)
  [(a+h,d),(a+h,-d),p 24,p 25,(0,eta),p 26,
   (-a-h,d),p 27,(-a-h,-d),p 28,p 29,(0,-eta),p 30,p 31,
   (0,b-1),(0,1-b)]

def witness (i : ℕ) : Expr × Expr := witnessList[i]?.getD (0,0)
def centerFace (i : ℕ) : List ℕ := Root.Input.fullFaces[i]?.getD []
def witnessSquaredDistance (i j : ℕ) : Expr :=
  Root.Program.squaredDistance (witness i) (Root.Program.point (10+j))

def witnessEqualities : List Expr :=
  ((List.range 16).filter (fun i => decide (i ≠ 4 ∧ i ≠ 11))).flatMap fun i =>
    (centerFace i).map (fun j => witnessSquaredDistance i j - 1)

def witnessMargins : List Expr := [4,11].flatMap fun i =>
  (centerFace i).map (fun j => 1-witnessSquaredDistance i j)

noncomputable def witnessPoint (i : ℕ) : Point :=
  vsmul DiskCovering.N14.Root.radius (Real.sqrt chartVariable*(witness i).1.eval chartVariable,
    (witness i).2.eval chartVariable)

end DiskCovering.N14.Upper
