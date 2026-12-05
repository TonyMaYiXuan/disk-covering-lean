module

public import DiskCovering.Basic
public import DiskCovering.N24.Root.Differentiation
public import DiskCovering.N24.Root.ChartData

@[expose] public section

namespace DiskCovering.N24.Root
open scoped BigOperators

abbrev Vector := Fin 42 → ℝ
abbrev EPoint := Expr 42 × Expr 42

def chartIndex (i : Fin 24) : Fin 42 := ⟨i.val, by omega⟩
def multiplierIndex (i : Fin 18) : Fin 42 := ⟨24 + i.val, by omega⟩

def subE (a b : EPoint) : EPoint := (a.1-b.1,a.2-b.2)
def dotE (a b : EPoint) : Expr 42 := a.1*b.1+a.2*b.2
def detE (a b : EPoint) : Expr 42 := a.1*b.2-a.2*b.1

def pairE (a b : EPoint) : Expr 42 :=
  let A := 1 + dotE a a - Expr.var 23
  let B := 1 + dotE b b - Expr.var 23
  Expr.sq A * dotE b b + Expr.sq B * dotE a a - 2*A*B*dotE a b - 4*Expr.sq (detE a b)

def triE (a b c : EPoint) : Expr 42 :=
  let u := subE b a
  let v := subE c a
  let w := subE c b
  dotE u u * dotE v v * dotE w w - 4*Expr.var 23*Expr.sq (detE u v)

def constraints (k : Fin 18) : Expr 42 :=
  let row := activeContact k
  let g := match row.2.2 with
    | some c => triE (centerExpr row.1) (centerExpr row.2.1) (centerExpr c)
    | none => pairE (centerExpr row.1) (centerExpr row.2.1)
  Expr.const (contactScale k) * g

def gradientExpr (k : Fin 18) (j : Fin 24) : Expr 42 :=
  Expr.clean (Expr.partialDerivative (chartIndex j) (constraints k))

def kktTerm (j : Fin 24) (k : Fin 18) : Expr 42 :=
  Expr.clean (Expr.var (multiplierIndex k) * gradientExpr k j)

def stationarity (j : Fin 24) : Expr 42 :=
  (List.finRange 18).foldr (fun k p => kktTerm j k + p) (if j.val = 23 then -1 else 0)

def equations (i : Fin 42) : Expr 42 :=
  if h : i.val < 18 then constraints ⟨i.val,h⟩ else stationarity ⟨i.val-18,by omega⟩

noncomputable def system (z : Vector) (i : Fin 42) : ℝ := Expr.eval (equations i) z

theorem constraint_zero {z : Vector} (h : system z = 0) (k : Fin 18) :
    Expr.eval (constraints k) z = 0 := by
  have e := congrFun h (⟨k.val, by omega⟩ : Fin 42)
  simpa [system,equations,k.isLt] using e

theorem stationarity_zero {z : Vector} (h : system z = 0) (j : Fin 24) :
    Expr.eval (stationarity j) z = 0 := by
  have e := congrFun h (⟨18+j.val, by omega⟩ : Fin 42)
  simpa [system,equations,show ¬18+j.val<18 by omega] using e

theorem gradient_semantic (z : Vector) (k : Fin 18) (j : Fin 24) :
    Expr.eval (gradientExpr k j) z = deriv
      (fun t => Expr.eval (constraints k) (Function.update z (chartIndex j) t)) (z (chartIndex j)) := by
  rw [gradientExpr,Expr.clean_eval, (Expr.coordinate_derivative (constraints k) (chartIndex j) z).deriv]

end DiskCovering.N24.Root
