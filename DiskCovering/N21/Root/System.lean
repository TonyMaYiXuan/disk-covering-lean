module

public import DiskCovering.Basic
public import DiskCovering.N21.Root.Expression
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

/-! The actual 36-variable rational KKT system from
the offline certificate generator.  Coordinate 20 is the radius;
coordinates 21--35 are the fifteen multipliers.  The slot names and every
reflection below are the original physical labels, not an order quotient. -/

namespace DiskCovering.N21.Root
open scoped BigOperators

abbrev Vector := Fin 36 → ℝ
abbrev EPoint := Expr 36 × Expr 36

def variableNames : Fin 36 → String := ![
  "x0", "y0", "x1", "y1", "x2", "y2", "x3", "y3", "x4", "y4",
  "x5", "y5", "x6", "x11", "y11", "x15", "y15", "x16", "y16", "x17", "r",
  "lambda0", "lambda1", "lambda2", "lambda3", "lambda4", "lambda5", "lambda6",
  "lambda7", "lambda8", "lambda9", "lambda10", "lambda11", "lambda12", "lambda13", "lambda14"]

def centerExpr : Fin 21 → EPoint := ![
  (.var 0, .var 1), (.var 2, .var 3), (.var 4, .var 5),
  (.var 6, .var 7), (.var 8, .var 9), (.var 10, .var 11),
  (.var 12, 0), (.var 6, -.var 7), (.var 4, -.var 5),
  (.var 2, -.var 3), (.var 0, -.var 1), (.var 13, .var 14),
  (.var 17, -.var 18), (.var 15, -.var 16), (.const (43 / 100), 0),
  (.var 15, .var 16), (.var 17, .var 18), (.var 19, 0),
  (.var 13, -.var 14), (.var 8, -.var 9), (.var 10, -.var 11)]

noncomputable def centersAt (z : Vector) (i : Fin 21) : Point :=
  (Expr.eval (centerExpr i).1 z, Expr.eval (centerExpr i).2 z)

def boundaryPairs : Fin 7 → Fin 21 × Fin 21 :=
  ![(0, 10), (0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6)]

def contactTriangles : Fin 8 → Fin 21 × Fin 21 × Fin 21 :=
  ![(0, 1, 15), (2, 3, 16), (2, 15, 16), (4, 11, 16),
    (5, 6, 11), (6, 11, 18), (11, 17, 18), (15, 16, 17)]

def pointSub (a b : EPoint) : EPoint := (a.1 - b.1, a.2 - b.2)
def dot (a b : EPoint) : Expr 36 := a.1 * b.1 + a.2 * b.2
def cross (a b : EPoint) : Expr 36 := a.1 * b.2 - a.2 * b.1
def radiusExpr : Expr 36 := .var 20

def axisConstraint : Expr 36 :=
  Expr.sq (1 - (centerExpr 0).1) + Expr.sq (centerExpr 0).2 - Expr.sq radiusExpr

def boundaryConstraint (i j : Fin 21) : Expr 36 :=
  let a := centerExpr i
  let b := centerExpr j
  let aa : Expr 36 := .const (1 / 2) * (1 + dot a a - Expr.sq radiusExpr)
  let bb : Expr 36 := .const (1 / 2) * (1 + dot b b - Expr.sq radiusExpr)
  Expr.sq (aa * b.2 - bb * a.2) + Expr.sq (a.1 * bb - b.1 * aa) -
    Expr.sq (cross a b)

def triangleConstraint (i j k : Fin 21) : Expr 36 :=
  let u := pointSub (centerExpr j) (centerExpr i)
  let v := pointSub (centerExpr k) (centerExpr i)
  let w := pointSub (centerExpr k) (centerExpr j)
  dot u u * dot v v * dot w w - 4 * Expr.sq radiusExpr * Expr.sq (cross u v)

def constraints : Fin 15 → Expr 36 := ![
  axisConstraint,
  boundaryConstraint 0 1, boundaryConstraint 1 2, boundaryConstraint 2 3,
  boundaryConstraint 3 4, boundaryConstraint 4 5, boundaryConstraint 5 6,
  triangleConstraint 0 1 15, triangleConstraint 2 3 16,
  triangleConstraint 2 15 16, triangleConstraint 4 11 16,
  triangleConstraint 5 6 11, triangleConstraint 6 11 18,
  triangleConstraint 11 17 18, triangleConstraint 15 16 17]

def stationarity (j : Fin 21) : Expr 36 :=
  (List.finRange 15).foldr (fun k p =>
    Expr.var ⟨21 + k.val, by omega⟩ *
      Expr.partialDerivative ⟨j.val, by omega⟩ (constraints k) + p)
    (if j.val = 20 then 1 else 0)

def equations (i : Fin 36) : Expr 36 :=
  if h : i.val < 15 then constraints ⟨i.val, h⟩
  else stationarity ⟨i.val - 15, by omega⟩

noncomputable def system (z : Vector) (i : Fin 36) : ℝ := Expr.eval (equations i) z

theorem system_constraint (z : Vector) (i : Fin 15) :
    system z ⟨i.val, by omega⟩ = Expr.eval (constraints i) z := by
  simp [system, equations, i.isLt]

theorem system_zero_constraints {z : Vector} (hz : system z = 0) (i : Fin 15) :
    Expr.eval (constraints i) z = 0 := by
  rw [← system_constraint]
  exact congrFun hz ⟨i.val, by omega⟩

theorem slack_center (z : Vector) : centersAt z 14 = (43 / 100, 0) := by
  have h : centerExpr 14 = (.const (43 / 100), 0) := by rfl
  simp only [centersAt, h, Expr.eval]
  norm_num

end DiskCovering.N21.Root
