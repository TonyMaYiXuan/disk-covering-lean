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

def variableNamesImpl : Fin 36 → String := (fun k => match k.val with
  | 0 => "x0"
  | 1 => "y0"
  | 2 => "x1"
  | 3 => "y1"
  | 4 => "x2"
  | 5 => "y2"
  | 6 => "x3"
  | 7 => "y3"
  | 8 => "x4"
  | 9 => "y4"
  | 10 => "x5"
  | 11 => "y5"
  | 12 => "x6"
  | 13 => "x11"
  | 14 => "y11"
  | 15 => "x15"
  | 16 => "y15"
  | 17 => "x16"
  | 18 => "y16"
  | 19 => "x17"
  | 20 => "r"
  | 21 => "lambda0"
  | 22 => "lambda1"
  | 23 => "lambda2"
  | 24 => "lambda3"
  | 25 => "lambda4"
  | 26 => "lambda5"
  | 27 => "lambda6"
  | 28 => "lambda7"
  | 29 => "lambda8"
  | 30 => "lambda9"
  | 31 => "lambda10"
  | 32 => "lambda11"
  | 33 => "lambda12"
  | 34 => "lambda13"
  | _ => "lambda14")
@[simp] theorem variableNamesImpl_0 : variableNamesImpl 0 = "x0" := rfl
@[simp] theorem variableNamesImpl_1 : variableNamesImpl 1 = "y0" := rfl
@[simp] theorem variableNamesImpl_2 : variableNamesImpl 2 = "x1" := rfl
@[simp] theorem variableNamesImpl_3 : variableNamesImpl 3 = "y1" := rfl
@[simp] theorem variableNamesImpl_4 : variableNamesImpl 4 = "x2" := rfl
@[simp] theorem variableNamesImpl_5 : variableNamesImpl 5 = "y2" := rfl
@[simp] theorem variableNamesImpl_6 : variableNamesImpl 6 = "x3" := rfl
@[simp] theorem variableNamesImpl_7 : variableNamesImpl 7 = "y3" := rfl
@[simp] theorem variableNamesImpl_8 : variableNamesImpl 8 = "x4" := rfl
@[simp] theorem variableNamesImpl_9 : variableNamesImpl 9 = "y4" := rfl
@[simp] theorem variableNamesImpl_10 : variableNamesImpl 10 = "x5" := rfl
@[simp] theorem variableNamesImpl_11 : variableNamesImpl 11 = "y5" := rfl
@[simp] theorem variableNamesImpl_12 : variableNamesImpl 12 = "x6" := rfl
@[simp] theorem variableNamesImpl_13 : variableNamesImpl 13 = "x11" := rfl
@[simp] theorem variableNamesImpl_14 : variableNamesImpl 14 = "y11" := rfl
@[simp] theorem variableNamesImpl_15 : variableNamesImpl 15 = "x15" := rfl
@[simp] theorem variableNamesImpl_16 : variableNamesImpl 16 = "y15" := rfl
@[simp] theorem variableNamesImpl_17 : variableNamesImpl 17 = "x16" := rfl
@[simp] theorem variableNamesImpl_18 : variableNamesImpl 18 = "y16" := rfl
@[simp] theorem variableNamesImpl_19 : variableNamesImpl 19 = "x17" := rfl
@[simp] theorem variableNamesImpl_20 : variableNamesImpl 20 = "r" := rfl
@[simp] theorem variableNamesImpl_21 : variableNamesImpl 21 = "lambda0" := rfl
@[simp] theorem variableNamesImpl_22 : variableNamesImpl 22 = "lambda1" := rfl
@[simp] theorem variableNamesImpl_23 : variableNamesImpl 23 = "lambda2" := rfl
@[simp] theorem variableNamesImpl_24 : variableNamesImpl 24 = "lambda3" := rfl
@[simp] theorem variableNamesImpl_25 : variableNamesImpl 25 = "lambda4" := rfl
@[simp] theorem variableNamesImpl_26 : variableNamesImpl 26 = "lambda5" := rfl
@[simp] theorem variableNamesImpl_27 : variableNamesImpl 27 = "lambda6" := rfl
@[simp] theorem variableNamesImpl_28 : variableNamesImpl 28 = "lambda7" := rfl
@[simp] theorem variableNamesImpl_29 : variableNamesImpl 29 = "lambda8" := rfl
@[simp] theorem variableNamesImpl_30 : variableNamesImpl 30 = "lambda9" := rfl
@[simp] theorem variableNamesImpl_31 : variableNamesImpl 31 = "lambda10" := rfl
@[simp] theorem variableNamesImpl_32 : variableNamesImpl 32 = "lambda11" := rfl
@[simp] theorem variableNamesImpl_33 : variableNamesImpl 33 = "lambda12" := rfl
@[simp] theorem variableNamesImpl_34 : variableNamesImpl 34 = "lambda13" := rfl
@[simp] theorem variableNamesImpl_35 : variableNamesImpl 35 = "lambda14" := rfl
def variableNames : Fin 36 → String := variableNamesImpl

def centerExprImpl : Fin 21 → EPoint := (fun k => match k.val with
  | 0 => (.var 0, .var 1)
  | 1 => (.var 2, .var 3)
  | 2 => (.var 4, .var 5)
  | 3 => (.var 6, .var 7)
  | 4 => (.var 8, .var 9)
  | 5 => (.var 10, .var 11)
  | 6 => (.var 12, 0)
  | 7 => (.var 6, -.var 7)
  | 8 => (.var 4, -.var 5)
  | 9 => (.var 2, -.var 3)
  | 10 => (.var 0, -.var 1)
  | 11 => (.var 13, .var 14)
  | 12 => (.var 17, -.var 18)
  | 13 => (.var 15, -.var 16)
  | 14 => (.const (43 / 100), 0)
  | 15 => (.var 15, .var 16)
  | 16 => (.var 17, .var 18)
  | 17 => (.var 19, 0)
  | 18 => (.var 13, -.var 14)
  | 19 => (.var 8, -.var 9)
  | _ => (.var 10, -.var 11))
@[simp] theorem centerExprImpl_0 : centerExprImpl 0 = (.var 0, .var 1) := rfl
@[simp] theorem centerExprImpl_1 : centerExprImpl 1 = (.var 2, .var 3) := rfl
@[simp] theorem centerExprImpl_2 : centerExprImpl 2 = (.var 4, .var 5) := rfl
@[simp] theorem centerExprImpl_3 : centerExprImpl 3 = (.var 6, .var 7) := rfl
@[simp] theorem centerExprImpl_4 : centerExprImpl 4 = (.var 8, .var 9) := rfl
@[simp] theorem centerExprImpl_5 : centerExprImpl 5 = (.var 10, .var 11) := rfl
@[simp] theorem centerExprImpl_6 : centerExprImpl 6 = (.var 12, 0) := rfl
@[simp] theorem centerExprImpl_7 : centerExprImpl 7 = (.var 6, -.var 7) := rfl
@[simp] theorem centerExprImpl_8 : centerExprImpl 8 = (.var 4, -.var 5) := rfl
@[simp] theorem centerExprImpl_9 : centerExprImpl 9 = (.var 2, -.var 3) := rfl
@[simp] theorem centerExprImpl_10 : centerExprImpl 10 = (.var 0, -.var 1) := rfl
@[simp] theorem centerExprImpl_11 : centerExprImpl 11 = (.var 13, .var 14) := rfl
@[simp] theorem centerExprImpl_12 : centerExprImpl 12 = (.var 17, -.var 18) := rfl
@[simp] theorem centerExprImpl_13 : centerExprImpl 13 = (.var 15, -.var 16) := rfl
@[simp] theorem centerExprImpl_14 : centerExprImpl 14 = (.const (43 / 100), 0) := rfl
@[simp] theorem centerExprImpl_15 : centerExprImpl 15 = (.var 15, .var 16) := rfl
@[simp] theorem centerExprImpl_16 : centerExprImpl 16 = (.var 17, .var 18) := rfl
@[simp] theorem centerExprImpl_17 : centerExprImpl 17 = (.var 19, 0) := rfl
@[simp] theorem centerExprImpl_18 : centerExprImpl 18 = (.var 13, -.var 14) := rfl
@[simp] theorem centerExprImpl_19 : centerExprImpl 19 = (.var 8, -.var 9) := rfl
@[simp] theorem centerExprImpl_20 : centerExprImpl 20 = (.var 10, -.var 11) := rfl
def centerExpr : Fin 21 → EPoint := centerExprImpl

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
