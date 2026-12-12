module

public import DiskCovering.N28.Root.Expression

@[expose] public section

namespace DiskCovering.N28.Root
open Expr

def qIndex (j : Fin 28) : Fin 52 := ⟨j.val, by omega⟩
def muIndex (k : Fin 23) : Fin 52 := ⟨29+k.val, by omega⟩

def coordinateExpr : Coordinate → Expr
  | none => .lit 0
  | some (j,negate) => if negate then .neg (.coord (qIndex j)) else .coord (qIndex j)

abbrev EPoint := Expr × Expr

def centerExpr (i : Fin 28) : EPoint :=
  (coordinateExpr (centerMap i).1, coordinateExpr (centerMap i).2)

noncomputable def pointAt (x : Vector) (p : EPoint) : Point := (eval x p.1, eval x p.2)
noncomputable def centerAt (x : Vector) (i : Fin 28) : Point := pointAt x (centerExpr i)

def minus (a b : Expr) := plus a (negative b)
def divide (a b : Expr) := prod a (.inv b)
def square (a : Expr) := prod a a
def subPoint (a b : EPoint) : EPoint := (minus a.1 b.1, minus a.2 b.2)
def normSq (a : EPoint) := plus (square a.1) (square a.2)
def determinant (a b : EPoint) := minus (prod a.1 b.2) (prod a.2 b.1)

/-- Plus square-root branch of the directed boundary perpendicular bisector. -/
def boundaryWitness (a b : EPoint) : EPoint :=
  let d := subPoint b a
  let dd := normSq d
  let t := prod (.lit (1/2)) (minus (normSq b) (normSq a))
  let k : Expr := .sqrt (divide (minus dd (square t)) (square dd))
  (plus (divide (prod d.1 t) dd) (prod d.2 k),
   minus (divide (prod d.2 t) dd) (prod d.1 k))

def circumcenter (a b c : EPoint) : EPoint :=
  let u := subPoint b a
  let v := subPoint c a
  let d := prod (.lit 2) (determinant u v)
  (plus a.1 (divide (minus (prod (normSq u) v.2) (prod (normSq v) u.2)) d),
   plus a.2 (divide (minus (prod u.1 (normSq v)) (prod v.1 (normSq u))) d))

def levelExpr : Contact → Expr
  | .boundary a b => normSq (subPoint (boundaryWitness (centerExpr a) (centerExpr b)) (centerExpr a))
  | .interior a b c =>
    normSq (subPoint (circumcenter (centerExpr a) (centerExpr b) (centerExpr c)) (centerExpr a))

def level (k : Fin 23) : Expr := levelExpr (contact (representative k))

def sumE (l : List Expr) : Expr := l.foldr plus (.lit 0)

@[simp] theorem eval_sumE (x : Vector) (l : List Expr) :
    eval x (sumE l) = (l.map (eval x)).sum := by
  induction l with
  | nil => simp [sumE, eval]
  | cons a l ih => simpa [sumE] using
      (show eval x (plus a (sumE l)) = eval x a + (l.map (eval x)).sum by rw [eval_plus, ih])

def stationarity (j : Fin 28) : Expr :=
  sumE (List.ofFn (fun k : Fin 23 => prod (.coord (muIndex k)) (partialE (qIndex j) (level k))))

def normalization : Expr :=
  minus (sumE (List.ofFn (fun k : Fin 23 => .coord (muIndex k)))) (.lit 1)

def equation (i : Fin 52) : Expr :=
  if h : i.val < 23 then minus (level ⟨i.val,h⟩) (square (.coord 28))
  else if h' : i.val < 51 then stationarity ⟨i.val-23, by omega⟩
  else normalization

noncomputable def system (x : Vector) : Vector := fun i => eval x (equation i)

def inputBox (i : Fin 52) : Exact.Interval.Bounds :=
  ⟨midpointQ i - halfWidthQ, midpointQ i + halfWidthQ⟩
def InBox (z : Vector) : Prop := ∀ i, Exact.Interval.Contains (inputBox i) (z i)
def IsRoot (z : Vector) : Prop := InBox z ∧ system z = 0

theorem level_at_root {z : Vector} (hz : IsRoot z) (k : Fin 23) :
    eval z (level k) = z 28 ^ 2 := by
  let i : Fin 52 := ⟨k.val, by omega⟩
  have h := congrFun hz.2 i
  change eval z (equation i) = 0 at h
  have hk : i.val < 23 := k.isLt
  simp [equation, hk, i, minus, square, eval] at h
  linarith

end DiskCovering.N28.Root
