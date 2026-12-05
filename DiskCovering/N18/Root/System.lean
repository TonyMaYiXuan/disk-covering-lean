module

public import DiskCovering.Basic
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Tactic

@[expose] public section

/-! The actual 174-variable quadratic system of the offline certificate generator.

Coordinates 0–89 are the coordinates of nodes 1–45; node 0 is (1,0).
Coordinate 90 is the squared radius; coordinates 91–162 are the 72 rod
weights; coordinates 163–173 are the 11 unit-circle multipliers.  No root
or covering assertion is part of the data representation below.
-/

namespace DiskCovering.N18.Root

abbrev Dim := Fin 174
abbrev Vector := Dim → ℝ

/-- The root certificate is finite integer data only. Both fixed decimal
denominators are part of the declared interpretation, not floating values. -/
structure Certificate where
  centerNumerators : Array ℤ
  inverseNumerators : Array (Array ℤ)

def Certificate.centerQ (c : Certificate) (i : Dim) : ℚ :=
  (c.centerNumerators.getD i.val 0 : ℚ) / 10^90

def Certificate.matrixQ (c : Certificate) (i j : Dim) : ℚ :=
  ((c.inverseNumerators.getD i.val #[]).getD j.val 0 : ℚ) / 10^80

def Certificate.shapeCheck (c : Certificate) : Bool :=
  decide (c.centerNumerators.size = 174) &&
  decide (c.inverseNumerators.size = 174) &&
  c.inverseNumerators.all (fun row => decide (row.size = 174))

/-- A sparse polynomial of degree at most two, with exact rational data. -/
structure Polynomial where
  constant : ℚ := 0
  linear : List (Dim × ℚ) := []
  quadratic : List (Dim × Dim × ℚ) := []
  deriving DecidableEq, Repr

namespace Polynomial

def evalQ (p : Polynomial) (z : Dim → ℚ) : ℚ :=
  p.constant + (p.linear.map (fun a => a.2 * z a.1)).sum +
    (p.quadratic.map (fun a => a.2.2 * z a.1 * z a.2.1)).sum

noncomputable def eval (p : Polynomial) (z : Vector) : ℝ :=
  (p.constant : ℝ) + (p.linear.map (fun a => (a.2 : ℝ) * z a.1)).sum +
    (p.quadratic.map (fun a => (a.2.2 : ℝ) * z a.1 * z a.2.1)).sum

def derivativeQ (p : Polynomial) (z : Dim → ℚ) (j : Dim) : ℚ :=
  (p.linear.map (fun a => if a.1 = j then a.2 else 0)).sum +
    (p.quadratic.map (fun a =>
      (if a.1 = j then a.2.2 * z a.2.1 else 0) +
      (if a.2.1 = j then a.2.2 * z a.1 else 0))).sum

noncomputable def derivative (p : Polynomial) (z : Vector) (j : Dim) : ℝ :=
  (p.linear.map (fun a => if a.1 = j then (a.2 : ℝ) else 0)).sum +
    (p.quadratic.map (fun a =>
      (if a.1 = j then (a.2.2 : ℝ) * z a.2.1 else 0) +
      (if a.2.1 = j then (a.2.2 : ℝ) * z a.1 else 0))).sum

/-- Twice the coefficient one-norm bounds variation of the gradient. -/
def curvature (p : Polynomial) : ℚ :=
  2 * (p.quadratic.map (fun a => |a.2.2|)).sum

def add (p q : Polynomial) : Polynomial :=
  ⟨p.constant + q.constant, p.linear ++ q.linear, p.quadratic ++ q.quadratic⟩

def scale (a : ℚ) (p : Polynomial) : Polynomial :=
  ⟨a * p.constant, p.linear.map (fun b => (b.1,a*b.2)),
    p.quadratic.map (fun b => (b.1,b.2.1,a*b.2.2))⟩

/-- The derivative is affine; multiply it by a KKT multiplier variable. -/
def multiplierDerivative (p : Polynomial) (j m : Dim) : Polynomial :=
  ⟨0,
    (p.linear.filter (fun a => a.1 == j)).map (fun a => (m,a.2)),
    (p.quadratic.flatMap (fun a =>
      (if a.1 = j then [(m,a.2.1,a.2.2)] else []) ++
      (if a.2.1 = j then [(m,a.1,a.2.2)] else [])))⟩

@[simp] theorem eval_add (p q : Polynomial) (z : Vector) :
    (p.add q).eval z = p.eval z + q.eval z := by
  simp only [add, eval, Rat.cast_add, List.map_append, List.sum_append]
  ring

@[simp] theorem eval_scale (a : ℚ) (p : Polynomial) (z : Vector) :
    (p.scale a).eval z = (a : ℝ) * p.eval z := by
  simp only [scale,eval,List.map_map,Rat.cast_mul,Function.comp_def]
  simp_rw [show ∀ b : Dim × ℚ, ((a : ℝ)*(b.2 : ℝ))*z b.1 =
    (a : ℝ)*((b.2 : ℝ)*z b.1) by intro b; ring]
  simp_rw [show ∀ b : Dim × Dim × ℚ,
    ((a : ℝ)*(b.2.2 : ℝ))*z b.1*z b.2.1 =
    (a : ℝ)*((b.2.2 : ℝ)*z b.1*z b.2.1) by intro b; ring]
  rw [List.sum_map_mul_left p.linear (fun b => (b.2 : ℝ) * z b.1),
    List.sum_map_mul_left p.quadratic (fun b => (b.2.2 : ℝ) * z b.1 * z b.2.1)]
  ring

@[simp] theorem eval_cast (p : Polynomial) (z : Dim → ℚ) :
    p.eval (fun i => (z i : ℝ)) = (p.evalQ z : ℝ) := by
  simp only [eval, evalQ, Rat.cast_list_sum, Rat.cast_add,
    Rat.cast_mul, List.map_map, Function.comp_def]

@[simp] theorem derivative_cast (p : Polynomial) (z : Dim → ℚ) (j : Dim) :
    p.derivative (fun i => (z i : ℝ)) j = (p.derivativeQ z j : ℝ) := by
  simp only [derivative, derivativeQ, Rat.cast_list_sum,
    Rat.cast_add, Rat.cast_mul, List.map_map, Function.comp_def, apply_ite, Rat.cast_zero]

end Polynomial

def radiusIndex : Dim := 90

def node (z : Vector) (n : Fin 46) : Point :=
  if h : n.val = 0 then (1,0)
  else (z ⟨2*(n.val-1), by omega⟩, z ⟨2*(n.val-1)+1, by omega⟩)

def sourceCenter (z : Vector) (i : Fin 18) : Point :=
  node z ⟨12+i.val, by omega⟩

def anchor (z : Vector) (i : Fin 12) : Point := node z ⟨i.val, by omega⟩

def activeWitness (z : Vector) (i : Fin 16) : Point :=
  node z ⟨30+i.val, by omega⟩

/-- Rod endpoints, in the exact ordering of the source certificate. -/
def rods : Array (Fin 46 × Fin 46) := #[
  (0,12),(1,13),(2,14),(3,15),(4,16),(5,17),(6,18),(7,19),(8,20),(9,21),(10,22),(11,23),
  (0,13),(1,14),(2,15),(3,16),(4,17),(5,18),(6,19),(7,20),(8,21),(9,22),(10,23),(11,12),
  (30,12),(30,13),(30,26),(31,12),(31,23),(31,26),(32,13),(32,14),(32,25),
  (33,13),(33,25),(33,26),(34,15),(34,24),(34,25),(35,16),(35,17),(35,24),
  (36,17),(36,18),(36,24),(37,18),(37,19),(37,28),(38,18),(38,24),(38,29),
  (39,18),(39,28),(39,29),(40,19),(40,20),(40,28),(41,21),(41,27),(41,28),
  (42,22),(42,23),(42,27),(43,23),(43,26),(43,27),(44,25),(44,26),(44,29),
  (45,26),(45,27),(45,29)]

theorem rods_size : rods.size = 72 := by decide +kernel

def rod (i : Fin 72) : Fin 46 × Fin 46 :=
  rods[i.val]'(by rw [rods_size]; exact i.isLt)

def activeFaces : Array (Fin 18 × Fin 18 × Fin 18) := #[
  (0,1,14),(0,11,14),(1,2,13),(1,13,14),(3,12,13),(4,5,12),(5,6,12),(6,7,16),
  (6,12,17),(6,16,17),(7,8,16),(9,15,16),(10,11,15),(11,14,15),(13,14,17),(14,15,17)]

def centerFaces : Array (Fin 18 × Fin 18 × Fin 18) := #[
  (0,1,14),(0,11,14),(1,2,13),(1,13,14),(2,3,13),(3,4,12),(3,12,13),(4,5,12),
  (5,6,12),(6,7,16),(6,12,17),(6,16,17),(7,8,16),(8,9,16),(9,10,15),(9,15,16),
  (10,11,15),(11,14,15),(12,13,17),(13,14,17),(14,15,17),(15,16,17)]

/-- One affine coordinate, with its integer constant and variable terms. -/
def coordinate (n : Fin 46) (d : Fin 2) : ℚ × List (Dim × ℚ) :=
  if h : n.val = 0 then (if d.val = 0 then 1 else 0, [])
  else (0, [(⟨2*(n.val-1)+d.val, by omega⟩,1)])

def coordinateDifference (u v : Fin 46) (d : Fin 2) : ℚ × List (Dim × ℚ) :=
  ((coordinate u d).1 - (coordinate v d).1,
    (coordinate u d).2 ++ (coordinate v d).2.map (fun a => (a.1,-a.2)))

def squareAffine (a : ℚ × List (Dim × ℚ)) : Polynomial :=
  ⟨a.1*a.1, a.2.map (fun t => (t.1,2*a.1*t.2)),
    a.2.flatMap (fun t => a.2.map (fun s => (t.1,s.1,t.2*s.2)))⟩

def rodPolynomial (u v : Fin 46) : Polynomial :=
  ((squareAffine (coordinateDifference u v 0)).add
    (squareAffine (coordinateDifference u v 1))).add ⟨0,[(radiusIndex,-1)],[]⟩

def anchorPolynomial (i : Fin 11) : Polynomial :=
  ((squareAffine (coordinate ⟨i.val+1,by omega⟩ 0)).add
    (squareAffine (coordinate ⟨i.val+1,by omega⟩ 1))).add ⟨-1,[],[]⟩

def constraint (i : Fin 83) : Polynomial :=
  if h : i.val < 72 then
    let e := rod ⟨i.val,h⟩
    rodPolynomial e.1 e.2
  else anchorPolynomial ⟨i.val-72,by omega⟩

def stationarity (j : Fin 91) : Polynomial :=
  (List.finRange 83).foldl
    (fun p i => p.add ((constraint i).multiplierDerivative
      ⟨j.val,by omega⟩ ⟨91+i.val,by omega⟩))
    ⟨if j.val = 90 then 1 else 0, [], []⟩

def system (i : Dim) : Polynomial :=
  if h : i.val < 83 then constraint ⟨i.val,h⟩
  else stationarity ⟨i.val-83,by omega⟩

/-- Materialize the fixed sparse polynomials once for finite evaluation.
The mathematical system remains the constructor definition above. -/
def systemData : Array Polynomial := Array.ofFn system
def systemCached (i : Dim) : Polynomial :=
  systemData[i.val]'(by simp [systemData])

@[simp] theorem systemCached_eq (i : Dim) : systemCached i = system i := by
  simp [systemCached,systemData]

noncomputable def F (z : Vector) : Vector := fun i => (system i).eval z
def Fq (z : Dim → ℚ) : Dim → ℚ := fun i => (systemCached i).evalQ z
def jacobianQ (z : Dim → ℚ) : Dim → Dim → ℚ :=
  fun i j => (systemCached i).derivativeQ z j

end DiskCovering.N18.Root
