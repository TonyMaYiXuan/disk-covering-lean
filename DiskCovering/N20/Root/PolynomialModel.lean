module

public import DiskCovering.N20.Root.PolynomialCoefficients
public import DiskCovering.N20.Root.System
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Expand the four families of geometric equations into quadratic rows.
The indices are those of the original geometry and ordered rod table. -/
namespace DiskCovering.N20.Root.PolynomialModel

open Quadratic
open scoped BigOperators

abbrev P := Polynomial 198

def constant (c : ℚ) : P := ⟨c, [], []⟩
def variableAt (i : Index) : P := ⟨0, [⟨1, i⟩], []⟩

/-- An affine expression contains only a constant and linear terms. -/
structure Affine where
  constant : ℚ
  terms : List (LinearTerm 198)

noncomputable def Affine.eval (a : Affine) (z : Vector) : ℝ :=
  (a.constant : ℝ) + sum (fun t => t.eval z) a.terms

def Affine.sub (a b : Affine) : Affine :=
  ⟨a.constant - b.constant, a.terms ++ b.terms.map (fun t => {t with coefficient := -t.coefficient})⟩

def Affine.mul (a b : Affine) : P :=
  ⟨a.constant * b.constant,
    (a.terms.map (fun t => {t with coefficient := b.constant * t.coefficient})) ++
    (b.terms.map (fun t => {t with coefficient := a.constant * t.coefficient})),
    a.terms.flatMap (fun x => b.terms.map (fun y => ⟨x.coefficient * y.coefficient, x.index, y.index⟩))⟩

private theorem sum_flatMap {α β : Type*} (xs : List α) (f : α → List β) (g : β → ℝ) :
    sum g (xs.flatMap f) = sum (fun x => sum g (f x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, sum, sum_append, ih]

private theorem sum_mul_left {α : Type*} (f : α → ℝ) (xs : List α) (v : ℝ) :
    sum (fun x => v * f x) xs = v * sum f xs := by
  simpa only [mul_comm v] using sum_mul f xs v

@[simp] theorem Affine.eval_sub (a b : Affine) (z : Vector) :
    (a.sub b).eval z = a.eval z - b.eval z := by
  simp only [Affine.sub, Affine.eval, Rat.cast_sub, sum_append, sum_map, LinearTerm.eval,
    Rat.cast_neg, neg_mul]
  have h := sum_mul (fun t : LinearTerm 198 => (t.coefficient : ℝ) * z t.index) b.terms (-1)
  simp only [mul_neg_one] at h
  rw [h]
  ring

@[simp] theorem Affine.eval_mul (a b : Affine) (z : Vector) :
    (a.mul b).eval z = a.eval z * b.eval z := by
  simp only [Affine.mul, Affine.eval, Polynomial.eval, Rat.cast_mul, sum_append, sum_map,
    sum_flatMap, LinearTerm.eval, QuadraticTerm.eval]
  rw [show sum (fun t : LinearTerm 198 => ((b.constant : ℝ) * t.coefficient) * z t.index)
      a.terms = (b.constant : ℝ) * sum (fun t => (t.coefficient : ℝ) * z t.index) a.terms by
        simpa only [mul_assoc] using
          sum_mul_left (fun t : LinearTerm 198 => (t.coefficient : ℝ) * z t.index)
            a.terms (b.constant : ℝ)]
  rw [show sum (fun t : LinearTerm 198 => ((a.constant : ℝ) * t.coefficient) * z t.index)
      b.terms = (a.constant : ℝ) * sum (fun t => (t.coefficient : ℝ) * z t.index) b.terms by
        simpa only [mul_assoc] using
          sum_mul_left (fun t : LinearTerm 198 => (t.coefficient : ℝ) * z t.index)
            b.terms (a.constant : ℝ)]
  have h (x : LinearTerm 198) :
      sum (fun y : LinearTerm 198 =>
        ((x.coefficient : ℝ) * y.coefficient) * z x.index * z y.index) b.terms =
      ((x.coefficient : ℝ) * z x.index) * sum (fun y => (y.coefficient : ℝ) * z y.index) b.terms := by
    rw [← sum_mul_left]
    apply sum_congr
    intro y hy
    ring
  simp_rw [h, sum_mul]
  ring

def coordinate (v : Vertex) (axis : Fin 2) : Affine :=
  if hv : v.val = 0 then ⟨if axis.val = 0 then 1 else 0, []⟩
  else ⟨0, [⟨1, freeIndex v hv axis⟩]⟩

def coordinateDiff (v w : Vertex) (axis : Fin 2) : Affine :=
  (coordinate v axis).sub (coordinate w axis)

def stress (i : Index) : Affine := ⟨0, [⟨1, i⟩]⟩

private theorem coordinate_eval (v : Vertex) (axis : Fin 2) (z : Vector) :
    (coordinate v axis).eval z = nodeCoordinate z v axis := by
  unfold coordinate nodeCoordinate
  split
  · split <;> norm_num [Affine.eval, sum]
  · norm_num [Affine.eval, sum, LinearTerm.eval]

private theorem stress_eval (i : Index) (z : Vector) :
    (stress i).eval z = z i := by simp [stress, Affine.eval, LinearTerm.eval, sum]

def contact (e : Rod) : P :=
  let dx := coordinateDiff (edges e).1 (edges e).2 0
  let dy := coordinateDiff (edges e).1 (edges e).2 1
  (dx.mul dx).add ((dy.mul dy).add ((variableAt 102).scale (-1)))

def unit (a : Anchor) : P :=
  let x := coordinate (anchor a) 0
  let y := coordinate (anchor a) 1
  (x.mul x).add ((y.mul y).add (constant (-1)))

def scaleContribution (c : ℚ) (p : P) : P :=
  if c = 0 then constant 0 else p.scale c

private theorem eval_scaleContribution (c : ℚ) (p : P) (z : Vector) :
    (scaleContribution c p).eval z = (c : ℝ) * p.eval z := by
  by_cases h : c = 0
  · simp [scaleContribution, h, constant, Polynomial.eval, sum]
  · simp [scaleContribution, h, Polynomial.eval_scale]

def rodTerm (j : Coord) (e : Rod) : P :=
  let dx := coordinateDiff (edges e).1 (edges e).2 0
  let dy := coordinateDiff (edges e).1 (edges e).2 1
  let w := stress (weightIndex e)
  (scaleContribution (2 * rodRow 0 e j) (w.mul dx)).add
    (scaleContribution (2 * rodRow 1 e j) (w.mul dy))

def anchorTerm (j : Coord) (a : Anchor) : P :=
  let x := coordinate (anchor a) 0
  let y := coordinate (anchor a) 1
  let w := stress (anchorWeightIndex a)
  (scaleContribution (2 * basis (anchor a) 0 j) (w.mul x)).add
    (scaleContribution (2 * basis (anchor a) 1 j) (w.mul y))

def sumPolynomials (ps : List P) : P :=
  ps.foldr Polynomial.add (constant 0)

private theorem sumPolynomials_eval (ps : List P) (z : Vector) :
    (sumPolynomials ps).eval z = (ps.map (fun p => p.eval z)).sum := by
  induction ps with
  | nil => simp [sumPolynomials, constant, Polynomial.eval, sum]
  | cons p ps ih =>
    change (p.add (sumPolynomials ps)).eval z = p.eval z + (ps.map (fun p => p.eval z)).sum
    rw [Polynomial.eval_add, ih]

def stationarityRow (j : Coord) : P :=
  (sumPolynomials (List.ofFn (rodTerm j))).add (sumPolynomials (List.ofFn (anchorTerm j)))

def normalization : P :=
  (constant 1).add ((sumPolynomials (List.ofFn (fun e : Rod => variableAt (weightIndex e)))).scale (-1))

def row (i : Index) : P :=
  if h : i.val < 83 then contact ⟨i.val, h⟩
  else if h' : i.val < 95 then unit ⟨i.val - 83, by omega⟩
  else if h'' : i.val < 197 then stationarityRow ⟨i.val - 95, by omega⟩
  else normalization

@[simp] private theorem constant_eval (c : ℚ) (z : Vector) :
    (constant c).eval z = (c : ℝ) := by simp [constant, Polynomial.eval, sum]

@[simp] private theorem variableAt_eval (i : Index) (z : Vector) :
    (variableAt i).eval z = z i := by simp [variableAt, Polynomial.eval, LinearTerm.eval, sum]

private theorem contact_eval (e : Rod) (z : Vector) : (contact e).eval z = contactEquation z e := by
  simp [contact, Polynomial.eval_add, Polynomial.eval_scale, coordinateDiff, coordinate_eval,
    contactEquation, sqDist, nodePos, radiusSq, pow_two]
  ring

private theorem unit_eval (a : Anchor) (z : Vector) : (unit a).eval z = unitEquation z a := by
  simp [unit, Polynomial.eval_add, coordinate_eval, unitEquation, sqDist, nodePos, pow_two]
  ring

private theorem rodTerm_eval (j : Coord) (e : Rod) (z : Vector) :
    (rodTerm j e).eval z = weight z e * rodJacobian z e j := by
  simp [rodTerm, Polynomial.eval_add, eval_scaleContribution, stress_eval, coordinateDiff,
    coordinate_eval, rodJacobian, nodePos, weight]
  ring

private theorem anchorTerm_eval (j : Coord) (a : Anchor) (z : Vector) :
    (anchorTerm j a).eval z = anchorWeight z a * anchorJacobian z a j := by
  simp [anchorTerm, Polynomial.eval_add, eval_scaleContribution, stress_eval, coordinate_eval,
    anchorJacobian, nodePos, anchorWeight]
  ring

private theorem stationarityRow_eval (j : Coord) (z : Vector) :
    (stationarityRow j).eval z = stationarity z j := by
  simp only [stationarityRow, stationarity, Polynomial.eval_add, sumPolynomials_eval, List.map_ofFn,
    List.sum_ofFn, Function.comp_apply, rodTerm_eval, anchorTerm_eval]

private theorem normalization_eval (z : Vector) :
    normalization.eval z = 1 - ∑ e, weight z e := by
  simp only [normalization, Polynomial.eval_add, Polynomial.eval_scale, constant_eval, Rat.cast_one,
    Rat.cast_neg, sumPolynomials_eval, List.map_ofFn, List.sum_ofFn, Function.comp_apply,
    variableAt_eval, neg_one_mul, weight, sub_eq_add_neg]

set_option maxHeartbeats 1000000 in
theorem row_eval (i : Index) (z : Vector) : (row i).eval z = equations z i := by
  unfold row equations
  split_ifs
  · exact contact_eval _ _
  · exact unit_eval _ _
  · exact stationarityRow_eval _ _
  · exact normalization_eval _

end DiskCovering.N20.Root.PolynomialModel
