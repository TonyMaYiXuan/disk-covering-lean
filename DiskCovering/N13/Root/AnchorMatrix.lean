module

public import DiskCovering.N13.Root.Existence
public import DiskCovering.N13.Root.AnchorData
public import DiskCovering.Energy.Graph.IntervalMatrixPositive

@[expose] public section

namespace DiskCovering.N13.Root.AnchorMatrix

open Exact.Interval Energy.Graph.IntervalMatrixPositive

abbrev Constraint := Fin 56
abbrev Coordinate := Fin 62

def eqIndex (e : Constraint) : Index := ⟨e.val, by omega⟩
def geomIndex (i : Coordinate) : Index := ⟨i.val, by omega⟩
def multiplierIndex (e : Constraint) : Index := ⟨63+e.val, by omega⟩

def coordinateBox (i : Index) : Bounds := ⟨midpointQ i-boxWidth, midpointQ i+boxWidth⟩

theorem coordinate_mem (i : Index) : Contains (coordinateBox i) (exactRoot i) := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp (exactRoot_mem i)
  change (((midpointQ i - boxWidth : ℚ) : ℝ) ≤ _) ∧ (_ ≤ ((midpointQ i + boxWidth : ℚ) : ℝ))
  rw [Rat.cast_sub, Rat.cast_add]
  constructor <;> linarith

def partialBox (t : Term 119) (k : Index) : Bounds :=
  match t with
  | .constant _ => pointBounds 0
  | .linear a i => if k = i then pointBounds a else pointBounds 0
  | .quadratic a i j =>
    addBounds (if k = i then scaleBounds (coordinateBox j) a else pointBounds 0)
      (if k = j then scaleBounds (coordinateBox i) a else pointBounds 0)

theorem partial_mem (t : Term 119) (k : Index) :
    Contains (partialBox t k) (t.partial exactRoot k) := by
  cases t with
  | constant a => simpa [partialBox, Term.partial] using pointBounds_contains 0
  | linear a i =>
    by_cases h : k = i
    · simpa [partialBox, Term.partial, h] using pointBounds_contains (a : ℚ)
    · simpa [partialBox, Term.partial, h] using pointBounds_contains 0
  | quadratic a i j =>
    apply addBounds_contains
    · by_cases h : k = i
      · simpa [h, mul_comm] using scaleBounds_contains (coordinate_mem j) (a : ℚ)
      · simpa [h] using pointBounds_contains 0
    · by_cases h : k = j
      · simpa [h, mul_comm] using scaleBounds_contains (coordinate_mem i) (a : ℚ)
      · simpa [h] using pointBounds_contains 0

def slopeBox (p : List (Term 119)) (k : Index) : Bounds :=
  p.foldr (fun t s => addBounds (partialBox t k) s) (pointBounds 0)

theorem slope_mem (p : List (Term 119)) (k : Index) :
    Contains (slopeBox p k) (rowPartial p exactRoot k) := by
  induction p with
  | nil => simpa [slopeBox, rowPartial] using pointBounds_contains 0
  | cons t ts ih =>
    exact addBounds_contains (partial_mem t k) ih

/-- Mixed second derivative of a monomial, divided by two. -/
def halfHessian (i j : Index) : Term 119 → ℚ
  | .constant _ => 0
  | .linear _ _ => 0
  | .quadratic a l r =>
    (if i = l ∧ j = r then (a : ℚ)/2 else 0) + (if i = r ∧ j = l then (a : ℚ)/2 else 0)

def halfHessianEntry (e : Constraint) (i j : Coordinate) : ℚ :=
  ((row (eqIndex e)).map (halfHessian (geomIndex i) (geomIndex j))).sum

def diagonalBox (e : Constraint) : Bounds :=
  if e.val < 47 then
    let w := coordinateBox (multiplierIndex e)
    mulBounds w w
  else pointBounds ((49/2500 : ℚ)^2)

noncomputable def diagonal (e : Constraint) : ℝ :=
  if e.val < 47 then exactRoot (multiplierIndex e)^2 else (49/2500)^2

theorem diagonal_mem (e : Constraint) : Contains (diagonalBox e) (diagonal e) := by
  by_cases h : e.val < 47
  · simpa [diagonalBox, diagonal, h, pow_two] using
      mulBounds_contains (coordinate_mem (multiplierIndex e)) (coordinate_mem (multiplierIndex e))
  · have hcast : (((49/2500 : ℚ)^2 : ℚ) : ℝ) = (49/2500 : ℝ)^2 := by norm_num
    have hpoint := pointBounds_contains ((49/2500 : ℚ)^2)
    rw [hcast] at hpoint
    simpa only [diagonalBox, diagonal, ite_eq_right h] using hpoint

def penalty (i j : Coordinate) : ℚ := if i = j ∧ i.val < 18 then 19/10000 else 0

def entryBox (i j : Coordinate) : Bounds :=
  subBounds (sumBounds fun e : Constraint =>
    addBounds (scaleBounds (coordinateBox (multiplierIndex e)) (halfHessianEntry e i j))
      (scaleBounds (mulBounds
        (mulBounds (diagonalBox e) (slopeBox (row (eqIndex e)) (geomIndex i)))
        (slopeBox (row (eqIndex e)) (geomIndex j))) 148))
    (pointBounds (penalty i j))

/-- The augmented 62 by 62 matrix at the single certified KKT root. -/
noncomputable def entry (i j : Coordinate) : ℝ :=
  (∑ e : Constraint, (exactRoot (multiplierIndex e) * (halfHessianEntry e i j : ℝ) +
    ((diagonal e * rowPartial (row (eqIndex e)) exactRoot (geomIndex i)) *
      rowPartial (row (eqIndex e)) exactRoot (geomIndex j)) * 148)) - (penalty i j : ℝ)

theorem entry_mem (i j : Coordinate) : Contains (entryBox i j) (entry i j) := by
  apply subBounds_contains _ (pointBounds_contains (penalty i j))
  apply sumBounds_contains
  intro e
  apply addBounds_contains (scaleBounds_contains (coordinate_mem _) _)
  simpa using scaleBounds_contains
    (mulBounds_contains (mulBounds_contains (diagonal_mem e) (slope_mem _ _)) (slope_mem _ _)) 148

def transform (i j : Coordinate) : ℚ :=
  ((congruenceDigits.getD (62*i.val+j.val) 0 : ℤ) : ℚ) / 1000000000000

end DiskCovering.N13.Root.AnchorMatrix
