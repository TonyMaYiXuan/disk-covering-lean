module

public import DiskCovering.N18.Root.Check

@[expose] public section

/-! Materialized sparse rows for the same exact rational checker. -/

namespace DiskCovering.N18.Root
open scoped BigOperators

private theorem getD_ofFn {α : Type} (f : Dim → α) (i : Dim) (fallback : α) :
    (Array.ofFn f).getD i.val fallback = f i := by
  simp [Array.getD_eq_getD_getElem?, i.isLt]

private theorem sum_mul_nonzero (f g : Dim → ℚ) :
    (∑ k ∈ Finset.univ.filter (fun k => g k ≠ 0), f k * g k) =
      ∑ k : Dim, f k * g k := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : g k = 0 <;> simp [h]

def arrayRows (c : Certificate) : Array (ℚ × ℚ × ℚ) :=
  let center := Array.ofFn c.centerQ
  let midpoint := fun i : Dim => center.getD i.val 0
  let inverse := Array.ofFn fun i => Array.ofFn (c.matrixQ i)
  let jacobian := Array.ofFn fun j => Array.ofFn fun k => jacobianQ midpoint k j
  let support := Array.ofFn fun j : Dim =>
    Finset.univ.filter fun k : Dim => (jacobian.getD j.val #[]).getD k.val 0 ≠ 0
  let values := Array.ofFn (Fq midpoint)
  let curvature := Array.ofFn curvatureQ
  Array.ofFn fun i : Dim =>
    let y := inverse.getD i.val #[]
    (∑ j : Dim,
      |(if i = j then 1 else 0) - ∑ k ∈ support.getD j.val ∅,
        y.getD k.val 0 * (jacobian.getD j.val #[]).getD k.val 0|,
     ∑ k : Dim, |y.getD k.val 0| * curvature.getD k.val 0,
     ∑ k : Dim, y.getD k.val 0 * values.getD k.val 0)

/-- Both box radii share the same rational matrix and row computations. -/
def checkPrepared (c : Certificate) : Bool :=
  let rows := arrayRows c
  let box := boxCheckRows
    (fun i => (rows.getD i.val (0, 0, 0)).1)
    (fun i => (rows.getD i.val (0, 0, 0)).2.1)
    (fun i => (rows.getD i.val (0, 0, 0)).2.2)
  c.shapeCheck && box outerRadius && box innerRadius && c.rangeCheck

theorem checkPrepared_eq (c : Certificate) : checkPrepared c = check c := by
  simp only [checkPrepared, check, Certificate.boxCheck, arrayRows, getD_ofFn, sum_mul_nonzero]
  rfl

end DiskCovering.N18.Root
