module

public import DiskCovering.N15.Root.IntegerPrepared

@[expose] public section

/-! Store the shared polynomial values and curvature masses as actual arrays.
The original function-valued cache is semantically correct, but repeated value
lookups were expensive in the compiled implementation. -/
namespace DiskCovering.N15.Root
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

structure IntegerArrays where
  center : ℕ → ℤ
  rows : Fin 148 → Quadratic
  value : Array ℤ
  mass : Array ℤ

def Certificate.prepareArrays (c : Certificate) : IntegerArrays :=
  let p := c.prepareInteger
  ⟨p.center, p.rows, Array.ofFn p.value, Array.ofFn p.mass⟩

def IntegerArrays.components (p : IntegerArrays) (c : Certificate) (i : Fin 148) : ℤ × ℤ × ℤ :=
  let y := cacheFn fun k : Fin 148 => c.inverseInt i k
  let yj := derivativeFolds (Array.replicate 148 0)
    ((List.finRange 148).map fun k => (p.rows k, y k)) p.center c.qxInt
  let U : ℤ := ∑ j : Fin 148,
    |(if i = j then c.qyInt * c.qxInt else 0) - yj.getD j.val 0|
  let V : ℤ := |∑ k : Fin 148, y k * p.value.getD k.val 0|
  let W : ℤ := ∑ k : Fin 148, |y k| * p.mass.getD k.val 0
  (U, V, W)

private theorem getD_ofFn {α : Type} (f : Fin 148 → α) (i : Fin 148) (d : α) :
    (Array.ofFn f).getD i.val d = f i := by
  simp [Array.getD_eq_getD_getElem?, i.isLt]

/-- The array implementation preserves every row for every certificate. -/
theorem Certificate.arrayComponents_eq (c : Certificate) (i : Fin 148) :
    c.prepareArrays.components c i = c.prepareInteger.components c i := by
  simp only [Certificate.prepareArrays, IntegerArrays.components,
    IntegerCache.components, getD_ofFn]

end DiskCovering.N15.Root
