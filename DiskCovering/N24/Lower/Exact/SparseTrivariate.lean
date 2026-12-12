module

public import DiskCovering.Exact.Interval.IntervalArithmetic
public import DiskCovering.Exact.Interval.IntervalRounded
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic

@[expose] public section

/-!
# Sparse trivariate polynomials and their checked interval interpretation

The integer term list is the single mathematical input. Evaluation, formal
partial derivatives, and interval enclosures all consume that same list.
Rounded arithmetic is only an enclosure proposal: `Interval.Rounded` checks
containment before accepting it. No floating-point result is a premise.
-/
namespace DiskCovering.N24.Lower.Exact.SparseTrivariate

structure Term where
  coeff : ℤ
  i : ℕ
  j : ℕ
  k : ℕ
  deriving DecidableEq, Repr

namespace Term

def eval {R : Type*} [CommRing R] (t : Term) (u v r : R) : R :=
  (t.coeff : R) * u ^ t.i * v ^ t.j * r ^ t.k

def derivative (a : Fin 3) (t : Term) : Term :=
  if a = 0 then ⟨t.coeff * t.i, t.i - 1, t.j, t.k⟩
  else if a = 1 then ⟨t.coeff * t.j, t.i, t.j - 1, t.k⟩
  else ⟨t.coeff * t.k, t.i, t.j, t.k - 1⟩

theorem hasDerivAt_u (t : Term) (u v r : ℝ) :
    HasDerivAt (fun x => t.eval x v r) ((t.derivative 0).eval u v r) u := by
  simpa [eval, derivative, mul_assoc, mul_left_comm, mul_comm] using
    ((((hasDerivAt_id u).pow t.i).const_mul (t.coeff : ℝ)).mul_const
      (v ^ t.j)).mul_const (r ^ t.k)

theorem hasDerivAt_v (t : Term) (u v r : ℝ) :
    HasDerivAt (fun x => t.eval u x r) ((t.derivative 1).eval u v r) v := by
  simpa [eval, derivative, mul_assoc, mul_left_comm, mul_comm] using
    ((((hasDerivAt_id v).pow t.j).const_mul
      ((t.coeff : ℝ) * u ^ t.i)).mul_const (r ^ t.k))

theorem hasDerivAt_r (t : Term) (u v r : ℝ) :
    HasDerivAt (fun x => t.eval u v x) ((t.derivative 2).eval u v r) r := by
  simpa [eval, derivative, mul_assoc, mul_left_comm, mul_comm] using
    (((hasDerivAt_id r).pow t.k).const_mul
      ((t.coeff : ℝ) * u ^ t.i * v ^ t.j))

end Term

def eval {R : Type*} [CommRing R] : List Term → R → R → R → R
  | [], _, _, _ => 0
  | t :: ts, u, v, r => t.eval u v r + eval ts u v r

def derivative (a : Fin 3) (ts : List Term) : List Term :=
  ts.map (Term.derivative a)

theorem hasDerivAt_u (ts : List Term) (u v r : ℝ) :
    HasDerivAt (fun x => eval ts x v r) (eval (derivative 0 ts) u v r) u := by
  induction ts with
  | nil => simpa [eval, derivative] using hasDerivAt_const u (0 : ℝ)
  | cons t ts ih => exact (t.hasDerivAt_u u v r).add ih

theorem hasDerivAt_v (ts : List Term) (u v r : ℝ) :
    HasDerivAt (fun x => eval ts u x r) (eval (derivative 1 ts) u v r) v := by
  induction ts with
  | nil => simpa [eval, derivative] using hasDerivAt_const v (0 : ℝ)
  | cons t ts ih => exact (t.hasDerivAt_v u v r).add ih

theorem hasDerivAt_r (ts : List Term) (u v r : ℝ) :
    HasDerivAt (fun x => eval ts u v x) (eval (derivative 2 ts) u v r) r := by
  induction ts with
  | nil => simpa [eval, derivative] using hasDerivAt_const r (0 : ℝ)
  | cons t ts ih => exact (t.hasDerivAt_r u v r).add ih

/-- Vector interpretation, always in the order `(u,v,r)`. -/
def value (ts : List Term) (x : Fin 3 → ℝ) : ℝ := eval ts (x 0) (x 1) (x 2)

theorem hasDerivAt_coordinate (ts : List Term) (x : Fin 3 → ℝ) (a : Fin 3) :
    HasDerivAt (fun y => value ts (Function.update x a y))
      (value (derivative a ts) x) (x a) := by
  fin_cases a
  · simpa [value] using hasDerivAt_u ts (x 0) (x 1) (x 2)
  · simpa [value] using hasDerivAt_v ts (x 0) (x 1) (x 2)
  · simpa [value] using hasDerivAt_r ts (x 0) (x 1) (x 2)

open DiskCovering.Exact.Interval

def roundedAdd (scale : ℕ) (a b : Bounds) : Bounds :=
  DiskCovering.Exact.Interval.Rounded.outward scale (addBounds a b)

def roundedMul (scale : ℕ) (a b : Bounds) : Bounds :=
  DiskCovering.Exact.Interval.Rounded.outward scale (mulBounds a b)

theorem roundedAdd_sound (scale : ℕ) {a b : Bounds} {x y : ℝ}
    (hx : Contains a x) (hy : Contains b y) :
    Contains (roundedAdd scale a b) (x + y) :=
  DiskCovering.Exact.Interval.Rounded.outward_contains scale _ (addBounds_contains hx hy)

theorem roundedMul_sound (scale : ℕ) {a b : Bounds} {x y : ℝ}
    (hx : Contains a x) (hy : Contains b y) :
    Contains (roundedMul scale a b) (x * y) :=
  DiskCovering.Exact.Interval.Rounded.outward_contains scale _ (mulBounds_contains hx hy)

def powEnclose (scale : ℕ) (a : Bounds) : ℕ → Bounds
  | 0 => pointBounds 1
  | n + 1 => roundedMul scale (powEnclose scale a n) a

theorem powEnclose_sound (scale : ℕ) {a : Bounds} {x : ℝ}
    (hx : Contains a x) (n : ℕ) : Contains (powEnclose scale a n) (x ^ n) := by
  induction n with
  | zero => simpa [powEnclose] using pointBounds_contains 1
  | succ n ih => simpa only [powEnclose, pow_succ] using roundedMul_sound scale ih hx

def termEnclose (scale : ℕ) (t : Term) (u v r : Bounds) : Bounds :=
  roundedMul scale
    (roundedMul scale
      (roundedMul scale (pointBounds t.coeff) (powEnclose scale u t.i))
      (powEnclose scale v t.j)) (powEnclose scale r t.k)

theorem termEnclose_sound (scale : ℕ) (t : Term) {u v r : Bounds} {x y z : ℝ}
    (hx : Contains u x) (hy : Contains v y) (hz : Contains r z) :
    Contains (termEnclose scale t u v r) (t.eval x y z) := by
  have hc : Contains (pointBounds (t.coeff : ℚ)) (t.coeff : ℝ) := by
    simpa using pointBounds_contains (t.coeff : ℚ)
  exact roundedMul_sound scale
    (roundedMul_sound scale (roundedMul_sound scale hc (powEnclose_sound scale hx t.i))
      (powEnclose_sound scale hy t.j)) (powEnclose_sound scale hz t.k)

def enclose (scale : ℕ) (u v r : Bounds) : List Term → Bounds
  | [] => pointBounds 0
  | t :: ts => roundedAdd scale (termEnclose scale t u v r) (enclose scale u v r ts)

theorem enclose_sound (scale : ℕ) (ts : List Term) {u v r : Bounds} {x y z : ℝ}
    (hx : Contains u x) (hy : Contains v y) (hz : Contains r z) :
    Contains (enclose scale u v r ts) (eval ts x y z) := by
  induction ts with
  | nil => simpa [enclose, eval] using pointBounds_contains 0
  | cons t ts ih => exact roundedAdd_sound scale (termEnclose_sound scale t hx hy hz) ih


end DiskCovering.N24.Lower.Exact.SparseTrivariate
