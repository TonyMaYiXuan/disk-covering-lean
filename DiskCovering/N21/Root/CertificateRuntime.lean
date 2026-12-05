module

public import DiskCovering.Exact.Root.PolynomialExprCertificate
public import DiskCovering.N21.Root.Expression
public import Init.Data.Vector.OfFn

@[expose] public section

/-!
Array-backed execution of the same rational root gate.

`freeze` computes each polynomial value, each formal-Jacobian entry and each
majorant once.  The two matrix products subsequently read those stored values;
they do not reevaluate a polynomial while traversing a matrix product.

Every lookup is bounded by its vector length.  The generic equality
`cachedCheck_eq_check` binds this execution to `Certificate.check`; no second
copy of a coefficient, root coordinate, inverse entry or equation is stored.
-/

namespace DiskCovering.N21.Root.Certificate

open scoped BigOperators Matrix

export DiskCovering.PolynomialExprCertificate (
  Data
  jacobian
  leftResidual
  rightResidual
  Conditions
  check
  conditions_of_check
  realCenter
  realInverse
  realJacobian
  system
  remainder
  sound
)

variable {n : ℕ}

/-- Forward evaluation shares a subexpression's value with its derivative.
It avoids materializing a larger formal-derivative syntax tree at runtime. -/
def valuePartial (j : Fin n) : Expr n → (Fin n → ℚ) → ℚ × ℚ
  | .const q, _ => (q, 0)
  | .var i, x => (x i, if i = j then 1 else 0)
  | .add p q, x =>
      let a := valuePartial j p x
      let b := valuePartial j q x
      (a.1 + b.1, a.2 + b.2)
  | .neg p, x =>
      let a := valuePartial j p x
      (-a.1, -a.2)
  | .mul p q, x =>
      let a := valuePartial j p x
      let b := valuePartial j q x
      (a.1 * b.1, a.2 * b.1 + a.1 * b.2)

theorem valuePartial_eq (j : Fin n) (p : Expr n) (x : Fin n → ℚ) :
    valuePartial j p x =
      (Expr.eval p x, Expr.eval (Expr.partialDerivative j p) x) := by
  induction p with
  | const q => simp [valuePartial, Expr.eval, Expr.partialDerivative]
  | var i =>
      by_cases h : i = j <;>
        simp [valuePartial, Expr.eval, Expr.partialDerivative, h]
  | add p q hp hq =>
      simp only [valuePartial, hp, hq, Expr.eval, Expr.partialDerivative]
  | neg p hp =>
      simp only [valuePartial, hp, Expr.eval, Expr.partialDerivative]
  | mul p q hp hq =>
      simp only [valuePartial, hp, hq, Expr.eval, Expr.partialDerivative]

theorem valuePartial_derivative (j : Fin n) (p : Expr n) (x : Fin n → ℚ) :
    (valuePartial j p x).2 = Expr.eval (Expr.partialDerivative j p) x :=
  congrArg Prod.snd (valuePartial_eq j p x)

/-- A finite snapshot, containing only exact rational arrays. -/
structure Frozen (n : ℕ) where
  center : _root_.Vector ℚ n
  inverse : _root_.Vector (_root_.Vector ℚ n) n
  values : _root_.Vector ℚ n
  jacobian : _root_.Vector (_root_.Vector ℚ n) n
  curves : _root_.Vector ℚ n

private theorem read_ofFn {α : Type*} (f : Fin n → α) (i : Fin n) :
    (_root_.Vector.ofFn f).get i = f i := by
  change (_root_.Vector.ofFn f)[i.val] = f i
  simp only [_root_.Vector.getElem_ofFn]

private theorem read_ofFn_fun {α : Type*} (f : Fin n → α) :
    (_root_.Vector.ofFn f).get = f := by
  funext i
  exact read_ofFn f i

def freeze (a : Data n) : Frozen n :=
  let rows := _root_.Vector.ofFn a.rows
  let center := _root_.Vector.ofFn a.center
  { center := center
    inverse := _root_.Vector.ofFn (fun i => _root_.Vector.ofFn (a.inverse i))
    values := _root_.Vector.ofFn (fun i => Expr.eval (rows.get i) center.get)
    jacobian := _root_.Vector.ofFn (fun i =>
      let row := rows.get i
      _root_.Vector.ofFn (fun j => (valuePartial j row center.get).2))
    curves := _root_.Vector.ofFn (fun i => PolynomialExpr.Expr.curve (rows.get i)) }

def Frozen.inverseFn (v : Frozen n) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => (v.inverse.get i).get j

def Frozen.jacobianFn (v : Frozen n) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => (v.jacobian.get i).get j

theorem freeze_center (a : Data n) : (freeze a).center.get = a.center := by
  exact read_ofFn_fun a.center

theorem freeze_values (a : Data n) (i : Fin n) :
    (freeze a).values.get i = Expr.eval (a.rows i) a.center := by
  simp only [freeze, read_ofFn, read_ofFn_fun]

theorem freeze_curves (a : Data n) (i : Fin n) :
    (freeze a).curves.get i = PolynomialExpr.Expr.curve (a.rows i) := by
  simp only [freeze, read_ofFn]

theorem freeze_inverse (a : Data n) : (freeze a).inverseFn = a.inverse := by
  funext i j
  simp only [Frozen.inverseFn, freeze, read_ofFn]

theorem freeze_jacobian (a : Data n) : (freeze a).jacobianFn = jacobian a := by
  funext i j
  simp only [Frozen.jacobianFn, freeze, read_ofFn, read_ofFn_fun,
    valuePartial_derivative, jacobian]

def Frozen.Conditions (ρ : ℚ) (v : Frozen n) : Prop :=
  0 ≤ ρ ∧ ρ ≤ 1 ∧
  1000000000000000000000000 * ρ ≤ 1 / 4 ∧
  (∀ i, |v.center.get i| ≤ 3) ∧
  (∀ i, ∑ j, |v.inverseFn i j| ≤ 1000000) ∧
  (∀ i, ∑ j, |(1 - v.inverseFn * v.jacobianFn) i j| ≤ 1 / 4) ∧
  (∀ i, ∑ j, |(1 - v.jacobianFn * v.inverseFn) i j| ≤ 1 / 4) ∧
  (∀ i, v.curves.get i ≤ 1000000000000000000) ∧
  (∀ i, |v.values.get i| ≤ ρ / 2000000)

instance (ρ : ℚ) (v : Frozen n) : Decidable (v.Conditions ρ) := by
  unfold Frozen.Conditions
  infer_instance

theorem frozen_conditions_iff (a : Data n) :
    (freeze a).Conditions a.radius ↔ Conditions a := by
  simp only [Frozen.Conditions, Conditions, freeze_center, freeze_inverse,
    freeze_jacobian, freeze_curves, freeze_values, leftResidual, rightResidual]

/-- One finite construction, followed by checks using only cached reads. -/
def cachedCheck (a : Data n) : Bool :=
  let v := freeze a
  decide (v.Conditions a.radius)

theorem cachedCheck_eq_check (a : Data n) : cachedCheck a = check a := by
  simp only [cachedCheck, check, frozen_conditions_iff]

theorem sound_cached (a : Data n) (h : cachedCheck a = true) :
    ∃! x : Fin n → ℝ,
      x ∈ Metric.closedBall (realCenter a) (a.radius : ℝ) ∧ system a x = 0 := by
  apply sound a
  rwa [cachedCheck_eq_check] at h

end DiskCovering.N21.Root.Certificate
