module

public import DiskCovering.Exact.Certificate.FiniteChecks

@[expose] public section

/-! Exact arithmetic in a quadratic extension, represented by rational pairs.
Addition uses the ordinary product additive group. Multiplication is explicit,
so this file does not install a competing ring structure on `ℚ × ℚ`.
All finite arithmetic remains computable; only `value` contains a real root. -/

namespace DiskCovering.N25.Upper.QuadraticPair

open scoped BigOperators

abbrev Data := ℚ × ℚ

def rational (q : ℚ) : Data := (q, 0)
def mul (d : ℚ) (x y : Data) : Data :=
  (x.1 * y.1 + d * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def scale (q : ℚ) (x : Data) : Data := (q * x.1, q * x.2)

noncomputable def value (s : ℝ) (x : Data) : ℝ :=
  (x.1 : ℝ) + (x.2 : ℝ) * s

noncomputable def valueHom (s : ℝ) : Data →+ ℝ where
  toFun := value s
  map_zero' := by simp [value]
  map_add' := by intro x y; simp [value, add_mul]; ring

@[simp] theorem value_zero (s : ℝ) : value s (0 : Data) = 0 := by simp [value]
@[simp] theorem value_rational (s : ℝ) (q : ℚ) : value s (rational q) = q := by
  simp [value, rational]
@[simp] theorem value_add (s : ℝ) (x y : Data) :
    value s (x + y) = value s x + value s y := (valueHom s).map_add x y
@[simp] theorem value_neg (s : ℝ) (x : Data) :
    value s (-x) = -value s x := (valueHom s).map_neg x
@[simp] theorem value_sub (s : ℝ) (x y : Data) :
    value s (x - y) = value s x - value s y := (valueHom s).map_sub x y
@[simp] theorem value_sum {I : Type*} (s : ℝ) (is : Finset I) (f : I → Data) :
    value s (∑ i ∈ is, f i) = ∑ i ∈ is, value s (f i) := by
  exact map_sum (valueHom s) _ _

@[simp] theorem value_scale (s : ℝ) (q : ℚ) (x : Data) :
    value s (scale q x) = (q : ℝ) * value s x := by
  simp [value, scale, mul_add, mul_assoc]

/-- No irrationality theorem is needed for the direction used by certificates. -/
theorem value_mul {s : ℝ} {d : ℚ} (hs : s ^ 2 = (d : ℝ)) (x y : Data) :
    value s (mul d x y) = value s x * value s y := by
  simp only [value, mul, Rat.cast_add, Rat.cast_mul]
  rw [← hs]
  ring

def bounds (root : Exact.Interval.Bounds) (x : Data) : Exact.Interval.Bounds :=
  Exact.Certificate.FiniteChecks.addHull ⟨x.1, x.1⟩
    (Exact.Certificate.FiniteChecks.mulHull ⟨x.2, x.2⟩ root)

theorem bounds_sound {s : ℝ} {root : Exact.Interval.Bounds}
    (hs : Exact.Interval.Contains root s) (x : Data) :
    Exact.Interval.Contains (bounds root x) (value s x) := by
  exact Exact.Certificate.FiniteChecks.addHull_sound (Exact.Interval.constant x.1)
    (Exact.Certificate.FiniteChecks.mulHull_sound (Exact.Interval.constant x.2) hs)

/-- A generous rational enclosure convenient for algebraic identity gates.
Consumers needing tighter signs use `bounds_sound` with their own enclosure. -/
def sqrtTwoBounds : Exact.Interval.Bounds := ⟨1414213562373095 / 10^15,
  1414213562373096 / 10^15⟩

theorem sqrtTwo_mem : Exact.Interval.Contains sqrtTwoBounds (Real.sqrt 2) := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  constructor <;> dsimp [sqrtTwoBounds] <;> norm_num <;> nlinarith

noncomputable def real (x : Data) : ℝ := value (Real.sqrt 2) x

@[simp] theorem real_zero : real (0 : Data) = 0 := by simp [real]
@[simp] theorem real_rational (q : ℚ) : real (rational q) = q := by simp [real]
@[simp] theorem real_add (x y : Data) : real (x+y) = real x + real y := by simp [real]
@[simp] theorem real_sub (x y : Data) : real (x-y) = real x - real y := by simp [real]
@[simp] theorem real_neg (x : Data) : real (-x) = -real x := by simp [real]
@[simp] theorem real_scale (q : ℚ) (x : Data) : real (scale q x) = (q : ℝ) * real x := by
  simp [real]
@[simp] theorem real_mul (x y : Data) : real (mul 2 x y) = real x * real y := by
  exact value_mul (by norm_num [Real.sq_sqrt]) x y
@[simp] theorem real_sum {I : Type*} (is : Finset I) (f : I → Data) :
    real (∑ i ∈ is, f i) = ∑ i ∈ is, real (f i) := by
  exact value_sum _ _ _

theorem real_bounds (x : Data) : Exact.Interval.Contains (bounds sqrtTwoBounds x) (real x) :=
  bounds_sound sqrtTwo_mem x

end DiskCovering.N25.Upper.QuadraticPair
