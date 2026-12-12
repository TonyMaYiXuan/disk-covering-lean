module

public import DiskCovering.Exact.Interval.IntervalArithmetic
public import DiskCovering.Energy.Graph.BoundaryGramResponse

@[expose] public section

/-!
# A whole-domain quadratic lower certificate

The same real coordinate vector is used in every term. Nonnegative products
of actual affine slacks and nonnegative weighted affine squares may be
subtracted from a rational quadratic form. Every remaining coefficient is
paid for by exact rational interval arithmetic on the original coordinate
box. Coordinate zero may encode the constant one; no stationarity or
positive semidefiniteness of the original quadratic form is assumed.

The product contribution uses the symmetric outer product. Thus no
antisymmetric coefficient is silently discarded before the residual is
bounded. The certificate contains only rational coefficients and finite
indices. Its soundness does not depend on a numerical optimizer.
-/

namespace DiskCovering.Energy.Graph.JointQuadraticForm

open scoped BigOperators

abbrev QMatrix (m : Nat) := Fin m → Fin m → ℚ

structure System (m k : Nat) where
  slacks : Fin k → Fin m → ℚ
  box : Fin m → Exact.Interval.Bounds

structure Product (k : Nat) where
  left : Fin k
  right : Fin k
  weight : ℚ
  deriving Repr, DecidableEq

structure Certificate (m k : Nat) where
  products : Array (Product k)
  squares : Array DiskCovering.Energy.Graph.BoundaryGramResponse.GramRow
  deriving Repr, DecidableEq

def outer {m : Nat} (a b : Fin m → ℚ) : QMatrix m :=
  fun i j => a i * b j

def symOuter {m : Nat} (a b : Fin m → ℚ) : QMatrix m :=
  fun i j => (a i * b j + b i * a j) / 2

def productMatrix {m k : Nat} (S : System m k) (p : Product k) : QMatrix m :=
  fun i j => p.weight * symOuter (S.slacks p.left) (S.slacks p.right) i j

def squareMatrix {m : Nat} (g : DiskCovering.Energy.Graph.BoundaryGramResponse.GramRow) : QMatrix m :=
  fun i j => g.weight * outer g.at g.at i j

def contribution {m k : Nat} (S : System m k) (c : Certificate m k) : QMatrix m :=
  fun i j => (∑ p : Fin c.products.size, productMatrix S c.products[p] i j) +
    ∑ g : Fin c.squares.size, squareMatrix c.squares[g] i j

def residual {m k : Nat} (S : System m k) (Q : QMatrix m)
    (c : Certificate m k) : QMatrix m :=
  fun i j => Q i j - contribution S c i j

def boxValue {m k : Nat} (S : System m k) (Q : QMatrix m) : ℚ :=
  ∑ i, ∑ j,
    (Exact.Interval.scaleBounds (Exact.Interval.mulBounds (S.box i) (S.box j)) (Q i j)).lo

def value {m k : Nat} (S : System m k) (Q : QMatrix m)
    (c : Certificate m k) : ℚ := boxValue S (residual S Q c)

/-- Short square vectors are padded with zero by `GramRow.at`; long
vectors are rejected. All products refer to checked finite slack indices. -/
def check {m k : Nat} (c : Certificate m k) : Bool :=
  decide ((∀ p : Fin c.products.size, 0 ≤ c.products[p].weight) ∧
    ∀ g : Fin c.squares.size,
      0 ≤ c.squares[g].weight ∧ c.squares[g].vector.size ≤ m)

noncomputable section

def dot {m : Nat} (a : Fin m → ℚ) (x : Fin m → ℝ) : ℝ :=
  ∑ i, (a i : ℝ) * x i

def qEval {m : Nat} (Q : QMatrix m) (x : Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, (Q i j : ℝ) * x i * x j

theorem eval_add {m : Nat} (A B : QMatrix m) (x : Fin m → ℝ) :
    qEval (fun i j => A i j + B i j) x = qEval A x + qEval B x := by
  simp only [qEval, Rat.cast_add, add_mul, Finset.sum_add_distrib]

theorem eval_sub {m : Nat} (A B : QMatrix m) (x : Fin m → ℝ) :
    qEval (fun i j => A i j - B i j) x = qEval A x - qEval B x := by
  simp only [qEval, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]

theorem eval_smul {m : Nat} (a : ℚ) (A : QMatrix m) (x : Fin m → ℝ) :
    qEval (fun i j => a * A i j) x = (a : ℝ) * qEval A x := by
  simp only [qEval, Rat.cast_mul, mul_assoc, Finset.mul_sum]

theorem eval_sum {m : Nat} {ι : Type*} [Fintype ι]
    (A : ι → QMatrix m) (x : Fin m → ℝ) :
    qEval (fun i j => ∑ a, A a i j) x = ∑ a, qEval (A a) x := by
  simp only [qEval, Rat.cast_sum, Finset.sum_mul]
  calc
    (∑ i, ∑ j, ∑ a, (A a i j : ℝ) * x i * x j) =
        ∑ i, ∑ a, ∑ j, (A a i j : ℝ) * x i * x j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ j, (A a i j : ℝ) * x i * x j := Finset.sum_comm

theorem eval_outer {m : Nat} (a b : Fin m → ℚ) (x : Fin m → ℝ) :
    qEval (outer a b) x = dot a x * dot b x := by
  unfold qEval outer dot
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, Rat.cast_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem eval_symOuter {m : Nat} (a b : Fin m → ℚ) (x : Fin m → ℝ) :
    qEval (symOuter a b) x = dot a x * dot b x := by
  have hmatrix : symOuter a b =
      fun i j => (1 / 2 : ℚ) * (outer a b i j + outer b a i j) := by
    funext i j
    dsimp [symOuter, outer]
    ring
  rw [hmatrix, eval_smul, eval_add, eval_outer, eval_outer]
  norm_num; ring

theorem eval_outer_self {m : Nat} (a : Fin m → ℚ) (x : Fin m → ℝ) :
    qEval (outer a a) x = (dot a x) ^ 2 := by
  rw [eval_outer, pow_two]

theorem eval_contribution {m k : Nat} (S : System m k) (c : Certificate m k)
    (x : Fin m → ℝ) :
    qEval (contribution S c) x =
      (∑ p : Fin c.products.size, (c.products[p].weight : ℝ) *
        (dot (S.slacks c.products[p].left) x * dot (S.slacks c.products[p].right) x)) +
      ∑ g : Fin c.squares.size, (c.squares[g].weight : ℝ) *
        (dot c.squares[g].at x) ^ 2 := by
  change qEval (fun i j =>
    (∑ p : Fin c.products.size, productMatrix S c.products[p] i j) +
      ∑ g : Fin c.squares.size, squareMatrix c.squares[g] i j) x = _
  rw [eval_add, eval_sum, eval_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro p _
    exact (eval_smul c.products[p].weight
      (symOuter (S.slacks c.products[p].left) (S.slacks c.products[p].right)) x).trans
        (by rw [eval_symOuter])
  · apply Finset.sum_congr rfl
    intro g _
    exact (eval_smul c.squares[g].weight (outer c.squares[g].at c.squares[g].at) x).trans
      (by rw [eval_outer_self])

theorem contribution_nonneg {m k : Nat} (S : System m k) (c : Certificate m k)
    (hcheck : check c = true) (x : Fin m → ℝ)
    (hslack : ∀ r, 0 ≤ dot (S.slacks r) x) :
    0 ≤ qEval (contribution S c) x := by
  have hc : (∀ p : Fin c.products.size, 0 ≤ c.products[p].weight) ∧
      ∀ g : Fin c.squares.size,
        0 ≤ c.squares[g].weight ∧ c.squares[g].vector.size ≤ m :=
    of_decide_eq_true hcheck
  rw [eval_contribution]
  apply add_nonneg
  · apply Finset.sum_nonneg
    intro p _
    have hw : (0 : ℝ) ≤ (c.products[p].weight : ℝ) := by exact_mod_cast hc.1 p
    exact mul_nonneg hw (mul_nonneg (hslack c.products[p].left)
      (hslack c.products[p].right))
  · apply Finset.sum_nonneg
    intro g _
    have hw : (0 : ℝ) ≤ (c.squares[g].weight : ℝ) := by exact_mod_cast (hc.2 g).1
    exact mul_nonneg hw (sq_nonneg _)

theorem boxValue_le {m k : Nat} (S : System m k) (Q : QMatrix m)
    (x : Fin m → ℝ) (hbox : ∀ i, Exact.Interval.Contains (S.box i) (x i)) :
    (boxValue S Q : ℝ) ≤ qEval Q x := by
  simp only [boxValue, Rat.cast_sum, qEval]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  calc
    ((Exact.Interval.scaleBounds (Exact.Interval.mulBounds (S.box i) (S.box j)) (Q i j)).lo : ℝ)
        ≤ (x i * x j) * (Q i j : ℝ) :=
      (Exact.Interval.scaleBounds_contains
        (Exact.Interval.mulBounds_contains (hbox i) (hbox j)) (Q i j)).1
    _ = (Q i j : ℝ) * x i * x j := by ring

/-- The lower bound holds on the entire original box with its actual
nonnegative affine slacks. A nonzero linear term is part of `Q`; no
stationarity, sampled-point claim or external optimization premise occurs. -/
theorem check_sound {m k : Nat} (S : System m k) (Q : QMatrix m)
    (c : Certificate m k) (hcheck : check c = true) (x : Fin m → ℝ)
    (hbox : ∀ i, Exact.Interval.Contains (S.box i) (x i))
    (hslack : ∀ r, 0 ≤ dot (S.slacks r) x) :
    (value S Q c : ℝ) ≤ qEval Q x := by
  have hn := contribution_nonneg S c hcheck x hslack
  have hb := boxValue_le S (residual S Q c) x hbox
  change (value S Q c : ℝ) ≤ qEval (residual S Q c) x at hb
  calc
    (value S Q c : ℝ) ≤ qEval (residual S Q c) x := hb
    _ = qEval Q x - qEval (contribution S c) x :=
      eval_sub Q (contribution S c) x
    _ ≤ qEval Q x := sub_le_self _ hn

end

end DiskCovering.Energy.Graph.JointQuadraticForm
