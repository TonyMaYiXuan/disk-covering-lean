module

public import DiskCovering.N24.Lower.Exact.SparseTrivariate

@[expose] public section

/-! Executable sparse arithmetic over the single trivariate term format.
Soundness does not assume sorted input. Sorting only controls cost; every
merge branch preserves the polynomial value over every commutative ring. -/
namespace DiskCovering.N24.Lower.Exact.SparseTrivariate

namespace Term

def sameExponents (a b : Term) : Prop := a.i = b.i ∧ a.j = b.j ∧ a.k = b.k
instance (a b : Term) : Decidable (sameExponents a b) := by
  unfold sameExponents
  infer_instance

def before (a b : Term) : Bool := decide
  (a.i < b.i ∨ a.i = b.i ∧ (a.j < b.j ∨ a.j = b.j ∧ a.k < b.k))

def product (a b : Term) : Term :=
  ⟨a.coeff*b.coeff, a.i+b.i, a.j+b.j, a.k+b.k⟩

theorem eval_product {R : Type*} [CommRing R] (a b : Term) (u v r : R) :
    (a.product b).eval u v r = a.eval u v r * b.eval u v r := by
  simp only [product, eval, Int.cast_mul, pow_add]
  ring

end Term

def merge : List Term → List Term → List Term
  | [], q => q
  | p, [] => p
  | a :: p, b :: q =>
    if a.sameExponents b then
      ⟨a.coeff+b.coeff,a.i,a.j,a.k⟩ :: merge p q
    else if a.before b then a :: merge p (b::q)
    else b :: merge (a::p) q
termination_by p q => p.length + q.length

theorem eval_merge {R : Type*} [CommRing R] (p q : List Term) (u v r : R) :
    eval (merge p q) u v r = eval p u v r + eval q u v r := by
  match p, q with
  | [], q => simp [merge, eval]
  | p, [] => cases p <;> simp [merge, eval]
  | a :: p, b :: q =>
    rw [merge]
    split_ifs with hsame hbefore
    · have ih := eval_merge p q u v r
      obtain ⟨hi,hj,hk⟩ := hsame
      simp only [eval, Term.eval, Int.cast_add, ih]
      rw [← hi, ← hj, ← hk]
      ring
    · simp only [eval, eval_merge p (b::q) u v r]
      ring
    · simp only [eval, eval_merge (a::p) q u v r]
      ring
termination_by p.length + q.length

def prune (p : List Term) : List Term := p.filter (fun t => decide (t.coeff ≠ 0))

theorem eval_prune {R : Type*} [CommRing R] (p : List Term) (u v r : R) :
    eval (prune p) u v r = eval p u v r := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    unfold prune at ih ⊢
    simp only [ne_eq, decide_not] at ih
    by_cases h : t.coeff = 0
    · simp [h, eval, Term.eval, ih]
    · simp [h, eval, ih]

def add (p q : List Term) : List Term := prune (merge p q)
def neg (p : List Term) : List Term := p.map (fun t => {t with coeff := -t.coeff})
def sub (p q : List Term) : List Term := add p (neg q)

theorem eval_add {R : Type*} [CommRing R] (p q : List Term) (u v r : R) :
    eval (add p q) u v r = eval p u v r + eval q u v r := by
  rw [add, eval_prune, eval_merge]

theorem eval_neg {R : Type*} [CommRing R] (p : List Term) (u v r : R) :
    eval (neg p) u v r = -eval p u v r := by
  induction p with
  | nil => simp [neg, eval]
  | cons t p ih =>
    simp only [neg, List.map_cons, eval, Term.eval, Int.cast_neg] at ih ⊢
    rw [ih]
    ring

theorem eval_sub {R : Type*} [CommRing R] (p q : List Term) (u v r : R) :
    eval (sub p q) u v r = eval p u v r - eval q u v r := by
  simp only [sub, eval_add, eval_neg, sub_eq_add_neg]

def mul : List Term → List Term → List Term
  | [], _ => []
  | a :: p, q => add (q.map (Term.product a)) (mul p q)

theorem eval_map_product {R : Type*} [CommRing R]
    (t : Term) (q : List Term) (u v r : R) :
    eval (q.map (Term.product t)) u v r = t.eval u v r * eval q u v r := by
  induction q with
  | nil => simp [eval]
  | cons a q ih =>
    simp only [List.map_cons, eval, Term.eval_product, ih]
    ring

theorem eval_mul {R : Type*} [CommRing R] (p q : List Term) (u v r : R) :
    eval (mul p q) u v r = eval p u v r * eval q u v r := by
  induction p with
  | nil => simp [mul, eval]
  | cons a p ih =>
    rw [mul, eval_add, eval_map_product, ih, eval]
    ring

def constant (c : ℤ) : List Term := if c = 0 then [] else [⟨c,0,0,0⟩]

theorem eval_constant {R : Type*} [CommRing R] (c : ℤ) (u v r : R) :
    eval (constant c) u v r = (c : R) := by
  by_cases h : c = 0 <;> simp [constant, h, eval, Term.eval]

def pow (p : List Term) : ℕ → List Term
  | 0 => constant 1
  | n+1 => mul (pow p n) p

theorem eval_pow {R : Type*} [CommRing R] (p : List Term) (n : ℕ) (u v r : R) :
    eval (pow p n) u v r = eval p u v r ^ n := by
  induction n with
  | zero => simp [pow, eval_constant]
  | succ n ih => simp only [pow, eval_mul, ih, pow_succ]

def zeroCheck (p : List Term) : Bool := p.all (fun t => decide (t.coeff = 0))

theorem zeroCheck_sound {R : Type*} [CommRing R] {p : List Term}
    (h : zeroCheck p = true) (u v r : R) : eval p u v r = 0 := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    have hp : t.coeff = 0 ∧ zeroCheck p = true := by
      simpa only [zeroCheck, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] using h
    simp [eval, Term.eval, hp.1, ih hp.2]

def equalCheck (p q : List Term) : Bool := zeroCheck (sub p q)

theorem equalCheck_sound {R : Type*} [CommRing R] {p q : List Term}
    (h : equalCheck p q = true) (u v r : R) : eval p u v r = eval q u v r := by
  have hz := zeroCheck_sound h u v r
  rw [eval_sub] at hz
  exact sub_eq_zero.mp hz


end DiskCovering.N24.Lower.Exact.SparseTrivariate
