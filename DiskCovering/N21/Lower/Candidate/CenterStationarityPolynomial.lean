module

public import DiskCovering.N21.Root.Expression

@[expose] public section

/-!
Exact normalization of rational polynomial expressions.  Correctness needs
neither a canonical-form uniqueness theorem nor an assumption on the input:
every operation preserves evaluation, and accepting an empty difference
therefore proves equality for *all* real inputs.  Monomials are sorted lists
of variable indices; repeated indices represent repeated factors.
-/

namespace DiskCovering.N21.Lower.Candidate.CenterStationarityPolynomial

open Root

abbrev Monomial (n : ℕ) := List (Fin n)
abbrev Polynomial (n : ℕ) := List (Monomial n × ℚ)

variable {n : ℕ}

def insertVar (i : Fin n) : Monomial n → Monomial n
  | [] => [i]
  | j :: js => if i.val ≤ j.val then i :: j :: js else j :: insertVar i js

def mulMonomial : Monomial n → Monomial n → Monomial n
  | [], b => b
  | i :: is, b => insertVar i (mulMonomial is b)

/-- Merging equal monomials also removes a vanishing coefficient. -/
def insertTerm (m : Monomial n) (q : ℚ) : Polynomial n → Polynomial n
  | [] => if q = 0 then [] else [(m, q)]
  | (a, b) :: ps =>
      if m = a then
        if q + b = 0 then ps else (a, q + b) :: ps
      else (a, b) :: insertTerm m q ps

def add : Polynomial n → Polynomial n → Polynomial n
  | [], q => q
  | (m, a) :: ps, q => insertTerm m a (add ps q)

def neg (p : Polynomial n) : Polynomial n := p.map (fun t => (t.1, -t.2))

def mulTerm (m : Monomial n) (a : ℚ) : Polynomial n → Polynomial n
  | [] => []
  | (s, b) :: ps => insertTerm (mulMonomial m s) (a*b) (mulTerm m a ps)

def mul : Polynomial n → Polynomial n → Polynomial n
  | [], _ => []
  | (m, a) :: ps, q => add (mulTerm m a q) (mul ps q)

def normalize : Expr n → Polynomial n
  | .const q => insertTerm [] q []
  | .var i => [([i], 1)]
  | .add p q => add (normalize p) (normalize q)
  | .neg p => neg (normalize p)
  | .mul p q => mul (normalize p) (normalize q)

noncomputable def monomialValue (z : Fin n → ℝ) : Monomial n → ℝ
  | [] => 1
  | i :: is => z i * monomialValue z is

noncomputable def value (z : Fin n → ℝ) : Polynomial n → ℝ
  | [] => 0
  | (m, a) :: ps => (a : ℝ) * monomialValue z m + value z ps

theorem insertVar_sound (z : Fin n → ℝ) (i : Fin n) (m : Monomial n) :
    monomialValue z (insertVar i m) = z i * monomialValue z m := by
  induction m with
  | nil => rfl
  | cons j js ih =>
      simp only [insertVar]
      split_ifs
      · rfl
      · simp only [monomialValue, ih]
        ring

theorem mulMonomial_sound (z : Fin n → ℝ) (a b : Monomial n) :
    monomialValue z (mulMonomial a b) = monomialValue z a * monomialValue z b := by
  induction a with
  | nil => simp [mulMonomial, monomialValue]
  | cons i is ih =>
      rw [mulMonomial, insertVar_sound, ih, monomialValue]
      ring

theorem insertTerm_sound (z : Fin n → ℝ) (m : Monomial n) (q : ℚ)
    (p : Polynomial n) :
    value z (insertTerm m q p) = (q : ℝ) * monomialValue z m + value z p := by
  induction p with
  | nil =>
      by_cases hq : q = 0
      · simp [insertTerm, hq, value]
      · simp [insertTerm, hq, value]
  | cons t ps ih =>
      rcases t with ⟨a, b⟩
      by_cases hm : m = a
      · subst m
        by_cases hq : q+b=0
        · have hR : (q : ℝ)+(b : ℝ)=0 := by exact_mod_cast hq
          simp only [insertTerm, ite_true, ite_eq_left hq, value]
          have hm := congrArg (fun t : ℝ => t * monomialValue z a) hR
          nlinarith only [hm]
        · simp only [insertTerm, ite_true, ite_eq_right hq, value, Rat.cast_add]
          ring
      · simp only [insertTerm, ite_eq_right hm, value, ih]
        ring

theorem add_sound (z : Fin n → ℝ) (p q : Polynomial n) :
    value z (add p q) = value z p + value z q := by
  induction p with
  | nil => simp [add, value]
  | cons t ps ih =>
      rcases t with ⟨m, a⟩
      rw [add, insertTerm_sound, ih, value]
      ring

theorem neg_sound (z : Fin n → ℝ) (p : Polynomial n) :
    value z (neg p) = -value z p := by
  induction p with
  | nil => simp [neg, value]
  | cons t ps ih =>
      rcases t with ⟨m, a⟩
      change ((-a : ℚ) : ℝ) * monomialValue z m + value z (neg ps) =
        -((a : ℝ) * monomialValue z m + value z ps)
      rw [Rat.cast_neg, ih]
      ring

theorem mulTerm_sound (z : Fin n → ℝ) (m : Monomial n) (a : ℚ)
    (q : Polynomial n) :
    value z (mulTerm m a q) = (a : ℝ) * monomialValue z m * value z q := by
  induction q with
  | nil => simp [mulTerm, value]
  | cons t ps ih =>
      rcases t with ⟨s, b⟩
      rw [mulTerm, insertTerm_sound, mulMonomial_sound, ih, value, Rat.cast_mul]
      ring

theorem mul_sound (z : Fin n → ℝ) (p q : Polynomial n) :
    value z (mul p q) = value z p * value z q := by
  induction p with
  | nil => simp [mul, value]
  | cons t ps ih =>
      rcases t with ⟨m, a⟩
      rw [mul, add_sound, mulTerm_sound, ih, value]
      ring

/-- The normalizer has an unconditional real-valued semantics. -/
theorem normalize_sound (p : Expr n) (z : Fin n → ℝ) :
    value z (normalize p) = p.eval z := by
  induction p with
  | const q => simp [normalize, insertTerm_sound, value, monomialValue, Expr.eval]
  | var i => simp [normalize, value, monomialValue, Expr.eval]
  | add p q hp hq => rw [normalize, add_sound, hp, hq]; rfl
  | neg p hp => rw [normalize, neg_sound, hp]; rfl
  | mul p q hp hq => rw [normalize, mul_sound, hp, hq]; rfl

def equalCheck (p q : Expr n) : Bool := decide (normalize (p-q) = [])

theorem equalCheck_sound {p q : Expr n} (h : equalCheck p q = true)
    (z : Fin n → ℝ) : p.eval z = q.eval z := by
  have hn : normalize (p-q) = [] := of_decide_eq_true h
  have hv := normalize_sound (p-q) z
  rw [hn] at hv
  change (0 : ℝ) = p.eval z + -q.eval z at hv
  linarith

end DiskCovering.N21.Lower.Candidate.CenterStationarityPolynomial
