module

public import DiskCovering.Energy.Schur.HermitianSchur
public import DiskCovering.Energy.Schur.HermitianSchurBridge
meta import DiskCovering.Energy.Schur.HermitianSchurBridge

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.UnifiedKernels.HermitianBudget
open Geometry.Basic (sqNorm)

open Energy.Schur.Exact.HermitianSchur

variable {n : ℕ}

def scale (p : ℚ) (terms : Terms n) : Terms n :=
  terms.map (fun item => (p * item.1, item.2))

theorem eval_scale (p : ℚ) (terms : Terms n) (z : Fin n → Point) :
    eval z (scale p terms) = (p : ℝ) * eval z terms := by
  induction terms with
  | nil => simp [scale, eval]
  | cons item terms ih =>
    rcases item with ⟨q, k⟩
    change ((p*q : ℚ) : ℝ) * k.eval z + eval z (scale p terms) =
      (p : ℝ) * ((q : ℝ) * k.eval z + eval z terms)
    rw [Rat.cast_mul, ih]
    ring

theorem eval_append (left right : Terms n) (z : Fin n → Point) :
    eval z (left ++ right) = eval z left + eval z right := by
  induction left with
  | nil => simp [eval]
  | cons item left ih =>
    rcases item with ⟨q, k⟩
    change (q : ℝ) * k.eval z + eval z (left ++ right) =
      ((q : ℝ) * k.eval z + eval z left) + eval z right
    rw [ih, add_assoc]

/-- A normalized original measurement. A tight row may carry a signed price. -/
structure Row (n : ℕ) where
  atoms : Terms n
  price : ℚ
  constant : ℚ
  squared : ℚ
  tight : Bool

def Row.ceiling (r : Row n) (U : ℚ) : ℚ := r.constant + r.squared * U^2

def charged : List (Row n) → Terms n
  | [] => []
  | r :: more => scale r.price r.atoms ++ charged more

def fee (U : ℚ) : List (Row n) → ℚ
  | [] => 0
  | r :: more => r.price * r.ceiling U + fee U more

def signs : List (Row n) → Bool
  | [] => true
  | r :: more => decide (0 ≤ r.price ∨ r.tight = true) && signs more

def Realizes (U : ℚ) (z : Fin n → Point) (r : Row n) : Prop :=
  eval z r.atoms ≤ (r.ceiling U : ℝ) ∧ (r.tight = true → eval z r.atoms = (r.ceiling U : ℝ))

def rodRow (a b : Fin n) (p costSq : ℚ) : Row n :=
  ⟨[(1, .rod a b)], p, 0, costSq, false⟩

def pinRow (a : Fin n) (p : ℚ) : Row n :=
  ⟨[(1, .norm a)], p, 1, 0, true⟩

theorem rod_at_radius (a b : Fin n) (p costSq U : ℚ) (z : Fin n → Point)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (fit : ρ ≤ (U : ℝ)) (cost : 0 ≤ costSq)
    (rod : sqDist (z a) (z b) ≤ (costSq : ℝ)*ρ^2) :
    Realizes U z (rodRow a b p costSq) := by
  have sq := pow_le_pow_left₀ hρ fit 2
  have h := rod.trans (mul_le_mul_of_nonneg_left sq (by exact_mod_cast cost : (0 : ℝ) ≤ costSq))
  simpa [Realizes, rodRow, Row.ceiling, eval, Energy.Schur.Exact.HermitianSchur.Atom.eval] using h

theorem pin_at_unit (a : Fin n) (p U : ℚ) (z : Fin n → Point) (pin : sqNorm (z a) = 1) :
    Realizes U z (pinRow a p) := by
  simp [Realizes, pinRow, Row.ceiling, eval, Energy.Schur.Exact.HermitianSchur.Atom.eval, pin]

theorem charged_le_fee (U : ℚ) (z : Fin n → Point) (rows : List (Row n))
    (ok : signs rows = true) (used : ∀ r ∈ rows, Realizes U z r) :
    eval z (charged rows) ≤ (fee U rows : ℝ) := by
  induction rows with
  | nil => simp [charged, fee, eval]
  | cons r rows ih =>
    change (decide (0 ≤ r.price ∨ r.tight = true) && signs rows) = true at ok
    obtain ⟨sg, rest⟩ := Bool.and_eq_true_iff.mp ok
    have hr := used r (by simp)
    have one : (r.price : ℝ) * eval z r.atoms ≤ (r.price : ℝ) * (r.ceiling U : ℝ) := by
      rcases (of_decide_eq_true (by exact sg) : 0 ≤ r.price ∨ r.tight = true) with pos | exactRow
      · exact mul_le_mul_of_nonneg_left hr.1 (by exact_mod_cast pos)
      · rw [hr.2 exactRow]
    have tail := ih rest (fun r' mem => used r' (List.mem_cons_of_mem _ mem))
    simp only [charged, eval_append, eval_scale, fee, Rat.cast_add, Rat.cast_mul]
    exact add_le_add one tail

/-- Objective terms have their original orientation. Subtracting them is part of the checker. -/
def check (U demand : ℚ) (rows : List (Row n)) (objective : Terms n) : Bool :=
  (signs rows && decide (fee U rows < demand)) &&
    Energy.Schur.Exact.HermitianSchur.check (charged rows ++ scale (-1) objective)

theorem sound (U demand : ℚ) (rows : List (Row n)) (objective : Terms n)
    (accepted : check U demand rows objective = true) (z : Fin n → Point)
    (physical : ∀ r ∈ rows, Realizes U z r) (floor : (demand : ℝ) ≤ eval z objective) :
    False := by
  unfold check at accepted
  obtain ⟨left, matrix⟩ := Bool.and_eq_true_iff.mp accepted
  obtain ⟨legal, budget⟩ := Bool.and_eq_true_iff.mp left
  have psd := Energy.Schur.Exact.HermitianSchur.check_sound _ matrix z
  rw [eval_append, eval_scale] at psd
  have upper := charged_le_fee U z rows legal physical
  have strict : (fee U rows : ℝ) < (demand : ℝ) := by
    exact_mod_cast (of_decide_eq_true (by exact budget) : fee U rows < demand)
  norm_num only [Rat.cast_neg, Rat.cast_one, neg_one_mul] at psd
  linarith only [psd, upper, floor, strict]

end DiskCovering.N30.Lower.Classification.UnifiedKernels.HermitianBudget
