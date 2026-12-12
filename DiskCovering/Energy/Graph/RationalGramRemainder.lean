module

public import DiskCovering.Energy.Graph.JointQuadraticForm

@[expose] public section

/-!
An exact finite checker for a signed rational Gram approximation.
A + NegativeGram + eta I = PositiveGram + symmetric DD remainder.
All Gram weights and eta are nonnegative. Diagonal dominance is checked
with exact rational absolute values, not floating spectral estimates.

The semantic result is a scalar quadratic inequality for every real vector.
No Matrix.PosSemidef API, eigensolver, or external certificate verdict is used.
-/

namespace DiskCovering.Energy.Graph.RationalGramRemainder
open Geometry.Basic (dot)

open scoped BigOperators

abbrev QMatrix (n : Nat) := DiskCovering.Energy.Graph.JointQuadraticForm.QMatrix n
abbrev GramRow := DiskCovering.Energy.Graph.BoundaryGramResponse.GramRow

structure Certificate where
  positive : Array GramRow
  negative : Array GramRow
  eta : ℚ
  deriving Repr, DecidableEq

def gram {n : Nat} (rows : Array GramRow) : QMatrix n := fun i j =>
  ∑ k : Fin rows.size, rows[k].weight*rows[k].at i*rows[k].at j

def shifted {n : Nat} (A : QMatrix n) (c : Certificate) : QMatrix n :=
  fun i j => A i j+gram c.negative i j+(if i=j then c.eta else 0)

def remainder {n : Nat} (A : QMatrix n) (c : Certificate) : QMatrix n :=
  fun i j => shifted A c i j-gram c.positive i j

def Conditions {n : Nat} (A : QMatrix n) (c : Certificate) : Prop :=
  0 ≤ c.eta ∧
  (∀ k : Fin c.positive.size, 0 ≤ c.positive[k].weight ∧ c.positive[k].vector.size = n) ∧
  (∀ k : Fin c.negative.size, 0 ≤ c.negative[k].weight ∧ c.negative[k].vector.size = n) ∧
  (∀ i j, remainder A c i j = remainder A c j i) ∧
  ∀ i, (∑ j, if i=j then 0 else |remainder A c i j|) ≤ remainder A c i i

instance {n : Nat} (A : QMatrix n) (c : Certificate) : Decidable (Conditions A c) := by
  unfold Conditions
  infer_instance

def check {n : Nat} (A : QMatrix n) (c : Certificate) : Bool := decide (Conditions A c)

theorem conditions_of_check {n : Nat} (A : QMatrix n) (c : Certificate)
    (hc : check A c = true) : Conditions A c := of_decide_eq_true hc

theorem gram_symmetric {n : Nat} (rows : Array GramRow) (i j : Fin n) :
    gram rows i j = gram rows j i := by
  unfold gram
  apply Finset.sum_congr rfl
  intro k _
  ring

noncomputable section

abbrev scalarQuad {n : Nat} (A : QMatrix n) (x : Fin n → ℝ) : ℝ :=
  DiskCovering.Energy.Graph.JointQuadraticForm.qEval A x

abbrev rowDot {n : Nat} (r : GramRow) (x : Fin n → ℝ) : ℝ :=
  DiskCovering.Energy.Graph.JointQuadraticForm.dot r.at x

def realQuad {n : Nat} (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j*x i*x j

theorem gram_eval {n : Nat} (rows : Array GramRow) (x : Fin n → ℝ) :
    scalarQuad (gram rows) x =
      ∑ k : Fin rows.size, (rows[k].weight : ℝ)*(rowDot rows[k] x)^2 := by
  change DiskCovering.Energy.Graph.JointQuadraticForm.qEval (gram rows) x = _
  unfold gram
  rw [DiskCovering.Energy.Graph.JointQuadraticForm.eval_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hm : (fun i j : Fin n => rows[k].weight*rows[k].at i*rows[k].at j) =
      (fun i j => rows[k].weight*DiskCovering.Energy.Graph.JointQuadraticForm.outer rows[k].at rows[k].at i j) := by
    funext i j
    dsimp [DiskCovering.Energy.Graph.JointQuadraticForm.outer]
    ring
  rw [hm,DiskCovering.Energy.Graph.JointQuadraticForm.eval_smul,DiskCovering.Energy.Graph.JointQuadraticForm.eval_outer_self]

theorem gram_nonneg {n : Nat} (rows : Array GramRow)
    (hw : ∀ k : Fin rows.size, 0 ≤ rows[k].weight) (x : Fin n → ℝ) :
    0 ≤ scalarQuad (gram rows) x := by
  rw [gram_eval]
  apply Finset.sum_nonneg
  intro k _
  have hk : (0 : ℝ) ≤ (rows[k].weight : ℝ) := by exact_mod_cast hw k
  exact mul_nonneg hk (sq_nonneg _)

/-- The elementary off-diagonal estimate, with its sign handled exactly. -/
theorem signed_pair_nonneg (a x y : ℝ) :
    0 ≤ 2*a*x*y + |a| * x^2 + |a| * y^2 := by
  by_cases ha : 0 ≤ a
  · rw [abs_of_nonneg ha]
    have h := mul_nonneg ha (sq_nonneg (x+y))
    nlinarith
  · have hn : a ≤ 0 := le_of_not_ge ha
    rw [abs_of_nonpos hn]
    have h := mul_nonneg (neg_nonneg.mpr hn) (sq_nonneg (x-y))
    nlinarith

/-- Symmetric diagonal dominance with nonnegative diagonal surplus proves
nonnegativity on EVERY real vector. The off-diagonal entries may be signed. -/
theorem real_dd_nonneg {n : Nat} (A : Fin n → Fin n → ℝ)
    (hs : ∀ i j, A i j = A j i)
    (hd : ∀ i, (∑ j, if i=j then 0 else |A i j|) ≤ A i i)
    (x : Fin n → ℝ) : 0 ≤ realQuad A x := by
  classical
  let O : Fin n → Fin n → ℝ := fun i j => if i=j then 0 else A i j
  let D : ℝ := ∑ i, A i i*x i^2
  let P : ℝ := ∑ i, ∑ j, |O i j| * x i^2
  let E : ℝ := ∑ i, ∑ j, O i j*x i*x j
  have ho (i j : Fin n) : O i j = O j i := by
    dsimp [O]
    by_cases hij : i=j
    · subst j
      simp
    · simp only [hij,Ne.symm hij,ite_false]
      exact hs i j
  have hrow (i : Fin n) : (∑ j, |O i j|) ≤ A i i := by
    simpa only [O,apply_ite,abs_zero] using hd i
  have hpaid : P ≤ D := by
    dsimp [P,D]
    calc
      _ = ∑ i, (∑ j, |O i j|)*x i^2 := by simp only [Finset.sum_mul]
      _ ≤ ∑ i, A i i*x i^2 :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _))
  have hswap : (∑ i, ∑ j, |O i j| * x j^2) = P := by
    rw [Finset.sum_comm]
    dsimp [P]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [ho j i]
  have htwice : (∑ i, ∑ j, 2*O i j*x i*x j) = 2*E := by
    dsimp [E]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hpair : 0 ≤ 2*E+P+P := by
    have hh : 0 ≤ ∑ i, ∑ j,
        (2*O i j*x i*x j + |O i j| * x i^2 + |O i j| * x j^2) := by
      apply Finset.sum_nonneg
      intro i _
      apply Finset.sum_nonneg
      intro j _
      exact signed_pair_nonneg (O i j) (x i) (x j)
    simp only [Finset.sum_add_distrib] at hh
    rw [htwice,hswap] at hh
    exact hh
  have hsplit : realQuad A x = D+E := by
    have ht (i j : Fin n) : A i j*x i*x j =
        (if i=j then A i i*x i^2 else 0)+O i j*x i*x j := by
      by_cases hij : i=j
      · subst j
        simp [O,pow_two,mul_assoc]
      · simp [O,hij]
    dsimp [realQuad,D,E]
    simp_rw [ht,Finset.sum_add_distrib]
    simp
  rw [hsplit]
  linarith

theorem rational_dd_nonneg {n : Nat} (A : QMatrix n)
    (hs : ∀ i j, A i j = A j i)
    (hd : ∀ i, (∑ j, if i=j then 0 else |A i j|) ≤ A i i)
    (x : Fin n → ℝ) : 0 ≤ scalarQuad A x := by
  apply real_dd_nonneg (fun i j => (A i j : ℝ))
  · intro i j
    exact_mod_cast hs i j
  · intro i
    have hcast : ((∑ j, if i = j then (0 : ℚ) else |A i j| : ℚ) : ℝ) ≤
        (A i i : ℝ) := Rat.cast_le.mpr (hd i)
    rw [Rat.cast_sum] at hcast
    convert hcast using 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i = j <;> simp [hij, Rat.cast_abs]

/-- Finite rational data imply the required global scalar PSD statement. -/
theorem check_sound {n : Nat} (A : QMatrix n) (c : Certificate)
    (hc : check A c = true) (x : Fin n → ℝ) :
    0 ≤ scalarQuad (shifted A c) x := by
  obtain ⟨_heta,hpositive,_hnegative,hs,hd⟩ := conditions_of_check A c hc
  have hrem := rational_dd_nonneg (remainder A c) hs hd x
  have hpos := gram_nonneg c.positive (fun k => (hpositive k).1) x
  have hid := DiskCovering.Energy.Graph.JointQuadraticForm.eval_sub (shifted A c) (gram c.positive) x
  change scalarQuad (remainder A c) x =
    scalarQuad (shifted A c) x-scalarQuad (gram c.positive) x at hid
  linarith

theorem shifted_symmetric {n : Nat} (A : QMatrix n) (c : Certificate)
    (hc : check A c = true) (i j : Fin n) :
    shifted A c i j = shifted A c j i := by
  have hh := (conditions_of_check A c hc).2.2.2.1 i j
  have hg := gram_symmetric c.positive i j
  dsimp [remainder] at hh
  linarith

theorem shifted_eval {n : Nat} (A : QMatrix n) (c : Certificate) (x : Fin n → ℝ) :
    scalarQuad (shifted A c) x = scalarQuad A x +
      (∑ k : Fin c.negative.size, (c.negative[k].weight : ℝ)*(rowDot c.negative[k] x)^2) +
      (c.eta : ℝ)*(∑ i, x i^2) := by
  change DiskCovering.Energy.Graph.JointQuadraticForm.qEval (shifted A c) x = _
  unfold shifted
  rw [DiskCovering.Energy.Graph.JointQuadraticForm.eval_add, DiskCovering.Energy.Graph.JointQuadraticForm.eval_add]
  change scalarQuad A x + scalarQuad (gram c.negative) x +
    scalarQuad (fun i j : Fin n => if i = j then c.eta else 0) x = _
  have hdiag : scalarQuad (fun i j : Fin n => if i=j then c.eta else 0) x =
      (c.eta : ℝ)*(∑ i, x i^2) := by
    unfold scalarQuad DiskCovering.Energy.Graph.JointQuadraticForm.qEval
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp [pow_two, mul_assoc]
    · intro j _ hji
      simp [Ne.symm hji]
    · simp
  rw [gram_eval, hdiag]

/-- Directly usable as the negative-part payment in a whole-angle Taylor
bound. The eta error is charged to the actual squared coordinate norm. -/
theorem check_lower {n : Nat} (A : QMatrix n) (c : Certificate)
    (hc : check A c = true) (x : Fin n → ℝ) :
    -(∑ k : Fin c.negative.size, (c.negative[k].weight : ℝ)*(rowDot c.negative[k] x)^2)
      -(c.eta : ℝ)*(∑ i, x i^2) ≤ scalarQuad A x := by
  have hh := check_sound A c hc x
  rw [shifted_eval] at hh
  linarith

end
end DiskCovering.Energy.Graph.RationalGramRemainder
