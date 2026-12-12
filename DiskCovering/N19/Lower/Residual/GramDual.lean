module

public import DiskCovering.N19.Lower.Exact.RationalSOS

@[expose] public section

/-!
The rational dual certificate used by the actual N19 two-ear half models.

All fields of `Problem` and `Certificate` are finite rational data.  The
checker verifies the rational coefficient identity directly, and its
soundness theorem evaluates those coefficients on the Gram matrix of planar
points.

The ridge term `ridge * I` and its trace contribution are absorbed directly
into the row multipliers, so the checked identity already accounts for the
ridge without any separate trace bound.
-/

namespace DiskCovering.N19.Lower.Residual.Hexagon.GramDual
open Geometry.Basic (dot)

open Matrix
open scoped BigOperators

/-- A homogeneous affine expression in Gram entries and free capacities. -/
structure Form (n k : ℕ) where
  gram : Matrix (Fin n) (Fin n) ℚ
  free : Fin k → ℚ
  deriving DecidableEq

def Form.add {n k : ℕ} (a b : Form n k) : Form n k where
  gram i j := a.gram i j + b.gram i j
  free j := a.free j + b.free j

def Form.scale {n k : ℕ} (a : Form n k) (q : ℚ) : Form n k where
  gram i j := q * a.gram i j
  free j := q * a.free j

def Form.sum {n k : ℕ} {ι : Type*} [Fintype ι]
    (a : ι → Form n k) : Form n k where
  gram i j := ∑ t, (a t).gram i j
  free j := ∑ t, (a t).free j

/-- Evaluation uses actual two-dimensional points, with no rank relaxation
assumption supplied to the soundness theorem. -/
def Form.eval {n k : ℕ} (a : Form n k)
    (v : Fin n → Point) (z : Fin k → ℝ) : ℝ :=
  (∑ i, ∑ j, (a.gram i j : ℝ) * dot (v i) (v j)) +
    ∑ j, (a.free j : ℝ) * z j

theorem Form.eval_add {n k : ℕ} (a b : Form n k)
    (v : Fin n → Point) (z : Fin k → ℝ) :
    (a.add b).eval v z = a.eval v z + b.eval v z := by
  simp only [Form.eval, Form.add, Rat.cast_add, add_mul,
    Finset.sum_add_distrib]
  ring

theorem Form.eval_scale {n k : ℕ} (q : ℚ) (a : Form n k)
    (v : Fin n → Point) (z : Fin k → ℝ) :
    (a.scale q).eval v z = (q : ℝ) * a.eval v z := by
  simp only [Form.eval, Form.scale, Rat.cast_mul, mul_assoc,
    Finset.mul_sum, mul_add]

/-- The order of the finite sums is the only interchange needed below. -/
private theorem sum_rotate {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c := by
  calc
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ a, ∑ c, ∑ b, f a b c := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm

theorem Form.eval_sum {n k : ℕ} {ι : Type*} [Fintype ι]
    (a : ι → Form n k) (v : Fin n → Point) (z : Fin k → ℝ) :
    (Form.sum a).eval v z = ∑ t, (a t).eval v z := by
  simp only [Form.eval, Form.sum, Rat.cast_sum, Finset.sum_mul]
  have hfree : (∑ j, ∑ t, ((a t).free j : ℝ) * z j) =
      ∑ t, ∑ j, ((a t).free j : ℝ) * z j := Finset.sum_comm
  rw [sum_rotate (fun i j t => ((a t).gram i j : ℝ) * dot (v i) (v j)), hfree]
  exact Finset.sum_add_distrib.symm

/-- The generated input fixes every objective coefficient and constraint. -/
structure Problem (n k p q : ℕ) where
  objective : Form n k
  leRow : Fin p → Form n k
  leRhs : Fin p → ℚ
  eqRow : Fin q → Form n k
  eqRhs : Fin q → ℚ

/-- Pure finite proof data.  Zero pivots are permitted. -/
structure Certificate (n p q : ℕ) where
  leWeight : Fin p → ℚ
  eqWeight : Fin q → ℚ
  lower : Matrix (Fin n) (Fin n) ℚ
  pivots : Fin n → ℚ
  upper : ℚ

def combined {n k p q : ℕ} (P : Problem n k p q)
    (c : Certificate n p q) : Form n k :=
  (P.objective.add (Form.sum (fun i => (P.leRow i).scale (c.leWeight i)))).add
    (Form.sum (fun i => (P.eqRow i).scale (c.eqWeight i)))

def combinedRhs {n k p q : ℕ} (P : Problem n k p q)
    (c : Certificate n p q) : ℚ :=
  (∑ i, c.leWeight i * P.leRhs i) + ∑ i, c.eqWeight i * P.eqRhs i

/-- The matrix and every free-variable coefficient are checked exactly. -/
def check {n k p q : ℕ} (P : Problem n k p q)
    (c : Certificate n p q) : Bool := by
  letI : ∀ i j : Fin n, Decidable ((combined P c).gram i j =
      (c.lower * Matrix.diagonal c.pivots * c.lower.transpose) i j) :=
    fun _ _ => inferInstance
  exact decide (∀ i, 0 ≤ c.leWeight i) &&
    decide (∀ j, (combined P c).free j = 0) &&
    decide (∀ i j, (combined P c).gram i j =
      (c.lower * Matrix.diagonal c.pivots * c.lower.transpose) i j) &&
    decide (∀ i, 0 ≤ c.pivots i) &&
    decide (combinedRhs P c = c.upper)

theorem check_iff {n k p q : ℕ} (P : Problem n k p q)
    (c : Certificate n p q) : check P c = true ↔
    (∀ i, 0 ≤ c.leWeight i) ∧
    (∀ j, (combined P c).free j = 0) ∧
    (∀ i j, (combined P c).gram i j =
      (c.lower * Matrix.diagonal c.pivots * c.lower.transpose) i j) ∧
    (∀ i, 0 ≤ c.pivots i) ∧ combinedRhs P c = c.upper := by
  simp [check, and_assoc]

/-- These are the actual row obligations for the geometric input adapter.
They are semantic hypotheses of the theorem, never certificate fields. -/
def Feasible {n k p q : ℕ} (P : Problem n k p q)
    (v : Fin n → Point) (z : Fin k → ℝ) : Prop :=
  (∀ i, (P.leRow i).eval v z ≤ (P.leRhs i : ℝ)) ∧
  (∀ i, (P.eqRow i).eval v z = (P.eqRhs i : ℝ))

def Goal {n k p q : ℕ} (P : Problem n k p q)
    (c : Certificate n p q) : Prop :=
  ∀ (v : Fin n → Point) (z : Fin k → ℝ),
    Feasible P v z → -P.objective.eval v z ≤ (c.upper : ℝ)

/-- A checked rational dual is valid on every real planar realization of
its reconstructed row system. -/
theorem sound {n k p q : ℕ} (P : Problem n k p q)
    (c : Certificate n p q) (hc : check P c = true) : Goal P c := by
  rcases (check_iff P c).mp hc with ⟨hweight, hfree, hfactor, hpivots, hrhs⟩
  intro v z hfeas
  have hf : (combined P c).gram =
      c.lower * Matrix.diagonal c.pivots * c.lower.transpose := by
    ext i j
    exact hfactor i j
  have hpos := DiskCovering.N19.Lower.Exact.RationalSOS.pointGramPairing_nonneg_of_ldl
    (combined P c).gram c.lower c.pivots v hf hpivots
  have hreal : (combined P c).eval v z =
      DiskCovering.N19.Lower.Exact.RationalSOS.pointGramPairing
        ((combined P c).gram.map ((↑) : ℚ → ℝ)) v := by
    simp [Form.eval, DiskCovering.N19.Lower.Exact.RationalSOS.pointGramPairing, hfree]
  rw [← hreal] at hpos
  have hle : (∑ i, (c.leWeight i : ℝ) * (P.leRow i).eval v z) ≤
      ∑ i, (c.leWeight i : ℝ) * (P.leRhs i : ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (hfeas.1 i) (Rat.cast_nonneg.mpr (hweight i))
  have heq : (∑ i, (c.eqWeight i : ℝ) * (P.eqRow i).eval v z) =
      ∑ i, (c.eqWeight i : ℝ) * (P.eqRhs i : ℝ) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hfeas.2 i]
  have hsum : (combined P c).eval v z = P.objective.eval v z +
      (∑ i, (c.leWeight i : ℝ) * (P.leRow i).eval v z) +
      ∑ i, (c.eqWeight i : ℝ) * (P.eqRow i).eval v z := by
    simp only [combined, Form.eval_add, Form.eval_sum, Form.eval_scale]
  have hrhsR : (∑ i, (c.leWeight i : ℝ) * (P.leRhs i : ℝ)) +
      (∑ i, (c.eqWeight i : ℝ) * (P.eqRhs i : ℝ)) = (c.upper : ℝ) := by
    have h := congrArg (fun r : ℚ => (r : ℝ)) hrhs
    simpa only [combinedRhs, Rat.cast_add, Rat.cast_sum, Rat.cast_mul] using h
  rw [hsum, heq] at hpos
  linarith

/-- The zero-objective version is a certificate of geometric infeasibility. -/
theorem infeasible {n k p q : ℕ} (P : Problem n k p q)
    (c : Certificate n p q) (hc : check P c = true)
    (hobjective : ∀ v z, P.objective.eval v z = 0)
    (hnegative : c.upper < 0) :
    ∀ v z, ¬ Feasible P v z := by
  intro v z hfeas
  have h := sound P c hc v z hfeas
  rw [hobjective v z, neg_zero] at h
  have hn : (c.upper : ℝ) < 0 := by exact_mod_cast hnegative
  exact (not_le_of_gt hn) h

end DiskCovering.N19.Lower.Residual.Hexagon.GramDual
