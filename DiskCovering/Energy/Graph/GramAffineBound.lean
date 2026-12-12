module

public import DiskCovering.Energy.Graph.GramDomination

@[expose] public section

/-!
# Gram/affine dual certificates with the original trace budget

One theorem handles zero-objective exclusions and affine projection bounds.
The PSD endpoint reuses `GramDomination.check_sound`.  Rows are *necessary inequalities of the actual
geometric realization*.  Establishing those hypotheses from rod lengths and
cosine envelopes is a separate mathematical obligation, not a certificate field.

Both planar coordinates of all original nodes remain independent.  The trace
budget is `n * ridge`, where `n` is the number of original nodes, including the
eliminated centres and witnesses.
-/

namespace DiskCovering.Energy.Graph.GramAffineBound

open scoped BigOperators

abbrev Variable (n b : ℕ) := (Fin n × Fin n) ⊕ Fin b

noncomputable def linear {ι : Type*} [Fintype ι] (a v : ι → ℝ) : ℝ :=
  ∑ i, a i * v i

theorem linear_add {ι : Type*} [Fintype ι] (a b v : ι → ℝ) :
    linear (fun i => a i + b i) v = linear a v + linear b v := by
  simp only [linear, add_mul, Finset.sum_add_distrib]

theorem linear_sub {ι : Type*} [Fintype ι] (a b v : ι → ℝ) :
    linear (fun i => a i - b i) v = linear a v - linear b v := by
  simp only [linear, sub_mul, Finset.sum_sub_distrib]

theorem linear_smul {ι : Type*} [Fintype ι] (c : ℝ) (a v : ι → ℝ) :
    linear (fun i => c * a i) v = c * linear a v := by
  simp only [linear, Finset.mul_sum, mul_assoc]

theorem linear_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : κ → ι → ℝ) (v : ι → ℝ) :
    linear (fun i => ∑ k, a k i) v = ∑ k, linear (a k) v := by
  simp only [linear, Finset.sum_mul]
  exact Finset.sum_comm

/-- Packed Gram coefficients are interpreted as ordinary full-matrix
coefficients, so a packed off-diagonal coefficient must be halved on each side.
-/
structure Row (n b : ℕ) where
  kind : String
  coefficient : Variable n b → ℚ
  rhs : ℚ

noncomputable def Row.eval {n b : ℕ} (r : Row n b) (v : Variable n b → ℝ) : ℝ :=
  linear (fun i => (r.coefficient i : ℝ)) v

structure Problem (n b inequalities equalities : ℕ) where
  leRow : Fin inequalities → Row n b
  eqRow : Fin equalities → Row n b

noncomputable def coordinates {n b : ℕ} (x y : Fin n → ℝ) (phase : Fin b → ℝ) :
    Variable n b → ℝ :=
  Sum.elim (fun ij => x ij.1 * x ij.2 + y ij.1 * y ij.2) phase

theorem Row.eval_of_phase {n b : ℕ} (r : Row n b) (a : Fin b → ℚ)
    (hgram : ∀ i j, r.coefficient (.inl (i, j)) = 0)
    (hphase : ∀ i, r.coefficient (.inr i) = a i)
    (x y : Fin n → ℝ) (phase : Fin b → ℝ) :
    r.eval (coordinates x y phase) = ∑ i, (a i : ℝ) * phase i := by
  simp [Row.eval, linear, coordinates, Fintype.sum_sum_type,
    hgram, hphase]

def traceCoefficient (n b : ℕ) : Variable n b → ℚ :=
  Sum.elim (fun ij => if ij.1 = ij.2 then 1 else 0) (fun _ => 0)

def matrixCoefficient {n b : ℕ} (A : Fin n → Fin n → ℚ) : Variable n b → ℚ :=
  Sum.elim (fun ij => A ij.1 ij.2) (fun _ => 0)

theorem linear_trace {n b : ℕ} (x y : Fin n → ℝ) (phase : Fin b → ℝ) :
    linear (fun i => (traceCoefficient n b i : ℝ)) (coordinates x y phase) =
      ∑ i, ((x i)^2 + (y i)^2) := by
  classical
  simp [linear, traceCoefficient, coordinates, Fintype.sum_sum_type,
    Fintype.sum_prod_type, apply_ite, ite_mul, pow_two]

theorem linear_matrix {n b : ℕ} (A : Fin n → Fin n → ℚ)
    (x y : Fin n → ℝ) (phase : Fin b → ℝ) :
    linear (fun i => (matrixCoefficient (b := b) A i : ℝ))
        (coordinates x y phase) =
      DiskCovering.Energy.Graph.GramDomination.quad (fun i j => (A i j : ℝ)) x +
        DiskCovering.Energy.Graph.GramDomination.quad (fun i j => (A i j : ℝ)) y := by
  simp [linear, matrixCoefficient, coordinates, Fintype.sum_sum_type,
    Fintype.sum_prod_type, DiskCovering.Energy.Graph.GramDomination.quad, mul_add,
    Finset.sum_add_distrib, mul_assoc]

structure DualCertificate (n b inequalities equalities rank : ℕ) where
  leMultiplier : Fin inequalities → ℚ
  eqMultiplier : Fin equalities → ℚ
  objective : Row n b
  constant : ℚ
  ridge : ℚ
  bound : ℚ
  gram : DiskCovering.Energy.Graph.GramDomination.Certificate n rank

namespace DualCertificate

variable {n b ni ne rank : ℕ}

def combinedCoefficient (P : Problem n b ni ne)
    (c : DualCertificate n b ni ne rank) (v : Variable n b) : ℚ :=
  (∑ k, c.leMultiplier k * (P.leRow k).coefficient v) +
  (∑ k, c.eqMultiplier k * (P.eqRow k).coefficient v) -
  c.objective.coefficient v + c.ridge * traceCoefficient n b v

def matrix (P : Problem n b ni ne) (c : DualCertificate n b ni ne rank)
    (i j : Fin n) : ℚ := c.combinedCoefficient P (.inl (i, j))

def weightedRhs (P : Problem n b ni ne) (c : DualCertificate n b ni ne rank) : ℚ :=
  (∑ k, c.leMultiplier k * (P.leRow k).rhs) +
    ∑ k, c.eqMultiplier k * (P.eqRow k).rhs

def checkBudget (P : Problem n b ni ne) (c : DualCertificate n b ni ne rank) : Bool :=
  decide ((∀ k, 0 ≤ c.leMultiplier k) ∧ 0 ≤ c.ridge ∧
    (∀ a, c.combinedCoefficient P (.inr a) = 0) ∧
    c.weightedRhs P + c.ridge * n + c.constant ≤ c.bound)

def check (P : Problem n b ni ne) (c : DualCertificate n b ni ne rank) : Bool :=
  c.checkBudget P && DiskCovering.Energy.Graph.GramDomination.check (c.matrix P) c.gram

theorem combined_identity (P : Problem n b ni ne)
    (c : DualCertificate n b ni ne rank) (v : Variable n b → ℝ) :
    linear (fun i => (c.combinedCoefficient P i : ℝ)) v =
      (∑ k, (c.leMultiplier k : ℝ) * (P.leRow k).eval v) +
      (∑ k, (c.eqMultiplier k : ℝ) * (P.eqRow k).eval v) -
      c.objective.eval v + (c.ridge : ℝ) *
        linear (fun i => (traceCoefficient n b i : ℝ)) v := by
  simp only [combinedCoefficient, Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
    Rat.cast_sum, linear_add, linear_sub, linear_sum, linear_smul, DiskCovering.Energy.Graph.GramAffineBound.Row.eval]

/-- Exact dual soundness.  The hypotheses quantify over the actual complete row
families and all original node coordinates.  Neither a symmetry assumption nor
a harmonic-extension assumption occurs here.
-/
theorem check_sound (P : Problem n b ni ne)
    (c : DualCertificate n b ni ne rank) (hc : c.check P = true)
    (x y : Fin n → ℝ) (phase : Fin b → ℝ)
    (hle : ∀ k, (P.leRow k).eval (coordinates x y phase) ≤ (P.leRow k).rhs)
    (heq : ∀ k, (P.eqRow k).eval (coordinates x y phase) = (P.eqRow k).rhs)
    (hnorm : ∀ i, (x i)^2 + (y i)^2 ≤ 1) :
    c.objective.eval (coordinates x y phase) + (c.constant : ℝ) ≤ c.bound := by
  have checks : c.checkBudget P = true ∧
      DiskCovering.Energy.Graph.GramDomination.check (c.matrix P) c.gram = true := by
    simpa only [check, Bool.and_eq_true] using hc
  have budget : (∀ k, 0 ≤ c.leMultiplier k) ∧ 0 ≤ c.ridge ∧
      (∀ a, c.combinedCoefficient P (.inr a) = 0) ∧
      c.weightedRhs P + c.ridge * n + c.constant ≤ c.bound := by
    simpa only [checkBudget, decide_eq_true_eq] using checks.1
  have hcoeff : c.combinedCoefficient P = matrixCoefficient (b := b) (c.matrix P) := by
    funext v
    cases v with
    | inl ij => rfl
    | inr a => exact budget.2.2.1 a
  have hpsd := add_nonneg
    (DiskCovering.Energy.Graph.GramDomination.check_sound (c.matrix P) c.gram checks.2 x)
    (DiskCovering.Energy.Graph.GramDomination.check_sound (c.matrix P) c.gram checks.2 y)
  rw [← linear_matrix (c.matrix P) x y phase, ← hcoeff,
    combined_identity, linear_trace] at hpsd
  have hweightedLe :
      (∑ k, (c.leMultiplier k : ℝ) *
        (P.leRow k).eval (coordinates x y phase)) ≤
      ∑ k, (c.leMultiplier k : ℝ) * ((P.leRow k).rhs : ℝ) := by
    apply Finset.sum_le_sum
    intro k hk
    exact mul_le_mul_of_nonneg_left (hle k) (Rat.cast_nonneg.mpr (budget.1 k))
  have hweightedEq :
      (∑ k, (c.eqMultiplier k : ℝ) *
        (P.eqRow k).eval (coordinates x y phase)) =
      ∑ k, (c.eqMultiplier k : ℝ) * ((P.eqRow k).rhs : ℝ) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [heq k]
  have htrace : (∑ i, ((x i)^2 + (y i)^2)) ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hnorm i)
      _ = _ := by simp
  have hridge : (c.ridge : ℝ) * (∑ i, ((x i)^2 + (y i)^2)) ≤
      (c.ridge : ℝ) * n :=
    mul_le_mul_of_nonneg_left htrace (Rat.cast_nonneg.mpr budget.2.1)
  have hrhs : (c.weightedRhs P : ℝ) =
      (∑ k, (c.leMultiplier k : ℝ) * ((P.leRow k).rhs : ℝ)) +
        ∑ k, (c.eqMultiplier k : ℝ) * ((P.eqRow k).rhs : ℝ) := by
    simp only [weightedRhs, Rat.cast_add, Rat.cast_sum, Rat.cast_mul]
  have hclaim : (c.weightedRhs P : ℝ) + (c.ridge : ℝ) * n +
      (c.constant : ℝ) ≤ (c.bound : ℝ) := by
    exact_mod_cast budget.2.2.2
  linarith

/-- Exclusion is the special case of the zero objective and a negative bound. -/
theorem exclusion_sound (P : Problem n b ni ne)
    (c : DualCertificate n b ni ne rank) (hc : c.check P = true)
    (hobj : ∀ v, c.objective.coefficient v = 0)
    (hconstant : c.constant = 0) (hbound : c.bound < 0)
    (x y : Fin n → ℝ) (phase : Fin b → ℝ)
    (hle : ∀ k, (P.leRow k).eval (coordinates x y phase) ≤ (P.leRow k).rhs)
    (heq : ∀ k, (P.eqRow k).eval (coordinates x y phase) = (P.eqRow k).rhs)
    (hnorm : ∀ i, (x i)^2 + (y i)^2 ≤ 1) : False := by
  have h := c.check_sound P hc x y phase hle heq hnorm
  have hzero : c.objective.eval (coordinates x y phase) = 0 := by
    simp [DiskCovering.Energy.Graph.GramAffineBound.Row.eval, linear, hobj]
  rw [hzero, hconstant] at h
  have hnegative : (c.bound : ℝ) < 0 := by exact_mod_cast hbound
  norm_num at h
  linarith

end DualCertificate

end DiskCovering.Energy.Graph.GramAffineBound
