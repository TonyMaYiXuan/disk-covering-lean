module

public import DiskCovering.Exact.Root.RootIsolation
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-! Coordinatewise closed-box Banach theorem.

The checker-facing hypotheses below are ordinary inequalities on the actual
preconditioned equation map.  In particular, neither a zero nor a fixed point
is a field of a certificate.  Completeness and the fixed-point argument are
proved here, using the sup norm on `Fin n → ℝ`.
-/

namespace DiskCovering.Exact.Root.BoxContraction

open scoped BigOperators NNReal

abbrev Space (n : ℕ) := Fin n → ℝ

def box {n : ℕ} (c : Space n) (ρ : ℝ) : Set (Space n) :=
  {x | ∀ i, |x i - c i| ≤ ρ}

theorem mem_box_iff_norm {n : ℕ} {c x : Space n} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    x ∈ box c ρ ↔ ‖x - c‖ ≤ ρ := by
  rw [pi_norm_le_iff_of_nonneg hρ]
  simp only [box, Set.mem_ofPred_eq, Pi.sub_apply, Real.norm_eq_abs]

theorem box_eq_closedBall {n : ℕ} (c : Space n) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    box c ρ = Metric.closedBall c ρ := by
  ext x
  simpa only [Metric.mem_closedBall, dist_eq_norm] using
    (mem_box_iff_norm (c := c) (x := x) hρ)

theorem center_mem_box {n : ℕ} (c : Space n) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    c ∈ box c ρ := by
  intro i
  simpa using hρ

theorem box_complete {n : ℕ} (c : Space n) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsComplete (box c ρ) := by
  rw [box_eq_closedBall c hρ]
  exact Metric.isClosed_closedBall.isComplete

/-- Existence and uniqueness in the specified closed box.  The coordinate
contraction estimate is supplied for all pairs in this same box. -/
theorem exists_unique_zero {n : ℕ} (F : Space n → Space n)
    (A : Space n →ₗ[ℝ] Space n) (c : Space n) (ρ η q : ℝ)
    (hρ : 0 ≤ ρ) (_hη : 0 ≤ η) (hq : 0 ≤ q) (hq1 : q < 1)
    (hbudget : η + q * ρ ≤ ρ)
    (hA : Function.Injective A)
    (hcenter : ∀ i, |A (F c) i| ≤ η)
    (hcoordinate : ∀ x ∈ box c ρ, ∀ y ∈ box c ρ, ∀ i,
      |preconditioned F A x i - preconditioned F A y i| ≤ q * ‖x - y‖) :
    ∃! x : box c ρ, F x = 0 := by
  let T := preconditioned F A
  have hc : c ∈ box c ρ := center_mem_box c hρ
  have hcorrection : ∀ i, |T c i - c i| ≤ η := by
    intro i
    have heq : T c i - c i = -A (F c) i := by
      simp only [T, preconditioned, Pi.sub_apply]
      ring
    rw [heq, abs_neg]
    exact hcenter i
  have hmap : Set.MapsTo T (box c ρ) (box c ρ) := by
    intro x hx i
    have hxnorm : ‖x - c‖ ≤ ρ := (mem_box_iff_norm hρ).mp hx
    calc
      |T x i - c i| ≤ |T x i - T c i| + |T c i - c i| :=
        abs_sub_le (T x i) (T c i) (c i)
      _ ≤ q * ‖x - c‖ + η :=
        add_le_add (hcoordinate x hx c hc i) (hcorrection i)
      _ ≤ q * ρ + η := by
        have hmul : q * ‖x - c‖ ≤ q * ρ := mul_le_mul_of_nonneg_left hxnorm hq
        linarith
      _ ≤ ρ := by linarith [hbudget]
  let K : ℝ≥0 := ⟨q, hq⟩
  have hcontract : ContractingWith K (hmap.restrict T (box c ρ) (box c ρ)) := by
    refine ⟨hq1, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (T (x : Space n)) (T (y : Space n)) ≤
      q * dist (x : Space n) (y : Space n)
    rw [dist_eq_norm, dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hq (norm_nonneg _))).mpr
    intro i
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using
      hcoordinate x x.property y y.property i
  exact DiskCovering.Exact.Root.exists_unique_zero_of_contraction F A hA (box c ρ) K
    (box_complete c hρ) hmap hcontract ⟨c, hc⟩

/-- A matrix is converted to a linear map without changing its entries or its
matrix-vector action. -/
noncomputable def matrixLinear {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) :
    Space n →ₗ[ℝ] Space n where
  toFun := fun x => Y.mulVec x
  map_add' := by
    intro x y
    ext i
    simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro a x
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]

@[simp] theorem matrixLinear_apply {n : ℕ}
    (Y : Matrix (Fin n) (Fin n) ℝ) (x : Space n) :
    matrixLinear Y x = Y.mulVec x := rfl

/-- The direct matrix-facing version used by the 198-coordinate certificate. -/
theorem exists_unique_zero_matrix {n : ℕ} (F : Space n → Space n)
    (Y : Matrix (Fin n) (Fin n) ℝ) (c : Space n) (ρ η q : ℝ)
    (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hq : 0 ≤ q) (hq1 : q < 1)
    (hbudget : η + q * ρ ≤ ρ)
    (hY : Function.Injective Y.mulVec)
    (hcenter : ∀ i, |Y.mulVec (F c) i| ≤ η)
    (hcoordinate : ∀ x ∈ box c ρ, ∀ y ∈ box c ρ, ∀ i,
      |(x - Y.mulVec (F x)) i - (y - Y.mulVec (F y)) i| ≤ q * ‖x - y‖) :
    ∃! x : box c ρ, F x = 0 := by
  exact exists_unique_zero F (matrixLinear Y) c ρ η q hρ hη hq hq1
    hbudget hY hcenter hcoordinate

/-- Existence in ordinary ambient-vector form, with uniqueness in the box
stated explicitly.  This is convenient for `Classical.choose` at the case
configuration layer. -/
theorem exists_zero_and_unique {n : ℕ} (F : Space n → Space n)
    (Y : Matrix (Fin n) (Fin n) ℝ) (c : Space n) (ρ η q : ℝ)
    (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hq : 0 ≤ q) (hq1 : q < 1)
    (hbudget : η + q * ρ ≤ ρ)
    (hY : Function.Injective Y.mulVec)
    (hcenter : ∀ i, |Y.mulVec (F c) i| ≤ η)
    (hcoordinate : ∀ x ∈ box c ρ, ∀ y ∈ box c ρ, ∀ i,
      |(x - Y.mulVec (F x)) i - (y - Y.mulVec (F y)) i| ≤ q * ‖x - y‖) :
    ∃ x : Space n, x ∈ box c ρ ∧ F x = 0 ∧
      ∀ y ∈ box c ρ, F y = 0 → y = x := by
  obtain ⟨x, hx, hunique⟩ := exists_unique_zero_matrix F Y c ρ η q
    hρ hη hq hq1 hbudget hY hcenter hcoordinate
  refine ⟨x, x.property, hx, ?_⟩
  intro y hy hFy
  exact congrArg Subtype.val (hunique ⟨y, hy⟩ hFy)

end DiskCovering.Exact.Root.BoxContraction
