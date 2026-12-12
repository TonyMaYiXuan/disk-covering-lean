module

public import DiskCovering.Exact.Interval.IntervalArithmetic
public import DiskCovering.Energy.Graph.GramDomination

@[expose] public section

/-! Strict positivity from rational interval congruences.

The certificate consists only of a rational upper triangular change of
coordinates and rational entry bounds.  No eigenvalue oracle, real matrix
inverse, or assumed positivity is part of the data.  A symmetric envelope
for the off-diagonal entries also makes the theorem applicable when two
independent interval evaluations of transposed entries have different widths.
-/

namespace DiskCovering.Energy.Graph.IntervalMatrixPositive

open scoped BigOperators
open Exact.Interval DiskCovering.Energy.Graph.GramDomination

def sumBounds {ι : Type*} [Fintype ι] (a : ι → Bounds) : Bounds :=
  ⟨∑ i, (a i).lo, ∑ i, (a i).hi⟩

theorem sumBounds_contains {ι : Type*} [Fintype ι]
    {a : ι → Bounds} {x : ι → ℝ} (h : ∀ i, Contains (a i) (x i)) :
    Contains (sumBounds a) (∑ i, x i) := by
  constructor
  · change ((∑ i, (a i).lo : ℚ) : ℝ) ≤ ∑ i, x i
    rw [Rat.cast_sum]
    exact Finset.sum_le_sum (fun i _ => (h i).1)
  · change (∑ i, x i) ≤ ((∑ i, (a i).hi : ℚ) : ℝ)
    rw [Rat.cast_sum]
    exact Finset.sum_le_sum (fun i _ => (h i).2)

def productBounds {n : ℕ} (A B : Fin n → Fin n → Bounds) :
    Fin n → Fin n → Bounds :=
  fun i j => sumBounds (fun k => mulBounds (A i k) (B k j))

theorem productBounds_contains {n : ℕ}
    {A B : Fin n → Fin n → Bounds} {X Y : Fin n → Fin n → ℝ}
    (hA : ∀ i j, Contains (A i j) (X i j))
    (hB : ∀ i j, Contains (B i j) (Y i j)) (i j : Fin n) :
    Contains (productBounds A B i j) (∑ k, X i k * Y k j) :=
  sumBounds_contains (fun k => mulBounds_contains (hA i k) (hB k j))

noncomputable def applyMatrix {n : ℕ} (R : Fin n → Fin n → ℝ)
    (y : Fin n → ℝ) : Fin n → ℝ := fun i => ∑ j, R i j * y j

noncomputable def congruence {n : ℕ} (R H : Fin n → Fin n → ℝ) :
    Fin n → Fin n → ℝ := fun i j => ∑ k, ∑ l, R k i * H k l * R l j

def congruenceBounds {n : ℕ} (R : Fin n → Fin n → ℚ)
    (H : Fin n → Fin n → Bounds) : Fin n → Fin n → Bounds :=
  productBounds (fun i k => pointBounds (R k i))
    (productBounds H (fun l j => pointBounds (R l j)))

def matrixData {n : ℕ} {α : Type*} (f : Fin n → Fin n → α) : Array (Array α) :=
  Array.ofFn (fun i => Array.ofFn (f i))

def matrixRead {n : ℕ} {α : Type*} (fallback : α)
    (a : Array (Array α)) (i j : Fin n) : α :=
  (a.getD i.val #[]).getD j.val fallback

theorem matrixRead_matrixData {n : ℕ} {α : Type*} (fallback : α)
    (f : Fin n → Fin n → α) (i j : Fin n) :
    matrixRead fallback (matrixData f) i j = f i j := by
  simp [matrixRead, matrixData]

/-- Materialize the enclosure and both products as actual arrays. Returning
matrix-shaped functions between the products can recompute their backing
arrays on every lookup; concrete array values preserve the intended sharing. -/
def congruenceBoundsArray {n : ℕ} (R : Fin n → Fin n → ℚ)
    (H : Fin n → Fin n → Bounds) : Array (Array Bounds) :=
  let a := matrixData H
  let hr := matrixData (productBounds (matrixRead ⟨0, 0⟩ a)
    (fun l j => pointBounds (R l j)))
  matrixData (productBounds (fun i k => pointBounds (R k i))
    (matrixRead ⟨0, 0⟩ hr))

theorem read_congruenceBoundsArray {n : ℕ} (R : Fin n → Fin n → ℚ)
    (H : Fin n → Fin n → Bounds) (i j : Fin n) :
    matrixRead ⟨0, 0⟩ (congruenceBoundsArray R H) i j =
      congruenceBounds R H i j := by
  simp [congruenceBoundsArray, congruenceBounds, productBounds, matrixRead_matrixData]

theorem congruenceBounds_contains {n : ℕ}
    (R : Fin n → Fin n → ℚ) {H : Fin n → Fin n → Bounds}
    {X : Fin n → Fin n → ℝ} (hH : ∀ i j, Contains (H i j) (X i j))
    (i j : Fin n) :
    Contains (congruenceBounds R H i j)
      (congruence (fun k l => (R k l : ℝ)) X i j) := by
  have h := productBounds_contains
    (fun i k => pointBounds_contains (R k i))
    (fun k j => productBounds_contains hH
      (fun l j => pointBounds_contains (R l j)) k j) i j
  simpa only [congruenceBounds, congruence, Finset.mul_sum, mul_assoc] using h

theorem quad_congruence {n : ℕ} (R H : Fin n → Fin n → ℝ)
    (y : Fin n → ℝ) :
    quad (congruence R H) y = quad H (applyMatrix R y) := by
  unfold quad congruence applyMatrix
  simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  calc
    (∑ i, ∑ j, ∑ k, ∑ l, R k i * H k l * R l j * y i * y j) =
        ∑ i, ∑ k, ∑ j, ∑ l, R k i * H k l * R l j * y i * y j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, ∑ l, R k i * H k l * R l j * y i * y j :=
      Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ l, ∑ j, R k i * H k l * R l j * y i * y j := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ k, ∑ l, ∑ i, ∑ j, R k i * H k l * R l j * y i * y j := by
      apply Finset.sum_congr rfl
      intro k _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring

noncomputable def off {n : ℕ} (A : Fin n → Fin n → ℝ)
    (i j : Fin n) : ℝ := if i = j then 0 else A i j

private theorem quad_split {n : ℕ} (A : Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) :
    quad A x = (∑ i, A i i * x i ^ 2) + quad (off A) x := by
  have he (i j : Fin n) : A i j * x i * x j =
      (if j = i then A i i * x i ^ 2 else 0) + off A i j * x i * x j := by
    by_cases hij : i = j
    · subst j
      simp [off, pow_two, mul_assoc]
    · simp [off, hij, Ne.symm hij]
  simp only [quad, he, Finset.sum_add_distrib]
  simp

/-- Elementary weighted diagonal-dominance estimate. -/
theorem quad_lower_of_envelope {n : ℕ} (A W : Fin n → Fin n → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (hWs : ∀ i j, W i j = W j i)
    (hA : ∀ i j, |off A i j| ≤ W i j) (x : Fin n → ℝ) :
    (∑ i, (A i i - ∑ j, W i j) * x i ^ 2) ≤ quad A x := by
  have hpair (i j : Fin n) :
      -(W i j * (x i ^ 2 + x j ^ 2)) ≤ 2 * (off A i j * x i * x j) := by
    have hp := sq_nonneg (|x i| - |x j|)
    have hmul := mul_le_mul_of_nonneg_right (hA i j)
      (mul_nonneg (abs_nonneg (x i)) (abs_nonneg (x j)))
    have hneg := neg_abs_le (off A i j * x i * x j)
    have hyoung : 2 * |x i| * |x j| ≤ x i ^ 2 + x j ^ 2 := by
      nlinarith only [hp, sq_abs (x i), sq_abs (x j)]
    have hy := mul_le_mul_of_nonneg_left hyoung (hW i j)
    rw [abs_mul, abs_mul] at hneg
    nlinarith only [hmul, hneg, hy]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hpair i j))
  have hid : (∑ i, ∑ j, W i j * (x i ^ 2 + x j ^ 2)) =
      2 * ∑ i, (∑ j, W i j) * x i ^ 2 := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hs : (∑ i, ∑ j, W i j * x j ^ 2) =
        ∑ i, (∑ j, W i j) * x i ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      calc
        (∑ j, W j i * x i ^ 2) = ∑ j, W i j * x i ^ 2 := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hWs j i]
        _ = (∑ j, W i j) * x i ^ 2 := (Finset.sum_mul _ _ _).symm
    rw [hs]
    simp_rw [← Finset.sum_mul]
    ring
  simp only [Finset.sum_neg_distrib, ← Finset.mul_sum] at hsum
  rw [hid] at hsum
  rw [quad_split A x]
  have he : (∑ i, (A i i - ∑ j, W i j) * x i ^ 2) =
      (∑ i, A i i * x i ^ 2) - ∑ i, (∑ j, W i j) * x i ^ 2 := by
    simp only [sub_mul, Finset.sum_sub_distrib]
  rw [he]
  change -(2 * ∑ i, (∑ j, W i j) * x i ^ 2) ≤ 2 * quad (off A) x at hsum
  linarith

def pairBound {n : ℕ} (a : Fin n → Fin n → Bounds) (i j : Fin n) : ℚ :=
  if i = j then 0 else max (absUpper (a i j)) (absUpper (a j i))

def dominanceCheck {n : ℕ} (a : Fin n → Fin n → Bounds) : Bool :=
  decide (∀ i, (∑ j, pairBound a i j) < (a i i).lo)

/-- The array representation is computational only; this equation connects
the exact same finite check to the general interval theorem. -/
def dominanceCheckArray {n : ℕ} (R : Fin n → Fin n → ℚ)
    (H : Fin n → Fin n → Bounds) : Bool :=
  let c := congruenceBoundsArray R H
  dominanceCheck (n := n) (matrixRead ⟨0, 0⟩ c)

theorem dominanceCheckArray_eq {n : ℕ} (R : Fin n → Fin n → ℚ)
    (H : Fin n → Fin n → Bounds) :
    dominanceCheckArray R H = dominanceCheck (congruenceBounds R H) := by
  unfold dominanceCheckArray
  have heq : (matrixRead ⟨0, 0⟩ (congruenceBoundsArray R H) :
      Fin n → Fin n → Bounds) = congruenceBounds R H := by
    funext i j
    exact read_congruenceBoundsArray R H i j
  exact congrArg (dominanceCheck (n := n)) heq

theorem dominanceCheck_sound {n : ℕ} (a : Fin n → Fin n → Bounds)
    (hcheck : dominanceCheck a = true) (A : Fin n → Fin n → ℝ)
    (hA : ∀ i j, Contains (a i j) (A i j))
    (x : Fin n → ℝ) (hx : x ≠ 0) : 0 < quad A x := by
  classical
  have hc : ∀ i, (∑ j, pairBound a i j) < (a i i).lo := by
    simpa only [dominanceCheck, decide_eq_true_eq] using hcheck
  let W : Fin n → Fin n → ℝ := fun i j => (pairBound a i j : ℝ)
  have hW (i j : Fin n) : 0 ≤ W i j := by
    dsimp [W, pairBound]
    split_ifs
    · norm_num
    · exact_mod_cast (absUpper_nonneg (a i j)).trans (le_max_left _ _)
  have hWs (i j : Fin n) : W i j = W j i := by
    by_cases hij : i = j
    · subst j; rfl
    · simp [W, pairBound, hij, Ne.symm hij, max_comm]
  have hbound (i j : Fin n) : |off A i j| ≤ W i j := by
    by_cases hij : i = j
    · subst j; simp [off, W, pairBound]
    · have h := absUpper_sound (hA i j)
      have hm : (absUpper (a i j) : ℝ) ≤
          ((max (absUpper (a i j)) (absUpper (a j i)) : ℚ) : ℝ) := by
        exact_mod_cast le_max_left (absUpper (a i j)) (absUpper (a j i))
      simpa only [off, pairBound, ite_eq_right hij, W] using h.trans hm
  have hdiag (i : Fin n) : 0 < A i i - ∑ j, W i j := by
    have hh : (∑ j, W i j) < ((a i i).lo : ℝ) := by
      dsimp only [W]
      exact_mod_cast hc i
    linarith [(hA i i).1]
  have hsome : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  obtain ⟨i, hi⟩ := hsome
  have hterm : 0 < (A i i - ∑ j, W i j) * x i ^ 2 :=
    mul_pos (hdiag i) (sq_pos_of_ne_zero hi)
  have hsum : 0 < ∑ k, (A k k - ∑ j, W k j) * x k ^ 2 :=
    hterm.trans_le (Finset.single_le_sum
      (fun k _ => mul_nonneg (hdiag k).le (sq_nonneg (x k))) (Finset.mem_univ i))
  exact hsum.trans_le (quad_lower_of_envelope A W hW hWs hbound x)

/-- Back substitution is proved by induction, so no inverse matrix needs to
be included in a certificate. -/
theorem upper_surjective : ∀ (n : ℕ) (R : Fin n → Fin n → ℝ),
    (∀ i j, j < i → R i j = 0) → (∀ i, R i i ≠ 0) →
    ∀ x : Fin n → ℝ, ∃ y, applyMatrix R y = x := by
  intro n
  induction n with
  | zero =>
      intro R hupper hdiag x
      refine ⟨x, ?_⟩
      funext i
      exact Fin.elim0 i
  | succ n ih =>
      intro R hupper hdiag x
      obtain ⟨z, hz⟩ := ih (fun i j => R i.succ j.succ)
        (fun i j h => hupper i.succ j.succ (Fin.succ_lt_succ_iff.mpr h))
        (fun i => hdiag i.succ) (fun i => x i.succ)
      let y : Fin (n+1) → ℝ := Fin.cons
        ((x 0 - ∑ j, R 0 j.succ * z j) / R 0 0) z
      refine ⟨y, ?_⟩
      funext i
      refine Fin.cases ?_ (fun k => ?_) i
      · simp only [applyMatrix, Fin.sum_univ_succ, y, Fin.cons_zero, Fin.cons_succ]
        field_simp [hdiag 0]
        ring
      · have hzero : R k.succ 0 = 0 := hupper k.succ 0 (Fin.succ_pos k)
        simp only [applyMatrix, Fin.sum_univ_succ, y, Fin.cons_zero, Fin.cons_succ,
          hzero, zero_mul, zero_add]
        exact congrFun hz k

def triangularCheck {n : ℕ} (R : Fin n → Fin n → ℚ) : Bool :=
  decide ((∀ i j, j < i → R i j = 0) ∧ (∀ i, R i i ≠ 0))

theorem congruence_positive {n : ℕ} (R : Fin n → Fin n → ℚ)
    (H : Fin n → Fin n → Bounds) (hR : triangularCheck R = true)
    (hcheck : dominanceCheck (congruenceBounds R H) = true)
    (X : Fin n → Fin n → ℝ) (hX : ∀ i j, Contains (H i j) (X i j))
    (x : Fin n → ℝ) (hx : x ≠ 0) : 0 < quad X x := by
  have hr : (∀ i j, j < i → R i j = 0) ∧ (∀ i, R i i ≠ 0) := by
    simpa only [triangularCheck, decide_eq_true_eq] using hR
  let S : Fin n → Fin n → ℝ := fun i j => (R i j : ℝ)
  obtain ⟨y, hy⟩ := upper_surjective n S
    (by intro i j hij; dsimp [S]; exact_mod_cast hr.1 i j hij)
    (by intro i; dsimp [S]; exact_mod_cast hr.2 i) x
  have hny : y ≠ 0 := by
    intro hz
    apply hx
    rw [← hy, hz]
    funext i
    simp [applyMatrix]
  have hp := dominanceCheck_sound (congruenceBounds R H) hcheck
    (congruence S X) (congruenceBounds_contains R hX) y hny
  rw [quad_congruence, hy] at hp
  exact hp

end DiskCovering.Energy.Graph.IntervalMatrixPositive
