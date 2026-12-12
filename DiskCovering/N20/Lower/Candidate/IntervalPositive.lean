module

public import DiskCovering.Energy.Graph.IntervalMatrixPositive
public import Mathlib.Data.Matrix.Basic

@[expose] public section

namespace DiskCovering.N20.Lower.Candidate.IntervalPositive

open scoped BigOperators Matrix
open Exact.Interval Energy.Graph.IntervalMatrixPositive

abbrev quadratic {n : Type*} [Fintype n] (A : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  Energy.Graph.GramDomination.quad A x

def Positive {n : Type*} [Fintype n] (A : Matrix n n ℝ) : Prop :=
  ∀ x, x ≠ 0 → 0 < quadratic A x

/-- The supplied left product is checked against the interval product of
the original congruence and the root-box enclosure before use. -/
structure Certificate (n : ℕ) where
  matrixBounds : Matrix (Fin n) (Fin n) Bounds
  congruence : Matrix (Fin n) (Fin n) ℚ
  leftBounds : Matrix (Fin n) (Fin n) Bounds

def leftProduct {n : ℕ} (c : Certificate n) : Exact.Certificate.FiniteTable.FiniteMatrix Bounds n n :=
  let h := Exact.Certificate.FiniteTable.materialize c.matrixBounds
  Exact.Certificate.FiniteTable.materialize (productBounds (fun i k => pointBounds (c.congruence k i)) h.get)

def rightProduct {n : ℕ} (c : Certificate n) : Exact.Certificate.FiniteTable.FiniteMatrix Bounds n n :=
  let l := Exact.Certificate.FiniteTable.materialize c.leftBounds
  Exact.Certificate.FiniteTable.materialize (productBounds l.get (fun k j => pointBounds (c.congruence k j)))

def enclosedLeft {n : ℕ} (c : Certificate n) : Bool :=
  let left := leftProduct c
  decide (∀ i j, (c.leftBounds i j).lo ≤ (left.get i j).lo ∧
    (left.get i j).hi ≤ (c.leftBounds i j).hi)

def check {n : ℕ} (c : Certificate n) : Bool :=
  triangularCheck c.congruence && enclosedLeft c && dominanceCheck (rightProduct c).get

theorem check_sound {n : ℕ} (c : Certificate n) (A : Matrix (Fin n) (Fin n) ℝ)
    (ha : ∀ i j, Contains (c.matrixBounds i j) (A i j))
    (hc : check c = true) : Positive A := by
  obtain ⟨ht, hl, hd⟩ : triangularCheck c.congruence = true ∧ enclosedLeft c = true ∧
      dominanceCheck (rightProduct c).get = true := by
    simpa only [check, Bool.and_eq_true, and_assoc] using hc
  let S : Matrix (Fin n) (Fin n) ℝ := fun i j => (c.congruence i j : ℝ)
  have hleft (i j : Fin n) : Contains ((leftProduct c).get i j)
      (∑ k, S k i * A k j) := by
    rw [show (leftProduct c).get = _ from Exact.Certificate.FiniteTable.materialize_get _]
    rw [Exact.Certificate.FiniteTable.materialize_get c.matrixBounds]
    exact productBounds_contains (fun i k => pointBounds_contains (c.congruence k i)) ha i j
  unfold enclosedLeft at hl
  have hs := of_decide_eq_true hl
  have hr (i j : Fin n) : Contains (c.leftBounds i j) (∑ k, S k i * A k j) :=
    Exact.Interval.subset (hs i j) (hleft i j)
  have hcong (i j : Fin n) : Contains ((rightProduct c).get i j)
      (Energy.Graph.IntervalMatrixPositive.congruence S A i j) := by
    rw [show (rightProduct c).get = _ from Exact.Certificate.FiniteTable.materialize_get _]
    rw [Exact.Certificate.FiniteTable.materialize_get c.leftBounds]
    have hm := productBounds_contains hr (fun k j => pointBounds_contains (c.congruence k j)) i j
    have he : (∑ l, (∑ k, S k i * A k l) * S l j) =
        Energy.Graph.IntervalMatrixPositive.congruence S A i j := by
      simp only [Energy.Graph.IntervalMatrixPositive.congruence, Finset.sum_mul]
      exact Finset.sum_comm
    rw [← he]
    exact hm
  obtain ⟨hupper, hdiag⟩ :
      (∀ i j, j < i → c.congruence i j = 0) ∧ (∀ i, c.congruence i i ≠ 0) := by
    simpa only [triangularCheck, decide_eq_true_eq] using ht
  intro x hx
  obtain ⟨y, hy⟩ := upper_surjective n S
    (by intro i j hij; dsimp [S]; exact_mod_cast hupper i j hij)
    (by intro i; dsimp [S]; exact_mod_cast hdiag i) x
  have hy0 : y ≠ 0 := by
    intro hz
    apply hx
    rw [← hy, hz]
    funext i
    simp [applyMatrix]
  have h := dominanceCheck_sound (rightProduct c).get hd
    (Energy.Graph.IntervalMatrixPositive.congruence S A) hcong y hy0
  rw [quad_congruence S A y, hy] at h
  exact h

end DiskCovering.N20.Lower.Candidate.IntervalPositive
