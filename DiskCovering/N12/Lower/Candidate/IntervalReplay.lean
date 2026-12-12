module

public import DiskCovering.Energy.Graph.GraphSchurElimination
public import DiskCovering.Exact.Interval.IntervalArithmetic
public import DiskCovering.N12.Lower.Residual.Kron

@[expose] public section

/-! Interval replay for the *real* Schur network, with proposed rational
states checked locally. Fixed-point rounding is confined to data generation;
the checker verifies every outward inclusion with exact rational arithmetic. -/

namespace DiskCovering.N12.Lower.Candidate
open Energy.Graph (edgeNetwork)
open scoped BigOperators
open Exact.Interval

abbrev BoundNetwork (n : ℕ) := Fin n → Fin n → Bounds

def totalBounds {n : ℕ} (B : BoundNetwork n) (p : Fin n) : Bounds :=
  ⟨∑ i, (B p i).lo, ∑ i, (B p i).hi⟩

def inverseBounds (B : Bounds) : Bounds := ⟨B.hi⁻¹,B.lo⁻¹⟩

def schurBounds {n : ℕ} (B : BoundNetwork n) (p : Fin n) : BoundNetwork n :=
  let inverse := inverseBounds (totalBounds B p)
  fun i j => if i = p ∨ j = p ∨ i = j then pointBounds 0 else
    addBounds (B i j) (mulBounds (mulBounds (B i p) (B p j)) inverse)

def intervalStepCheck {n : ℕ} (B C : BoundNetwork n) (p : Fin n) : Bool :=
  let total := totalBounds B p
  let inverse := inverseBounds total
  let proposed : BoundNetwork n := fun i j =>
    if i = p ∨ j = p ∨ i = j then pointBounds 0 else
      addBounds (B i j) (mulBounds (mulBounds (B i p) (B p j)) inverse)
  letI : DecidablePred (fun i : Fin n =>
      ∀ j : Fin n, CheckSubset (proposed i j) (C i j)) :=
    fun _ => Fintype.decidableForallFintype
  decide (0 < total.lo ∧ ∀ i j, CheckSubset (proposed i j) (C i j))

theorem totalBounds_contains {n : ℕ} (B : BoundNetwork n)
    (W : Fin n → Fin n → ℝ) (p : Fin n)
    (h : ∀ i j, Contains (B i j) (W i j)) :
    Contains (totalBounds B p) (Energy.Graph.networkTotal W p) := by
  constructor
  · change ((∑ i, (B p i).lo : ℚ) : ℝ) ≤ ∑ i, W p i
    rw [Rat.cast_sum]
    exact Finset.sum_le_sum (fun i _ => (h p i).1)
  · change (∑ i, W p i) ≤ ((∑ i, (B p i).hi : ℚ) : ℝ)
    rw [Rat.cast_sum]
    exact Finset.sum_le_sum (fun i _ => (h p i).2)

theorem intervalStepCheck_sound {n : ℕ} (B C : BoundNetwork n) (p : Fin n)
    (W : Fin n → Fin n → ℝ)
    (hcheck : intervalStepCheck B C p = true)
    (h : ∀ i j, Contains (B i j) (W i j)) :
    ∀ i j, Contains (C i j) (Energy.Graph.schurEliminate W p i j) := by
  let : DecidablePred (fun i : Fin n =>
      ∀ j : Fin n, CheckSubset (schurBounds B p i j) (C i j)) :=
    fun _ => Fintype.decidableForallFintype
  have hc : 0 < (totalBounds B p).lo ∧
      ∀ i j, CheckSubset (schurBounds B p i j) (C i j) := by
    unfold intervalStepCheck at hcheck
    exact of_decide_eq_true hcheck
  have ht := totalBounds_contains B W p h
  have hinv : Contains (inverseBounds (totalBounds B p))
      (Energy.Graph.networkTotal W p)⁻¹ :=
    Exact.Interval.inv ⟨Or.inl hc.1,le_rfl,le_rfl⟩ ht
  intro i j
  apply Exact.Interval.subset (hc.2 i j)
  by_cases hz : i = p ∨ j = p ∨ i = j
  · simpa [schurBounds, Energy.Graph.schurEliminate, hz] using
      (show Contains (pointBounds 0) (0 : ℝ) by
        simpa only [Rat.cast_zero] using pointBounds_contains 0)
  · simpa [schurBounds, Energy.Graph.schurEliminate, hz, div_eq_mul_inv] using
      addBounds_contains (h i j) (mulBounds_contains
        (mulBounds_contains (h i p) (h p j)) hinv)

def intervalChainCheck {n : ℕ} (B : BoundNetwork n) :
    List (Fin n × BoundNetwork n) → Bool
  | [] => true
  | (p,C)::rest => intervalStepCheck B C p && intervalChainCheck C rest

def finalBounds {n : ℕ} (B : BoundNetwork n) :
    List (Fin n × BoundNetwork n) → BoundNetwork n
  | [] => B
  | (_,C)::rest => finalBounds C rest

noncomputable def realReplay {n : ℕ} (W : Fin n → Fin n → ℝ) :
    List (Fin n) → Fin n → Fin n → ℝ
  | [] => W
  | p::rest => realReplay (Energy.Graph.schurEliminate W p) rest

theorem intervalChainCheck_sound {n : ℕ} (B : BoundNetwork n)
    (chain : List (Fin n × BoundNetwork n)) (W : Fin n → Fin n → ℝ)
    (hcheck : intervalChainCheck B chain = true)
    (h : ∀ i j, Contains (B i j) (W i j)) :
    ∀ i j, Contains (finalBounds B chain i j)
      (realReplay W (chain.map Prod.fst) i j) := by
  induction chain generalizing B W with
  | nil => exact h
  | cons node rest ih =>
      rcases node with ⟨p,C⟩
      have hc : intervalStepCheck B C p = true ∧ intervalChainCheck C rest = true :=
        Bool.and_eq_true_iff.mp hcheck
      exact ih C (Energy.Graph.schurEliminate W p) hc.2
        (intervalStepCheck_sound B C p W hc.1 h)

def edgeBounds {n e : ℕ} (edges : Fin e → Fin n × Fin n)
    (bounds : Fin e → Bounds) : BoundNetwork n := fun i j =>
  ⟨DiskCovering.N12.Lower.Residual.edgeNetworkQ edges (fun k => (bounds k).lo) i j,
   DiskCovering.N12.Lower.Residual.edgeNetworkQ edges (fun k => (bounds k).hi) i j⟩

private theorem edgeNetwork_mono {n e : ℕ} (edges : Fin e → Fin n × Fin n)
    (a b : Fin e → ℝ) (h : ∀ k, a k ≤ b k) :
    ∀ i j, Energy.Graph.edgeNetwork edges a i j ≤ Energy.Graph.edgeNetwork edges b i j := by
  intro i j
  unfold Energy.Graph.edgeNetwork
  apply Finset.sum_le_sum
  intro k _
  split_ifs <;> linarith [h k]

theorem edgeBounds_contains {n e : ℕ} (edges : Fin e → Fin n × Fin n)
    (bounds : Fin e → Bounds) (weights : Fin e → ℝ)
    (h : ∀ k, Contains (bounds k) (weights k)) :
    ∀ i j, Contains (edgeBounds edges bounds i j)
      (Energy.Graph.edgeNetwork edges weights i j) := by
  have hl := edgeNetwork_mono edges (fun k => ((bounds k).lo : ℝ)) weights
    (fun k => (h k).1)
  have hu := edgeNetwork_mono edges weights (fun k => ((bounds k).hi : ℝ))
    (fun k => (h k).2)
  intro i j
  constructor
  · simpa only [edgeBounds, ← DiskCovering.N12.Lower.Residual.realNetwork_edgeNetworkQ,
      DiskCovering.N12.Lower.Residual.realNetwork] using hl i j
  · simpa only [edgeBounds, ← DiskCovering.N12.Lower.Residual.realNetwork_edgeNetworkQ,
      DiskCovering.N12.Lower.Residual.realNetwork] using hu i j

end DiskCovering.N12.Lower.Candidate
