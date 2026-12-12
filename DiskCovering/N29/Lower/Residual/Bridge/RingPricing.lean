module

public import DiskCovering.N29.Lower.Residual.Bridge.RingEnergy
meta import DiskCovering.N29.Lower.Residual.Bridge.RingEnergy

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring

open scoped BigOperators

attribute [local irreducible] prices

def quadraticCheck (w : Pair → ℤ) (limit : ℚ) : Bool :=
  decide (∀ u v : I, limit + 1 ≤ ∑ p : Pair, 2*(w p : ℚ)*low (mode p) (mask p u) (mask p v))

theorem quadraticCheck_sound (w : Pair → ℤ) (limit : ℚ) (ok : quadraticCheck w limit = true) :
    ∀ u v : I, limit + 1 ≤ ∑ p : Pair, 2*(w p : ℚ)*low (mode p) (mask p u) (mask p v) := by
  unfold quadraticCheck at ok
  exact of_decide_eq_true ok

private def bandSums (w : Pair → ℤ) : Vector (Vector ℤ 17) 17 :=
  let rows : Vector (Vector ℤ 17) 17 :=
    Vector.ofFn fun i => Vector.ofFn fun hi =>
      ∑ j : I, if hi < j then w (i, j) else 0
  Vector.ofFn fun lo => Vector.ofFn fun hi =>
    ∑ i : I, if i ≤ lo then (rows.get i).get hi else 0

private theorem bandSums_eq (w : Pair → ℤ) (lo hi : I) :
    ((bandSums w).get lo).get hi = ∑ p : Pair,
      if p.1 ≤ lo ∧ hi < p.2 then w p else 0 := by
  unfold bandSums
  simp only [Exact.Certificate.FiniteTable.vector_get_ofFn, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ≤ lo <;> simp [h]

private def amount (w : Pair → ℤ) (p : Pair) (c : Fin 3) : ℤ :=
  2 * w p * (prices.get (mode p)).get c

private def baseAmount (w : Pair → ℤ) (p : Pair) : ℤ := amount w p 0
private def linearAmount (w : Pair → ℤ) (p : Pair) : ℤ := amount w p 1 - amount w p 0
private def interactionAmount (w : Pair → ℤ) (p : Pair) : ℤ := amount w p 2 - 2*amount w p 1 + amount w p 0

@[noinline] private def integerBudget (w : Pair → ℤ) : Vector (Vector ℤ 17) 17 :=
  let base := ∑ p : Pair, baseAmount w p
  let single := bandSums (linearAmount w)
  let both := bandSums (interactionAmount w)
  Vector.ofFn fun u => Vector.ofFn fun v =>
    base + (single.get u).get u + (single.get v).get v + (both.get (min u v)).get (max u v)

private theorem expand (w : Pair → ℤ) (p : Pair) (u v : I) :
    amount w p (idx (mask p u) (mask p v)) =
      baseAmount w p +
      (if p.1 ≤ u ∧ u < p.2 then linearAmount w p else 0) +
      (if p.1 ≤ v ∧ v < p.2 then linearAmount w p else 0) +
      (if p.1 ≤ min u v ∧ max u v < p.2 then interactionAmount w p else 0) := by
  have borders : (p.1 ≤ min u v ∧ max u v < p.2) ↔
      (p.1 ≤ u ∧ u < p.2) ∧ (p.1 ≤ v ∧ v < p.2) := by
    rw [le_min_iff, max_lt_iff]
    tauto
  have interaction :
      (if p.1 ≤ min u v ∧ max u v < p.2 then interactionAmount w p else 0) =
        (if (p.1 ≤ u ∧ u < p.2) ∧ (p.1 ≤ v ∧ v < p.2) then interactionAmount w p else 0) := by
    by_cases h : p.1 ≤ min u v ∧ max u v < p.2
    · rw [ite_eq_left h, ite_eq_left (borders.mp h)]
    · rw [ite_eq_right h, ite_eq_right ((not_congr borders).mp h)]
  rw [interaction]
  by_cases a : p.1 ≤ u ∧ u < p.2 <;> by_cases b : p.1 ≤ v ∧ v < p.2 <;>
    simp [mask, idx, a, b, baseAmount, linearAmount, interactionAmount]; ring

private theorem integerBudget_eq (w : Pair → ℤ) (u v : I) :
    ((integerBudget w).get u).get v = ∑ p : Pair, amount w p (idx (mask p u) (mask p v)) := by
  unfold integerBudget
  simp only [Exact.Certificate.FiniteTable.vector_get_ofFn, bandSums_eq, expand, Finset.sum_add_distrib]

private theorem rationalBudget_eq (w : Pair → ℤ) (u v : I) :
    (∑ p : Pair, 2*(w p : ℚ)*low (mode p) (mask p u) (mask p v)) =
      (((integerBudget w).get u).get v : ℚ) / grid := by
  rw [integerBudget_eq, Int.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p _
  simp only [low, amount, Int.cast_mul, Int.cast_ofNat]
  ring

@[no_expose] def quadraticCheckInt (w : Pair → ℤ) (limit : ℚ) : Bool :=
  let threshold := ⌈(limit + 1) * grid⌉
  let sums := integerBudget w
  decide (∀ u v : I, threshold ≤ (sums.get u).get v)

@[csimp] theorem quadraticCheck_eq_int : @quadraticCheck = @quadraticCheckInt := by
  funext w limit
  have positive : (0 : ℚ) < grid := by norm_num [grid]
  have equivalent (u v : I) :
      (limit + 1 ≤ ∑ p : Pair, 2*(w p : ℚ)*low (mode p) (mask p u) (mask p v)) ↔
      ⌈(limit + 1) * grid⌉ ≤ ((integerBudget w).get u).get v := by
    rw [rationalBudget_eq, le_div_iff₀ positive, Int.ceil_le]
  apply Bool.eq_iff_iff.mpr
  unfold quadraticCheck quadraticCheckInt
  simp only [decide_eq_true_eq, equivalent]

end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring
