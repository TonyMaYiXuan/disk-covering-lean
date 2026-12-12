module

public import DiskCovering.N29.Lower.B15.Four.ChordData
public import DiskCovering.N29.Lower.B15.PositiveCaps

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.Four.Chord
open DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Chord (priced tree)
open Geometry.Basic (length)

open Energy.SupportCapacity.AngleIncrement Geometry.Basic.AngleIncrement Geometry.CentralPatch.DiskRayCone
open scoped BigOperators Classical

/-- With the actual owner footprint, the grouped angular prices for at most
seven shell edges and the half-angle of their closing chord total less than π. -/
theorem seven_cut_price {O : Type*} [Fintype O] (count : Fintype.card O = 15)
    (radial : O → ℝ) (domain : ∀ o, ((DiskCovering.N29.Lower.Classification.ShellPrice.q - 1 : ℚ) : ℝ) ≤ radial o ∧ radial o ≤ (DiskCovering.N29.Lower.Classification.ShellPrice.q : ℝ))
    (m : O → ℕ) (edges : ∑ o, m o ≤ 7) (footprint : Real.pi ≤ ∑ o, DiskCovering.N29.Lower.Classification.ShellPrice.beta (radial o)) :
    (∑ o, min ((m o : ℝ) * DiskCovering.N29.Lower.Classification.ShellPrice.h (radial o)) (DiskCovering.N29.Lower.Classification.ShellPrice.k (radial o))) + 139/200 < Real.pi := by
  classical
  have line (o : O) :
      min ((m o : ℝ) * DiskCovering.N29.Lower.Classification.ShellPrice.h (radial o)) (DiskCovering.N29.Lower.Classification.ShellPrice.k (radial o)) +
        (24/25 : ℝ) * DiskCovering.N29.Lower.Classification.ShellPrice.beta (radial o) ≤
      (m o : ℝ) * (3202/10000) + (24/25 : ℝ) * (2236/10000) := by
    have few := (Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)).trans edges
    have price := (tree.sound 7 (by norm_num) (m o) few (domain o) priced).2
    norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.angleCap] at price ⊢
    exact price
  have total := Finset.sum_le_sum (s := Finset.univ) (fun o _ => line o)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_univ, count, nsmul_eq_mul] at total
  have mass : (∑ o, (m o : ℝ)) ≤ 7 := by exact_mod_cast edges
  norm_num at total
  linarith only [total, mass, footprint, Real.pi_gt_d4]

/-- The actual closed cut cannot complete a turn under the seven-edge
tariff. Real owner disks bound the positive angular crossings even when
the walk backtracks; the chord has its own carrier. -/
theorem seven_cut_no_turn {O : Type*} [Fintype O] [DecidableEq O] {n : ℕ} (count : Fintype.card O = 15)
    (z : ℕ → Point) (tag : Fin n → O ⊕ Unit) (c : O ⊕ Unit → Point) (R : O ⊕ Unit → ℝ)
    (radial : O → ℝ)
    (domain : ∀ o, ((DiskCovering.N29.Lower.Classification.ShellPrice.q - 1 : ℚ) : ℝ) ≤ radial o ∧ radial o ≤ (DiskCovering.N29.Lower.Classification.ShellPrice.q : ℝ))
    (footprint : Real.pi ≤ ∑ o, DiskCovering.N29.Lower.Classification.ShellPrice.beta (radial o))
    (hR : ∀ o, 0 ≤ R o) (far : ∀ o, R o < length (c o))
    (nonzero : ∀ k ≤ n, 0 < length (z k))
    (short : ∀ k < n, signedIncrement (z k) (z (k+1)) < Real.pi)
    (rods : ∀ i : Fin n, sqDist (z i.val) (c (tag i)) ≤ (R (tag i))^2 ∧
      sqDist (z (i.val+1)) (c (tag i)) ≤ (R (tag i))^2)
    (edges : ∑ o : O, (Finset.univ.filter (fun i => tag i = Sum.inl o)).card ≤ 7)
    (edgePrice : ∀ (i : Fin n) (o : O), tag i = Sum.inl o →
      max (signedIncrement (z i.val) (z (i.val+1))) 0 / 2 ≤ DiskCovering.N29.Lower.Classification.ShellPrice.h (radial o))
    (conePrice : ∀ o : O, Real.pi * width (c (.inl o)) (R (.inl o)) ≤ DiskCovering.N29.Lower.Classification.ShellPrice.k (radial o))
    (chordPrice : (∑ i ∈ Finset.univ.filter (fun i => tag i = Sum.inr ()),
      max (signedIncrement (z i.val) (z (i.val+1))) 0 / 2) ≤ 139/200) :
    (∑ k ∈ Finset.range n, signedIncrement (z k) (z (k+1))) < 2 * Real.pi := by
  by_contra! full
  let increments (i : Fin n) := max (signedIncrement (z i.val) (z (i.val+1))) 0
  let assigned (o : O ⊕ Unit) :=
    @Finset.filter (Fin n) (fun i => tag i = o) (fun i => Classical.propDecidable (tag i = o)) Finset.univ
  let pay (o : O ⊕ Unit) := ∑ i ∈ assigned o, increments i / (2 * Real.pi)
  let m (o : O) := (assigned (.inl o)).card
  have same (o : O ⊕ Unit) :
      assigned o = Finset.univ.filter (fun i => tag i = o) := by
    ext i
    simp only [assigned, Finset.mem_filter]
  have selected (o : O ⊕ Unit) {i : Fin n} (hi : i ∈ assigned o) : tag i = o := by
    rw [same] at hi
    exact (Finset.mem_filter.mp hi).2
  have edgeCount : ∑ o, m o ≤ 7 := by simpa only [m, same] using edges
  have chordBound : ∑ i ∈ assigned (.inr ()), increments i / 2 ≤ 139/200 := by
    simpa only [same, increments] using chordPrice
  have winding : 1 ≤ ∑ o, min (pay o) (width (c o) (R o)) :=
    DiskCovering.N29.Lower.B15.Classification.FifteenPositiveCaps.grouped z tag c R hR far nonzero full short rods
  have budget := mul_le_mul_of_nonneg_left winding Real.pi_pos.le
  have unique (f : Unit → ℝ) : (∑ u, f u) = f () := Fintype.sum_unique f
  rw [mul_one, Finset.mul_sum, Fintype.sum_sum_type, unique] at budget
  have physical (o : O ⊕ Unit) :
      Real.pi * pay o = ∑ i ∈ assigned o, increments i / 2 := by
    dsimp only [pay]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [Real.pi_ne_zero]
  have owner (o : O) :
      Real.pi * min (pay (.inl o)) (width (c (.inl o)) (R (.inl o))) ≤
        min ((m o : ℝ) * DiskCovering.N29.Lower.Classification.ShellPrice.h (radial o)) (DiskCovering.N29.Lower.Classification.ShellPrice.k (radial o)) := by
    rw [mul_min_of_nonneg _ _ Real.pi_pos.le, physical]
    apply min_le_min _ (conePrice o)
    calc
      _ ≤ ∑ _i ∈ assigned (.inl o), DiskCovering.N29.Lower.Classification.ShellPrice.h (radial o) :=
        Finset.sum_le_sum (fun i hi => edgePrice i o (selected _ hi))
      _ = _ := by simp [m, nsmul_eq_mul]
  have chord : Real.pi * min (pay (.inr ())) (width (c (.inr ())) (R (.inr ()))) ≤ 139/200 :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) Real.pi_pos.le).trans
      ((physical (.inr ())).trans_le chordBound)
  have positive := add_le_add (Finset.sum_le_sum (s := Finset.univ) (fun o _ => owner o)) chord
  exact (not_lt_of_ge (budget.trans positive)) (seven_cut_price count radial domain m edgeCount footprint)

end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.Four.Chord
