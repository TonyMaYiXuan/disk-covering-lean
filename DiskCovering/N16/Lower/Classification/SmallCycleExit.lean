module

public import DiskCovering.N16.Lower.Classification.SmallCyclePriceGeometry

@[expose] public section

/-! The independent small-cycle exit consumed by the geometric reduction. -/

set_option maxHeartbeats 0

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open scoped BigOperators
open DiskCovering.N16.Lower.Classification.Model

noncomputable section

/-- Four distinct supports own all but at most seven boundary arcs. -/
theorem four_support_arc_sum (s : SmallCycleInput 4) (hB : s.B ≤ 11)
    (hinj : Function.Injective s.support) :
    1-7*(9974/100000 : ℝ) ≤ ∑ i : Fin 4, ownerArc 4 s (s.support i) := by
  classical
  let selected : Finset (Fin s.B) := Finset.univ.image s.support
  let other : Finset (Fin s.B) := Finset.univ \ selected
  have hcard : selected.card = 4 := by
    simp [selected, Finset.card_image_of_injective _ hinj]
  have hother : other.card ≤ 7 := by
    dsimp [other]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ selected), hcard]
    simp only [Finset.card_fin]
    omega
  have hotherR : (other.card : ℝ) ≤ 7 := by exact_mod_cast hother
  have hotherSum : (∑ j ∈ other, ownerArc 4 s j) ≤ 7*(9974/100000 : ℝ) := by
    calc
      _ ≤ ∑ _j ∈ other, (9974/100000 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        exact (ownerArc_bounds 4 s j).2
      _ = (other.card : ℝ)*(9974/100000 : ℝ) := by simp
      _ ≤ 7*(9974/100000 : ℝ) := by nlinarith
  have hpartition : (∑ j ∈ other, ownerArc 4 s j) +
      (∑ j ∈ selected, ownerArc 4 s j) = 1 := by
    dsimp [other]
    rw [Finset.sum_sdiff (Finset.subset_univ selected)]
    exact ownerArc_sum 4 s
  have himage : (∑ j ∈ selected, ownerArc 4 s j) =
      ∑ i : Fin 4, ownerArc 4 s (s.support i) := by
    dsimp [selected]
    exact Finset.sum_image hinj.injOn
  linarith

/-- The distinct-support quadrilateral is bounded by the total arc budget. -/
theorem fourCycle_of_distinct_support (s : SmallCycleInput 4) (hB : s.B ≤ 11)
    (hinj : Function.Injective s.support) :
    |∑ i : Fin 4, signedIncrement (s.point i) (s.point (next i))| < 2*Real.pi := by
  have hArc := four_support_arc_sum s hB hinj
  have hArcStrict : (3/10 : ℝ) < ∑ i : Fin 4, ownerArc 4 s (s.support i) := by
    linarith
  have hprices := Finset.sum_lt_sum
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) =>
      le_of_lt (smallCycle_edge_arc_price 4 s i))
    ⟨0, Finset.mem_univ _, smallCycle_edge_arc_price 4 s 0⟩
  have hsumExpr : (∑ i : Fin 4, 2*Real.pi*(13/40-ownerArc 4 s (s.support i))) =
      2*Real.pi*(4*(13/40)-(∑ i : Fin 4, ownerArc 4 s (s.support i))) := by
    have hleft : (∑ _i : Fin 4, 2*Real.pi*(13/40 : ℝ)) =
        4*(2*Real.pi*(13/40 : ℝ)) := by simp
    have hright : (∑ i : Fin 4, 2*Real.pi*ownerArc 4 s (s.support i)) =
        2*Real.pi*(∑ i : Fin 4, ownerArc 4 s (s.support i)) := by
      rw [Finset.mul_sum]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, hleft, hright]
    ring
  rw [hsumExpr] at hprices
  have hpositive := mul_pos Real.pi_pos (sub_pos.mpr hArcStrict)
  have hsum : (∑ i : Fin 4, |signedIncrement (s.point i) (s.point (next i))|) <
      2*Real.pi := by nlinarith
  exact lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) hsum

/-- Unconditional local input for the geometry exit, valid for all actual small cycles. -/
theorem smallCycleGoal : SmallCycleGoal := by
  intro k s hk
  rcases hk with hk | ⟨hk, hB⟩
  · subst k
    exact threeCycleGoal s
  · subst k
    by_cases hinj : Function.Injective s.support
    · exact fourCycle_of_distinct_support s hB hinj
    · exact fourCycle_of_repeated_support s hinj


end
end DiskCovering.N16.Lower.Classification
