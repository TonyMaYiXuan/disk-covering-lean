module

public import DiskCovering.N17.Lower.Classification.SmallCycleGeometry
meta import DiskCovering.N17.Lower.Classification.SmallCycleGeometry

@[expose] public section

/-! Complete three/four/five-cycle exclusion with two coarse affine prices.

The only finite pattern step is rotation of a repeated pair in a cycle of
length four or five.  Its proof works for arbitrary support labels.  The
geometric bounds apply to whole chains within a common owner ball.
-/

namespace DiskCovering.N17.Lower.Classification

open Geometry.Basic.AngleIncrement
open scoped BigOperators

namespace SmallCycleRotations

def four (s : Fin 4) : Equiv.Perm (Fin 4) := (finRotate 4)^s.val
def five (s : Fin 5) : Equiv.Perm (Fin 5) := (finRotate 5)^s.val

theorem four_commute : ∀ s i, four s (finRotate 4 i) = finRotate 4 (four s i) := by
  native_decide

theorem five_commute : ∀ s i, five s (finRotate 5 i) = finRotate 5 (five s i) := by
  native_decide

theorem four_formula : ∀ s i, four s i =
    (⟨(i.val + s.val) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) := by
  native_decide

theorem five_formula : ∀ s i, five s i =
    (⟨(i.val + s.val) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) := by
  native_decide

theorem four_repeated {α : Type*} (f : Fin 4 → α) (hf : ¬ Function.Injective f) :
    ∃ s : Fin 4, f (four s 0) = f (four s 1) ∨ f (four s 0) = f (four s 2) := by
  classical
  by_contra hn
  push Not at hn
  have h0 : f 0 ≠ f 1 ∧ f 0 ≠ f 2 := by simpa [four_formula] using hn 0
  have h1 : f 1 ≠ f 2 ∧ f 1 ≠ f 3 := by simpa [four_formula] using hn 1
  have h2 : f 2 ≠ f 3 ∧ f 2 ≠ f 0 := by simpa [four_formula] using hn 2
  have h3 : f 3 ≠ f 0 ∧ f 3 ≠ f 1 := by simpa [four_formula] using hn 3
  apply hf
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

theorem five_repeated {α : Type*} (f : Fin 5 → α) (hf : ¬ Function.Injective f) :
    ∃ s : Fin 5, f (five s 0) = f (five s 1) ∨ f (five s 0) = f (five s 2) := by
  classical
  by_contra hn
  push Not at hn
  have h0 : f 0 ≠ f 1 ∧ f 0 ≠ f 2 := by simpa [five_formula] using hn 0
  have h1 : f 1 ≠ f 2 ∧ f 1 ≠ f 3 := by simpa [five_formula] using hn 1
  have h2 : f 2 ≠ f 3 ∧ f 2 ≠ f 4 := by simpa [five_formula] using hn 2
  have h3 : f 3 ≠ f 4 ∧ f 3 ≠ f 0 := by simpa [five_formula] using hn 3
  have h4 : f 4 ≠ f 0 ∧ f 4 ≠ f 1 := by simpa [five_formula] using hn 4
  apply hf
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

end SmallCycleRotations

noncomputable section

namespace PreparedCover

variable {ρ : ℝ} (G : PreparedCover ρ)

theorem selected_arc_lower {k : ℕ} (f : Fin k → Fin G.boundary.count)
    (hf : Function.Injective f) (M : ℕ) (hB : G.boundary.count ≤ k + M) :
    1 - (M : ℝ) * arcTurnCap ≤ ∑ i : Fin k, G.arc (f i) := by
  classical
  let selected : Finset (Fin G.boundary.count) := Finset.univ.image f
  let other : Finset (Fin G.boundary.count) := Finset.univ \ selected
  have hcard : selected.card = k := by simp [selected, Finset.card_image_of_injective _ hf]
  have hother : other.card ≤ M := by
    dsimp [other]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ selected), hcard]
    simp only [Finset.card_fin]
    omega
  have hotherR : (other.card : ℝ) ≤ M := by exact_mod_cast hother
  have hotherSum : (∑ j ∈ other, G.arc j) ≤ (M : ℝ) * arcTurnCap := by
    calc
      _ ≤ ∑ _j ∈ other, arcTurnCap := Finset.sum_le_sum (fun j _ => (G.arc_lt_cap j).le)
      _ = (other.card : ℝ) * arcTurnCap := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hotherR (by norm_num [arcTurnCap])
  have hpartition : (∑ j ∈ other, G.arc j) + (∑ j ∈ selected, G.arc j) = 1 := by
    dsimp [other]
    rw [Finset.sum_sdiff (Finset.subset_univ selected)]
    exact G.arc_sum
  have himage : (∑ j ∈ selected, G.arc j) = ∑ i : Fin k, G.arc (f i) := by
    exact Finset.sum_image hf.injOn
  linarith

end PreparedCover

namespace LocalCycle

variable {ρ : ℝ} {G : PreparedCover ρ}

theorem sum_three_abs_lt {a b c : ℝ}
    (ha : |a| < 2 * Real.pi / 3) (hb : |b| < 2 * Real.pi / 3)
    (hc : |c| < 2 * Real.pi / 3) : |a + b + c| < 2 * Real.pi := by
  have htriangle : |a + b + c| ≤ |a| + |b| + |c| := by
    have hab := abs_add_le a b
    have habc := abs_add_le (a + b) c
    linarith
  linarith

theorem adjacent_chain_lt {k : ℕ} (L : LocalCycle G k) (i : Fin k)
    (h : L.support i = L.support (finRotate k i)) :
    |L.increment i + L.increment (finRotate k i)| < 2 * Real.pi / 3 := by
  have hz : G.OwnerClose (L.support i) (L.point (finRotate k (finRotate k i))) := by
    rw [h]
    exact L.next_point_close (finRotate k i)
  exact G.owner_two_chain (L.point_close i) (L.next_point_close i) hz

theorem skipped_chain_lt {k : ℕ} (L : LocalCycle G k) (i : Fin k)
    (h : L.support i = L.support (finRotate k (finRotate k i))) :
    |L.increment i + L.increment (finRotate k i) +
      L.increment (finRotate k (finRotate k i))| < 2 * Real.pi / 3 := by
  have hy : G.OwnerClose (L.support i) (L.point (finRotate k (finRotate k i))) := by
    rw [h]
    exact L.point_close (finRotate k (finRotate k i))
  have hz : G.OwnerClose (L.support i)
      (L.point (finRotate k (finRotate k (finRotate k i)))) := by
    rw [h]
    exact L.next_point_close (finRotate k (finRotate k i))
  exact G.owner_three_chain (L.point_close i) (L.next_point_close i) hy hz

theorem common_owner_zero {k : ℕ} (L : LocalCycle G k) (j : Fin G.boundary.count)
    (h : ∀ i, G.OwnerClose j (L.point i)) : L.angleSum = 0 := by
  have hstep (i : Fin k) : L.increment i =
      G.ownerArg j (L.point (finRotate k i)) - G.ownerArg j (L.point i) :=
    G.increment_owner_close (h i) (h (finRotate k i))
  unfold angleSum
  simp_rw [hstep]
  rw [Finset.sum_sub_distrib, Equiv.sum_comp (finRotate k) (fun i => G.ownerArg j (L.point i))]
  exact sub_self _

theorem price_sum {k : ℕ} (hk : 0 < k) (L : LocalCycle G k) (p q : ℝ)
    (hprice : ∀ i, |L.increment i| < 2 * Real.pi * (q - p * G.arc (L.support i))) :
    |L.angleSum| < 2 * Real.pi *
      ((k : ℝ) * q - p * (∑ i : Fin k, G.arc (L.support i))) := by
  have hsum := Finset.sum_lt_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) =>
    (hprice i).le) ⟨⟨0, hk⟩, Finset.mem_univ _, hprice ⟨0, hk⟩⟩
  have hform : (∑ i : Fin k, 2 * Real.pi * (q - p * G.arc (L.support i))) =
      2 * Real.pi * ((k : ℝ) * q - p * (∑ i : Fin k, G.arc (L.support i))) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp
  rw [hform] at hsum
  exact (Finset.abs_sum_le_sum_abs _ _).trans_lt hsum

theorem three_capacity (L : LocalCycle G 3) : |L.angleSum| < 2 * Real.pi := by
  have he : L.angleSum = L.increment 0 + L.increment 1 + L.increment 2 := by
    simp [angleSum, Fin.sum_univ_succ, add_assoc]
  rw [he]
  exact sum_three_abs_lt (L.increment_abs_lt 0) (L.increment_abs_lt 1) (L.increment_abs_lt 2)

theorem four_adjacent (L : LocalCycle G 4) (h : L.support 0 = L.support 1) :
    |L.angleSum| < 2 * Real.pi := by
  have hchain : |L.increment 0 + L.increment 1| < 2 * Real.pi / 3 := L.adjacent_chain_lt 0 h
  have he : L.angleSum = (L.increment 0 + L.increment 1) + L.increment 2 + L.increment 3 := by
    simp [angleSum, Fin.sum_univ_succ, add_assoc]
  rw [he]
  exact sum_three_abs_lt hchain (L.increment_abs_lt 2) (L.increment_abs_lt 3)

theorem four_opposite (L : LocalCycle G 4) (h : L.support 0 = L.support 2) :
    |L.angleSum| < 2 * Real.pi := by
  have hc : ∀ i : Fin 4, G.OwnerClose (L.support 0) (L.point i) := by
    intro i
    fin_cases i
    · exact L.point_close 0
    · exact L.next_point_close 0
    · rw [h]; exact L.point_close 2
    · rw [h]; exact L.next_point_close 2
  rw [L.common_owner_zero _ hc, abs_zero]
  positivity

theorem four_repeated (L : LocalCycle G 4) (h : ¬ Function.Injective L.support) :
    |L.angleSum| < 2 * Real.pi := by
  obtain ⟨s, hs⟩ := DiskCovering.N17.Lower.Classification.SmallCycleRotations.four_repeated L.support h
  let M := L.reindex (DiskCovering.N17.Lower.Classification.SmallCycleRotations.four s) (DiskCovering.N17.Lower.Classification.SmallCycleRotations.four_commute s)
  have hsum : M.angleSum = L.angleSum := L.angleSum_reindex _ _
  rw [← hsum]
  rcases hs with hs | hs
  · exact M.four_adjacent hs
  · exact M.four_opposite hs

theorem four_distinct (L : LocalCycle G 4) (hB : G.boundary.count ≤ 12)
    (h : Function.Injective L.support) : |L.angleSum| < 2 * Real.pi := by
  have harc := G.selected_arc_lower L.support h 8 (by omega)
  have hsum := L.price_sum (by norm_num) 1 (149 / 500) (by simpa using L.unit_price)
  have hbudget := mul_le_mul_of_nonneg_left harc (show 0 ≤ 2 * Real.pi by positivity)
  norm_num [arcTurnCap] at hbudget
  norm_num at hsum
  nlinarith [Real.pi_pos]

theorem four_capacity (L : LocalCycle G 4) (hB : G.boundary.count ≤ 12) :
    |L.angleSum| < 2 * Real.pi := by
  by_cases h : Function.Injective L.support
  · exact L.four_distinct hB h
  · exact L.four_repeated h

theorem five_skipped (L : LocalCycle G 5) (h : L.support 0 = L.support 2) :
    |L.angleSum| < 2 * Real.pi := by
  have hchain : |L.increment 0 + L.increment 1 + L.increment 2| < 2 * Real.pi / 3 :=
    L.skipped_chain_lt 0 h
  have he : L.angleSum = (L.increment 0 + L.increment 1 + L.increment 2) +
      L.increment 3 + L.increment 4 := by simp [angleSum, Fin.sum_univ_succ, add_assoc]
  rw [he]
  exact sum_three_abs_lt hchain (L.increment_abs_lt 3) (L.increment_abs_lt 4)

theorem five_adjacent (L : LocalCycle G 5) (hB : G.boundary.count ≤ 11)
    (h : L.support 0 = L.support 1) : |L.angleSum| < 2 * Real.pi := by
  have hchain : |L.increment 0 + L.increment 1| < 2 * Real.pi / 3 := L.adjacent_chain_lt 0 h
  by_cases h23 : L.support 2 = L.support 3
  · have hother : |L.increment 2 + L.increment 3| < 2 * Real.pi / 3 :=
      L.adjacent_chain_lt 2 h23
    have he : L.angleSum = (L.increment 0 + L.increment 1) +
        (L.increment 2 + L.increment 3) + L.increment 4 := by
      simp [angleSum, Fin.sum_univ_succ, add_assoc]
    rw [he]
    exact sum_three_abs_lt hchain hother (L.increment_abs_lt 4)
  by_cases h34 : L.support 3 = L.support 4
  · have hother : |L.increment 3 + L.increment 4| < 2 * Real.pi / 3 :=
      L.adjacent_chain_lt 3 h34
    have he : L.angleSum = (L.increment 0 + L.increment 1) + L.increment 2 +
        (L.increment 3 + L.increment 4) := by simp [angleSum, Fin.sum_univ_succ, add_assoc]
    rw [he]
    exact sum_three_abs_lt hchain (L.increment_abs_lt 2) hother
  by_cases h24 : L.support 2 = L.support 4
  · have hother : |L.increment 2 + L.increment 3 + L.increment 4| < 2 * Real.pi / 3 :=
      L.skipped_chain_lt 2 h24
    have he : L.angleSum = (L.increment 2 + L.increment 3 + L.increment 4) +
        L.increment 0 + L.increment 1 := by simp [angleSum, Fin.sum_univ_succ]; ring
    rw [he]
    exact sum_three_abs_lt hother (L.increment_abs_lt 0) (L.increment_abs_lt 1)
  let f : Fin 3 → Fin G.boundary.count := ![L.support 2, L.support 3, L.support 4]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have harc := G.selected_arc_lower f hf 8 (by omega)
  have harc' : 1 - 8 * arcTurnCap ≤
      G.arc (L.support 2) + G.arc (L.support 3) + G.arc (L.support 4) := by
    simpa [f, Fin.sum_univ_succ, add_assoc] using harc
  have hbudget := mul_le_mul_of_nonneg_left harc' (show 0 ≤ 2 * Real.pi by positivity)
  norm_num [arcTurnCap] at hbudget
  have h2 := L.unit_price 2
  have h3 := L.unit_price 3
  have h4 := L.unit_price 4
  have he : L.angleSum = (L.increment 0 + L.increment 1) + L.increment 2 +
      L.increment 3 + L.increment 4 := by simp [angleSum, Fin.sum_univ_succ, add_assoc]
  have htriangle : |L.angleSum| ≤ |L.increment 0 + L.increment 1| +
      |L.increment 2| + |L.increment 3| + |L.increment 4| := by
    rw [he]
    calc
      _ ≤ |(L.increment 0 + L.increment 1) + L.increment 2 + L.increment 3| +
          |L.increment 4| := abs_add_le _ _
      _ ≤ (|(L.increment 0 + L.increment 1) + L.increment 2| + |L.increment 3|) +
          |L.increment 4| := by
        have h := abs_add_le ((L.increment 0 + L.increment 1) + L.increment 2)
          (L.increment 3)
        linarith
      _ ≤ _ := by
        have h := abs_add_le (L.increment 0 + L.increment 1) (L.increment 2)
        linarith
  nlinarith [Real.pi_pos]

theorem five_repeated (L : LocalCycle G 5) (hB : G.boundary.count ≤ 11)
    (h : ¬ Function.Injective L.support) : |L.angleSum| < 2 * Real.pi := by
  obtain ⟨s, hs⟩ := DiskCovering.N17.Lower.Classification.SmallCycleRotations.five_repeated L.support h
  let M := L.reindex (DiskCovering.N17.Lower.Classification.SmallCycleRotations.five s) (DiskCovering.N17.Lower.Classification.SmallCycleRotations.five_commute s)
  have hsum : M.angleSum = L.angleSum := L.angleSum_reindex _ _
  rw [← hsum]
  rcases hs with hs | hs
  · exact M.five_adjacent hB hs
  · exact M.five_skipped hs

theorem five_distinct (L : LocalCycle G 5) (hB : G.boundary.count ≤ 11)
    (h : Function.Injective L.support) : |L.angleSum| < 2 * Real.pi := by
  have harc := G.selected_arc_lower L.support h 6 (by omega)
  have hsum := L.price_sum (by norm_num) (7 / 5) (3177 / 10000) L.seven_fifths_price
  have hbudget := mul_le_mul_of_nonneg_left harc
    (show 0 ≤ 2 * Real.pi * (7 / 5) by positivity)
  norm_num [arcTurnCap] at hbudget
  norm_num at hsum
  nlinarith [Real.pi_pos]

theorem five_capacity (L : LocalCycle G 5) (hB : G.boundary.count ≤ 11) :
    |L.angleSum| < 2 * Real.pi := by
  by_cases h : Function.Injective L.support
  · exact L.five_distinct hB h
  · exact L.five_repeated hB h

theorem capacity_of_length {k : ℕ} (L : LocalCycle G k)
    (h : k = 3 ∨ (k = 4 ∧ G.boundary.count ≤ 12) ∨
      (k = 5 ∧ G.boundary.count ≤ 11)) : |L.angleSum| < 2 * Real.pi := by
  rcases h with rfl | ⟨rfl, hB⟩ | ⟨rfl, hB⟩
  · exact L.three_capacity
  · exact L.four_capacity hB
  · exact L.five_capacity hB

end LocalCycle
end
end DiskCovering.N17.Lower.Classification
