module

public import DiskCovering.N17.Lower.Classification.ActualPriceGeometry
public import DiskCovering.N17.Lower.Classification.BranchCounts

@[expose] public section

/-! B12 has five distinct guards.

The sole new repeated-pattern budget is the genuine two-edge chain G
price plus three single-edge F prices. Both prices are entries of the
original 56-entry table. The margin is
`0.35326767 + 3*0.2908621 - (1-8*0.0965) = 0.99785397 < 1`.
The other repetition patterns use origin-free whole-chain bounds.
-/

namespace DiskCovering.N17.Lower.Classification
open DiskCovering.Geometry.Basic (length length_vsub_swap)

open DiskCovering.Geometry.Basic.AngleIncrement
open DiskCovering.N17.Lower.Classification.ActualPrice ActualPriceInput.ActualPrice
open scoped BigOperators RealInnerProductSpace
open InnerProductGeometry

noncomputable section

namespace PreparedCover

variable {ρ : ℝ} (G : PreparedCover ρ)

theorem actual_price_conditions (j : Fin G.boundary.count) :
    RadialConditions .f (G.arc j) ‖pointComplex (G.centers (G.boundary.owner j))‖ := by
  let θ₀ := 2 * Real.pi * G.boundary.turns j.castSucc
  let θ₁ := 2 * Real.pi * G.boundary.turns j.succ
  have hρ : ρ ≤ (U : ℝ) := by simpa only [cast_U] using G.radius_upper.le
  apply two_circle_anchor_conditions (θ₀ := θ₀) (θ₁ := θ₁)
  · exact ⟨(G.arc_pos j).le, (G.arc_lt_cap j).le.trans (by norm_num [arcTurnCap])⟩
  · dsimp [θ₀, θ₁, arc]
    ring
  · rw [pointComplex_sub, pointComplex_norm]
    exact (G.cell_rod (G.boundary.arc_endpoints j).1).trans hρ
  · rw [pointComplex_sub, pointComplex_norm]
    exact (G.cell_rod (G.boundary.arc_endpoints j).2).trans hρ

theorem owner_gt_two_U (j : Fin G.boundary.count) :
    2 * (U : ℝ) < ‖pointComplex (G.centers (G.boundary.owner j))‖ := by
  rw [pointComplex_norm]
  have hl := G.owner_norm_lower j
  have hρ : ρ < (U : ℝ) := by simpa only [cast_U] using G.radius_upper
  have hU : 3 * (U : ℝ) < 1 := by norm_num [U]
  linarith

theorem actual_owner_arg_bound {j : Fin G.boundary.count} {x : Point}
    (hx : G.OwnerClose j x) :
    |G.ownerArg j x| < Real.arcsin
      (2 * (U : ℝ) / ‖pointComplex (G.centers (G.boundary.owner j))‖) := by
  let b := pointComplex (G.centers (G.boundary.owner j))
  let z := pointComplex x
  have hb : 2 * (U : ℝ) < ‖b‖ := G.owner_gt_two_U j
  have hρ : ρ < (U : ℝ) := by simpa only [cast_U] using G.radius_upper
  have hdist : ‖z - b‖ ≤ 2 * ρ := by
    dsimp [z, b]
    rwa [pointComplex_sub, pointComplex_norm]
  have hangle := owner_close_angle G.radius_nonneg hρ hb hdist
  have hbne : b ≠ 0 := by
    intro he
    rw [he, norm_zero] at hb
    norm_num [U] at hb
  have hzne : z ≠ 0 := by
    intro he
    rw [he, zero_sub, norm_neg] at hdist
    linarith
  rw [Complex.angle_eq_abs_arg hzne hbne] at hangle
  exact hangle

end PreparedCover

namespace LocalCycle
open DiskCovering.Geometry.Basic (length_vsub_swap)

variable {ρ : ℝ} {G : PreparedCover ρ}

theorem actual_F_price {k : ℕ} (L : LocalCycle G k) (i : Fin k)
    {p : DiskCovering.N17.Lower.Classification.DirectCertificate.Price} (hp : p ∈ DiskCovering.N17.Lower.Classification.DirectCertificate.actualPrices)
    (hkind : p.kind = .f) :
    |L.increment i| ≤ 2 * Real.pi *
      ((p.upper : ℝ) - (p.price : ℝ) * G.arc (L.support i)) := by
  let w := pointComplex (L.witness i)
  let b := pointComplex (G.centers (G.boundary.owner (L.support i)))
  have hρ : ρ < (U : ℝ) := by simpa only [cast_U] using G.radius_upper
  have hx : ‖pointComplex (L.point i) - w‖ ≤ ρ := by
    dsimp [w]
    rw [pointComplex_sub, pointComplex_norm, length_vsub_swap]
    exact L.first_rod i
  have hy : ‖pointComplex (L.point (finRotate k i)) - w‖ ≤ ρ := by
    dsimp [w]
    rw [pointComplex_sub, pointComplex_norm, length_vsub_swap]
    exact L.second_rod i
  have hw : ‖w - b‖ ≤ ρ := by
    dsimp [w, b]
    rw [pointComplex_sub, pointComplex_norm]
    exact L.owner_rod i
  have hrad := witness_increment_abs_price G.radius_nonneg hρ (G.owner_gt_two_U _) hx hy hw
  have hprice := all_actual_prices hp
    (a := G.arc (L.support i)) (r := ‖b‖)
    (by simpa only [hkind, domainEnd, arcTurnCap, Rat.cast_div, Rat.cast_ofNat]
          using And.intro (G.arc_pos _).le (G.arc_lt_cap _).le)
    (by simpa only [hkind, b] using G.actual_price_conditions (L.support i))
  rw [hkind] at hprice
  have hdiv : |L.increment i| / (2 * Real.pi) ≤
      (p.upper : ℝ) - (p.price : ℝ) * G.arc (L.support i) := by
    change |L.increment i| / (2 * Real.pi) ≤ radialValue .f ‖b‖ at hrad
    linarith
  have h := (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hdiv
  nlinarith

/-- A repeated guard is charged once for the net angle of its complete
two-edge chain. No absolute single-edge sum is replaced by this bound. -/
theorem actual_adjacent_G_price {k : ℕ} (L : LocalCycle G k) (i : Fin k)
    (hsame : L.support i = L.support (finRotate k i))
    {p : DiskCovering.N17.Lower.Classification.DirectCertificate.Price} (hp : p ∈ DiskCovering.N17.Lower.Classification.DirectCertificate.actualPrices)
    (hkind : p.kind = .g) :
    |L.increment i + L.increment (finRotate k i)| ≤ 2 * Real.pi *
      ((p.upper : ℝ) - (p.price : ℝ) * G.arc (L.support i)) := by
  let j := L.support i
  let b := pointComplex (G.centers (G.boundary.owner j))
  let β := Real.arcsin (2 * (U : ℝ) / ‖b‖)
  have hx : G.OwnerClose j (L.point i) := L.point_close i
  have hy : G.OwnerClose j (L.point (finRotate k i)) := L.next_point_close i
  have hz : G.OwnerClose j (L.point (finRotate k (finRotate k i))) := by
    dsimp [j]
    rw [hsame]
    exact L.next_point_close (finRotate k i)
  have he₀ : L.increment i =
      G.ownerArg j (L.point (finRotate k i)) - G.ownerArg j (L.point i) :=
    G.increment_owner_close hx hy
  have he₁ : L.increment (finRotate k i) =
      G.ownerArg j (L.point (finRotate k (finRotate k i))) -
        G.ownerArg j (L.point (finRotate k i)) :=
    G.increment_owner_close hy hz
  have hax : |G.ownerArg j (L.point i)| < β := G.actual_owner_arg_bound hx
  have haz : |G.ownerArg j (L.point (finRotate k (finRotate k i)))| < β :=
    G.actual_owner_arg_bound hz
  have he : L.increment i + L.increment (finRotate k i) =
      G.ownerArg j (L.point (finRotate k (finRotate k i))) - G.ownerArg j (L.point i) := by
    rw [he₀, he₁]
    ring
  have hchain : |L.increment i + L.increment (finRotate k i)| ≤ 2 * β := by
    rw [he]
    have ht := abs_sub (G.ownerArg j (L.point (finRotate k (finRotate k i))))
      (G.ownerArg j (L.point i))
    linarith
  have hprice := all_actual_prices hp (a := G.arc j) (r := ‖b‖)
    (by simpa only [hkind, domainEnd, arcTurnCap, Rat.cast_div, Rat.cast_ofNat]
          using And.intro (G.arc_pos j).le (G.arc_lt_cap j).le)
    (by simpa only [hkind, RadialConditions, b] using G.actual_price_conditions j)
  rw [hkind] at hprice
  have heβ : radialValue .g ‖b‖ = β / Real.pi := rfl
  rw [heβ] at hprice
  have hm := mul_le_mul_of_nonneg_left hprice (by positivity : 0 ≤ 2 * Real.pi)
  have heq : 2 * Real.pi * (β / Real.pi + (p.price : ℝ) * G.arc j) =
      2 * β + 2 * Real.pi * (p.price : ℝ) * G.arc j := by
    field_simp [ne_of_gt Real.pi_pos]
  rw [heq] at hm
  dsimp [j] at hm
  nlinarith

private theorem F1_original : ActualPriceInput.ActualPrice.evidence2.source ∈ DiskCovering.N17.Lower.Classification.DirectCertificate.actualPrices ∧
    ActualPriceInput.ActualPrice.evidence2.source.kind = .f ∧ ActualPriceInput.ActualPrice.evidence2.source.price = 1 ∧
    ActualPriceInput.ActualPrice.evidence2.source.upper = 2908621 / 10000000 := by
  simp [ActualPriceInput.ActualPrice.evidence2, ActualPrice.PriceEvidence.source, DiskCovering.N17.Lower.Classification.DirectCertificate.actualPrices]

private theorem G1_original : ActualPriceInput.ActualPrice.evidence21.source ∈ DiskCovering.N17.Lower.Classification.DirectCertificate.actualPrices ∧
    ActualPriceInput.ActualPrice.evidence21.source.kind = .g ∧ ActualPriceInput.ActualPrice.evidence21.source.price = 1 ∧
    ActualPriceInput.ActualPrice.evidence21.source.upper = 35326767 / 100000000 := by
  simp [ActualPriceInput.ActualPrice.evidence21, ActualPrice.PriceEvidence.source, DiskCovering.N17.Lower.Classification.DirectCertificate.actualPrices]

theorem actual_F1 {k : ℕ} (L : LocalCycle G k) (i : Fin k) :
    |L.increment i| ≤ 2 * Real.pi * (2908621 / 10000000 - G.arc (L.support i)) := by
  have h := L.actual_F_price i F1_original.1 F1_original.2.1
  rw [F1_original.2.2.1, F1_original.2.2.2] at h
  norm_num at h ⊢
  exact h

theorem actual_adjacent_G1 {k : ℕ} (L : LocalCycle G k) (i : Fin k)
    (hsame : L.support i = L.support (finRotate k i)) :
    |L.increment i + L.increment (finRotate k i)| ≤
      2 * Real.pi * (35326767 / 100000000 - G.arc (L.support i)) := by
  have h := L.actual_adjacent_G_price i hsame G1_original.1 G1_original.2.1
  rw [G1_original.2.2.1, G1_original.2.2.2] at h
  norm_num at h ⊢
  exact h

theorem five_skipped_rotation (L : LocalCycle G 5) (s : Fin 5)
    (h : L.support (DiskCovering.N17.Lower.Classification.SmallCycleRotations.five s 0) =
      L.support (DiskCovering.N17.Lower.Classification.SmallCycleRotations.five s 2)) : |L.angleSum| < 2 * Real.pi := by
  let M := L.reindex (DiskCovering.N17.Lower.Classification.SmallCycleRotations.five s) (DiskCovering.N17.Lower.Classification.SmallCycleRotations.five_commute s)
  have hm := M.five_skipped h
  rwa [L.angleSum_reindex _ _] at hm

theorem five_adjacent_capacity_B12 (L : LocalCycle G 5) (hB : G.boundary.count ≤ 12)
    (h01 : L.support 0 = L.support 1) : |L.angleSum| < 2 * Real.pi := by
  by_cases h02 : L.support 0 = L.support 2
  · exact L.five_skipped h02
  by_cases h03 : L.support 0 = L.support 3
  · apply L.five_skipped_rotation 3
    simpa [DiskCovering.N17.Lower.Classification.SmallCycleRotations.five_formula] using h03.symm
  by_cases h04 : L.support 0 = L.support 4
  · apply L.five_skipped_rotation 4
    simpa [DiskCovering.N17.Lower.Classification.SmallCycleRotations.five_formula] using h04.symm.trans h01
  by_cases h23 : L.support 2 = L.support 3
  · have hfirst : |L.increment 0 + L.increment 1| < 2 * Real.pi / 3 :=
      L.adjacent_chain_lt 0 h01
    have hsecond : |L.increment 2 + L.increment 3| < 2 * Real.pi / 3 :=
      L.adjacent_chain_lt 2 h23
    have he : L.angleSum = (L.increment 0 + L.increment 1) +
        (L.increment 2 + L.increment 3) + L.increment 4 := by
      simp [angleSum, Fin.sum_univ_succ, add_assoc]
    rw [he]
    exact sum_three_abs_lt hfirst hsecond (L.increment_abs_lt 4)
  by_cases h34 : L.support 3 = L.support 4
  · have hfirst : |L.increment 0 + L.increment 1| < 2 * Real.pi / 3 :=
      L.adjacent_chain_lt 0 h01
    have hsecond : |L.increment 3 + L.increment 4| < 2 * Real.pi / 3 :=
      L.adjacent_chain_lt 3 h34
    have he : L.angleSum = (L.increment 0 + L.increment 1) + L.increment 2 +
        (L.increment 3 + L.increment 4) := by
      simp [angleSum, Fin.sum_univ_succ, add_assoc]
    rw [he]
    exact sum_three_abs_lt hfirst (L.increment_abs_lt 2) hsecond
  by_cases h24 : L.support 2 = L.support 4
  · apply L.five_skipped_rotation 2
    simpa [DiskCovering.N17.Lower.Classification.SmallCycleRotations.five_formula] using h24
  let f : Fin 4 → Fin G.boundary.count :=
    ![L.support 0, L.support 2, L.support 3, L.support 4]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have harc := G.selected_arc_lower f hf 8 (by omega)
  have harc' : 1 - 8 * arcTurnCap ≤ G.arc (L.support 0) +
      G.arc (L.support 2) + G.arc (L.support 3) + G.arc (L.support 4) := by
    simpa [f, Fin.sum_univ_succ, add_assoc] using harc
  have hbudget := mul_le_mul_of_nonneg_left harc' (show 0 ≤ 2 * Real.pi by positivity)
  have h0 : |L.increment 0 + L.increment 1| ≤
      2 * Real.pi * (35326767 / 100000000 - G.arc (L.support 0)) :=
    L.actual_adjacent_G1 0 h01
  have h2 := L.actual_F1 2
  have h3 := L.actual_F1 3
  have h4 := L.actual_F1 4
  have he : L.angleSum = (L.increment 0 + L.increment 1) +
      L.increment 2 + L.increment 3 + L.increment 4 := by
    simp [angleSum, Fin.sum_univ_succ, add_assoc]
  have ht : |L.angleSum| ≤ |L.increment 0 + L.increment 1| +
      |L.increment 2| + |L.increment 3| + |L.increment 4| := by
    rw [he]
    calc
      _ ≤ |(L.increment 0 + L.increment 1) + L.increment 2 + L.increment 3| +
          |L.increment 4| := abs_add_le _ _
      _ ≤ (|(L.increment 0 + L.increment 1) + L.increment 2| + |L.increment 3|) +
          |L.increment 4| := by
        have hh := abs_add_le ((L.increment 0 + L.increment 1) + L.increment 2) (L.increment 3)
        linarith
      _ ≤ _ := by
        have hh := abs_add_le (L.increment 0 + L.increment 1) (L.increment 2)
        linarith
  norm_num [arcTurnCap] at hbudget
  nlinarith [Real.pi_pos]

theorem five_repeated_capacity_B12 (L : LocalCycle G 5) (hB : G.boundary.count ≤ 12)
    (h : ¬ Function.Injective L.support) : |L.angleSum| < 2 * Real.pi := by
  obtain ⟨s, hs⟩ := DiskCovering.N17.Lower.Classification.SmallCycleRotations.five_repeated L.support h
  let M := L.reindex (DiskCovering.N17.Lower.Classification.SmallCycleRotations.five s) (DiskCovering.N17.Lower.Classification.SmallCycleRotations.five_commute s)
  have hsum : M.angleSum = L.angleSum := L.angleSum_reindex _ _
  rw [← hsum]
  rcases hs with hs | hs
  · exact M.five_adjacent_capacity_B12 hB hs
  · exact M.five_skipped hs

theorem repeated_capacity_of_length_five {k : ℕ} (L : LocalCycle G k)
    (hk : k = 5) (hB : G.boundary.count ≤ 12)
    (h : ¬ Function.Injective L.support) : |L.angleSum| < 2 * Real.pi := by
  subst k
  exact L.five_repeated_capacity_B12 hB h

end LocalCycle

namespace SupportedCycle
open DiskCovering.Geometry.Basic (length)

variable {ρ : ℝ} {G : PreparedCover ρ} (S : SupportedCycle G)

/-- Every actual B12 supported Hamiltonian cycle has all five guards.
This precedes the positive-fan enumeration and so cannot assume it. -/
theorem support_injective_B12 (hB : G.boundary.count = 12) :
    Function.Injective S.support := by
  have hlen : S.cycle.length = 5 := by
    have hs := G.counts_sum
    have hi := S.length_eq_inner
    change G.boundary.count + G.innerCount = 17 at hs
    omega
  by_contra hn
  exact S.excludes_of_capacity
    (S.toLocal.repeated_capacity_of_length_five hlen hB.le hn)

end SupportedCycle
end
end DiskCovering.N17.Lower.Classification
