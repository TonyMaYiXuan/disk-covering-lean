module

public import DiskCovering.N19.Lower.Classification.Model

@[expose] public section

/-!
The strict total budget is a consequence of the actual owner multiplicities,
the full boundary-arc sum, the fixed tangent, the G loss and joint capacity.
It is independent of polygon filling and repeated-owner continuity.

The extra payment is bounded by (multiplicity - 1)/14 for each used owner.
Summing fibers therefore gives exactly (k - K)/14; no additional count of
repeated owners or duplicated responsibility variables is introduced.
-/

namespace DiskCovering.N19.Lower.Energy.Scalar.StrictBudget

open Classification.Model
open scoped BigOperators
noncomputable section

theorem arc_mem {ρ : ℝ} (raw : RawCircle ρ) (i : Fin raw.B) :
    raw.arc i ∈ Set.Icc 0 A := by
  have hstep : (⟨i.val, by omega⟩ : Fin (raw.B + 1)) <
      ⟨i.val + 1, by omega⟩ := by
    change i.val < i.val + 1
    omega
  have hangle := raw.angles_strictMono hstep
  refine ⟨?_, (raw.responsibility_lt i).le⟩
  change 0 ≤ (rightAngle raw.angles i - leftAngle raw.angles i) / (2 * Real.pi)
  apply div_nonneg _ (by positivity)
  exact sub_nonneg.mpr hangle.le

/-- All omitted arcs are strictly shorter than A and at least one owner is
omitted.  This is the source of the strict inequality in the final budget. -/
theorem selected_arc_strict {ρ : ℝ} (raw : RawCircle ρ)
    (s : Finset (Fin raw.B)) (hsmall : s.card < raw.B) :
    1 - ((raw.B : ℝ) - (s.card : ℝ)) * A < ∑ i ∈ s, raw.arc i := by
  classical
  let rest : Finset (Fin raw.B) := Finset.univ \ s
  have hdis : Disjoint s rest := by
    apply Finset.disjoint_left.mpr
    intro i hi hr
    exact (Finset.mem_sdiff.mp hr).2 hi
  have htotal : s ∪ rest = Finset.univ := by
    ext i
    simp only [rest, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  have hcardNat : s.card + rest.card = raw.B := by
    have h := Finset.card_union_of_disjoint hdis
    rw [htotal, Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  have hcard : (s.card : ℝ) + (rest.card : ℝ) = (raw.B : ℝ) := by
    exact_mod_cast hcardNat
  have hnonempty : rest.Nonempty := Finset.card_pos.mp (by omega)
  have hsplit : 1 = (∑ i ∈ s, raw.arc i) + (∑ i ∈ rest, raw.arc i) := by
    have h := Finset.sum_union hdis (f := raw.arc)
    rw [htotal] at h
    change (∑ i : Fin raw.B, responsibility raw.angles i) = _ at h
    rw [raw.responsibility_sum] at h
    exact h
  have hrest : (∑ i ∈ rest, raw.arc i) < (rest.card : ℝ) * A := by
    calc
      _ < ∑ _i ∈ rest, A := Finset.sum_lt_sum_of_nonempty hnonempty
        (fun i _ => raw.responsibility_lt i)
      _ = _ := by simp
  have hremaining : (raw.B : ℝ) - (s.card : ℝ) = rest.card := by linarith
  rw [hremaining]
  linarith

theorem strict_budget
    (hF : ∀ a ∈ Set.Icc 0 A, F a ≤ 5 / 12 - 3 * A / 2 - 3 * a / 2)
    (hG : ∀ a ∈ Set.Icc 0 A, G a < F a + 1 / 14)
    (hcapacity : ∀ {ρ : ℝ} (raw : RawCircle ρ),
      1 ≤ ∑ i : Fin raw.B,
        if raw.supportMultiplicity i = 0 then 0
        else if raw.supportMultiplicity i = 1 then F (raw.arc i) else G (raw.arc i))
    {ρ : ℝ} (raw : RawCircle ρ) : 1 < U raw.B raw.k raw.supportCount := by
  classical
  let s : Finset (Fin raw.B) := Finset.univ.image raw.supportOwner
  let cap : Fin raw.B → ℝ := fun i =>
    if raw.supportMultiplicity i = 0 then 0
    else if raw.supportMultiplicity i = 1 then F (raw.arc i) else G (raw.arc i)
  have hKle : s.card ≤ raw.k := by
    simpa [s] using (Finset.card_image_le
      (f := raw.supportOwner) (s := (Finset.univ : Finset (Fin raw.k))))
  have hsmall : s.card < raw.B := by
    have := raw.cycle_le
    have := raw.site_budget
    have := raw.boundary_min
    omega
  have hpositive (i : Fin raw.B) (hi : i ∈ s) : 0 < raw.supportMultiplicity i := by
    obtain ⟨j, _hj, hji⟩ := Finset.mem_image.mp hi
    apply Finset.card_pos.mpr
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩⟩
  have hzero (i : Fin raw.B) (hi : i ∉ s) : raw.supportMultiplicity i = 0 := by
    unfold Classification.Model.RawCircle.supportMultiplicity
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    exact hi (Finset.mem_image.mpr
      ⟨j, Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
  have hsumNat : (∑ i ∈ s, raw.supportMultiplicity i) = raw.k := by
    have h := Finset.card_eq_sum_card_image raw.supportOwner
      (Finset.univ : Finset (Fin raw.k))
    simpa only [Finset.card_univ, Fintype.card_fin, s,
      Classification.Model.RawCircle.supportMultiplicity] using h.symm
  have hsum : (∑ i ∈ s, (raw.supportMultiplicity i : ℝ)) = (raw.k : ℝ) := by
    exact_mod_cast hsumNat
  have hcapsum : (∑ i, cap i) = ∑ i ∈ s, cap i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ s)
    intro i _hi hnot
    simp [cap, hzero i hnot]
  have hterm (i : Fin raw.B) (hi : i ∈ s) :
      cap i ≤ 5 / 12 - 3 * A / 2 - 3 * raw.arc i / 2 +
        ((raw.supportMultiplicity i : ℝ) - 1) / 14 := by
    have hpos := hpositive i hi
    have hm0 : raw.supportMultiplicity i ≠ 0 := ne_of_gt hpos
    have hfi := hF (raw.arc i) (arc_mem raw i)
    by_cases hm1 : raw.supportMultiplicity i = 1
    · simpa [cap, hm1] using hfi
    · have hm : 2 ≤ raw.supportMultiplicity i := by omega
      have hmR : (2 : ℝ) ≤ (raw.supportMultiplicity i : ℝ) := by exact_mod_cast hm
      have hgi := hG (raw.arc i) (arc_mem raw i)
      simp only [cap, ite_eq_right hm0, ite_eq_right hm1]
      nlinarith
  have hsumCap := Finset.sum_le_sum hterm
  have hformula : (∑ i ∈ s,
      (5 / 12 - 3 * A / 2 - 3 * raw.arc i / 2 +
        ((raw.supportMultiplicity i : ℝ) - 1) / 14)) =
      (s.card : ℝ) * (5 / 12 - 3 * A / 2) -
        (3 / 2) * (∑ i ∈ s, raw.arc i) + ((raw.k : ℝ) - s.card) / 14 := by
    calc
      _ = ∑ i ∈ s, ((5 / 12 - 3 * A / 2 - 1 / 14) +
          (1 / 14) * (raw.supportMultiplicity i : ℝ) - (3 / 2) * raw.arc i) := by
        apply Finset.sum_congr rfl
        intro i _hi
        ring
      _ = (s.card : ℝ) * (5 / 12 - 3 * A / 2 - 1 / 14) +
          (1 / 14) * (raw.k : ℝ) - (3 / 2) * (∑ i ∈ s, raw.arc i) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, hsum, Finset.sum_const, nsmul_eq_mul]
        ring
      _ = _ := by ring
  rw [hformula] at hsumCap
  have hresource := selected_arc_strict raw s hsmall
  have hcap : 1 ≤ ∑ i ∈ s, cap i := by
    rw [← hcapsum]
    exact hcapacity raw
  change 1 < U raw.B raw.k s.card
  unfold U
  nlinarith

end
end DiskCovering.N19.Lower.Energy.Scalar.StrictBudget
