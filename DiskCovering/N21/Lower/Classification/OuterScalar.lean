module

public import DiskCovering.N21.Lower.Classification.OuterScalarData

@[expose] public section

/-! Every B14 outer-cap scalar role has a full-domain F support. These
theorems consume actual once-counted owner arcs and the actual footprint
budget; proving that a geometric cap has that budget remains geometric.
-/

namespace DiskCovering.N21.Lower.Classification.B14Outer

open scoped BigOperators
open DiskCovering.N21.Lower.Classification.Capacity

theorem flat_F (a : ℝ) (ha : capacityDomain .single a) :
    capacity .single a ≤ (Data.flat.intercept : ℝ) := by
  have h := Capacity.ScalarPointCertificate.check_sound
    Data.flat Data.flat_checked a ha
  simpa [Data.flat] using h

theorem line_sound (j : Fin 6) :
    CapacityLine .single ((Data.line j).price : ℝ) ((Data.line j).intercept : ℝ) := by
  have h := Capacity.ScalarPointCertificate.check_sound (Data.line j) (Data.actual_checks j)
  simpa only [Data.line_single j,Bool.false_eq_true,ite_false] using h

/-- One chosen cap may contain h supporting owners; the other 6-h
owners receive a single common price for their real responsibility arcs. -/
theorem exclude_role (j : Fin 6) (a : Fin 6 → ℝ) (inside : Finset (Fin 6))
    (hcard : inside.card = Data.insideCount j)
    (ha : ∀ i, capacityDomain .single (a i))
    (houtside : (Data.outsideRequired j : ℝ) ≤
      ∑ i ∈ (Finset.univ \ inside), a i)
    (hcycle : 1 ≤ ∑ i, capacity .single (a i)) : False := by
  classical
  let outside : Finset (Fin 6) := Finset.univ \ inside
  have houtcard : outside.card = 6-Data.insideCount j := by
    dsimp only [outside]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [hcard]
  have hin :
      (∑ i ∈ inside, capacity .single (a i)) ≤
        (Data.insideCount j : ℝ)*(Data.flat.intercept : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ inside, (Data.flat.intercept : ℝ) :=
        Finset.sum_le_sum (fun i _ => flat_F (a i) (ha i))
      _ = _ := by simp [hcard]
  have hout :
      (∑ i ∈ outside, capacity .single (a i))+
        ((Data.line j).price : ℝ)*(∑ i ∈ outside, a i) ≤
        ((6-Data.insideCount j : ℕ) : ℝ)*((Data.line j).intercept : ℝ) := by
    calc
      _ = ∑ i ∈ outside,
          (capacity .single (a i)+((Data.line j).price : ℝ)*a i) := by
        rw [Finset.sum_add_distrib,Finset.mul_sum]
      _ ≤ ∑ _i ∈ outside, ((Data.line j).intercept : ℝ) :=
        Finset.sum_le_sum (fun i _ => line_sound j (a i) (ha i))
      _ = _ := by simp [houtcard]
  have hsplit :
      (∑ i ∈ inside, capacity .single (a i))+
        (∑ i ∈ outside, capacity .single (a i)) =
          ∑ i, capacity .single (a i) := by
    have h : (∑ i ∈ outside, capacity .single (a i)) =
        (∑ i, capacity .single (a i)) -
          ∑ i ∈ inside, capacity .single (a i) := by
      exact Finset.sum_sdiff_eq_sub (Finset.subset_univ _)
    linarith
  obtain ⟨_,hp,hbudget⟩ := Data.budget_checks j
  have hpR : (0 : ℝ) ≤ (Data.line j).price := by exact_mod_cast hp
  have hcost := mul_le_mul_of_nonneg_left houtside hpR
  have hb :
      (Data.insideCount j : ℝ)*(Data.flat.intercept : ℝ)+
        ((6-Data.insideCount j : ℕ) : ℝ)*((Data.line j).intercept : ℝ)-
          ((Data.line j).price : ℝ)*(Data.outsideRequired j : ℝ) < 1 := by
    exact_mod_cast hbudget
  change (Data.outsideRequired j : ℝ) ≤ ∑ i ∈ outside, a i at houtside
  change ((Data.line j).price : ℝ)*(Data.outsideRequired j : ℝ) ≤
    ((Data.line j).price : ℝ)*(∑ i ∈ outside, a i) at hcost
  linarith

theorem sin_four_gt :
    2*(upperRadius : ℝ) < Real.sin (Real.pi*(Data.C4 : ℝ)) := by
  have hs := (Capacity.ScalarPointCertificate.sin_pi_contains
    Data.C4 Data.fourSine Data.four_check).1
  have h : 2*(upperRadius : ℝ) < (Data.fourSine.lo : ℝ) := by
    norm_num [upperRadius,Data.fourSine]
  exact h.trans_le hs

theorem sin_six_gt :
    3*(upperRadius : ℝ) < Real.sin (Real.pi*(Data.C6 : ℝ)) := by
  have hs := (Capacity.ScalarPointCertificate.sin_pi_contains
    Data.C6 Data.sixSine Data.six_check).1
  have h : 3*(upperRadius : ℝ) < (Data.sixSine.lo : ℝ) := by
    norm_num [upperRadius,Data.sixSine]
  exact h.trans_le hs

theorem footprint_arithmetic :
    Data.C4+9*Data.A < 1 ∧ 2*Data.C4 < 1 ∧ Data.C4 < 1/3 ∧
    Data.C6+8*Data.A < 1 ∧ Data.C6 < 1/2 ∧ 2*Data.A < 1/2 := by
  norm_num [Data.C4,Data.C6,Data.A]

theorem cap_roles_complete (removed selected : ℕ)
    (hr : removed = 1 ∨ removed = 2) (hs : selected ≤ 2)
    (hbad : removed = 2 ∨ selected < 2) :
    ∃ j : Fin 5, Data.insideCount ⟨j.val,by omega⟩ = selected ∧
      Data.outsideRequired ⟨j.val,by omega⟩ =
        1-Data.C4-((8-(removed+2-selected) : ℕ) : ℚ)*Data.A := by
  rcases hr with rfl | rfl
  · have h : selected = 0 ∨ selected = 1 := by omega
    rcases h with rfl | rfl
    · refine ⟨0,?_,?_⟩ <;> norm_num [Data.insideCount,Data.outsideRequired,Data.A,Data.C4]
    · refine ⟨1,?_,?_⟩ <;> norm_num [Data.insideCount,Data.outsideRequired,Data.A,Data.C4]
  · interval_cases selected
    · refine ⟨2,?_,?_⟩ <;> norm_num [Data.insideCount,Data.outsideRequired,Data.A,Data.C4]
    · refine ⟨3,?_,?_⟩ <;> norm_num [Data.insideCount,Data.outsideRequired,Data.A,Data.C4]
    · refine ⟨4,?_,?_⟩ <;> norm_num [Data.insideCount,Data.outsideRequired,Data.A,Data.C4]

theorem large_fan_role : Data.insideCount 5 = 2 ∧
    Data.outsideRequired 5 = 1-Data.C6-5*Data.A := by
  norm_num [Data.insideCount,Data.outsideRequired,Data.C6,Data.A]

end DiskCovering.N21.Lower.Classification.B14Outer

