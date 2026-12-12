module

public import DiskCovering.N21.Lower.Classification.B13OuterScalarData

@[expose] public section

namespace DiskCovering.N21.Lower.Classification.B13Outer

open scoped BigOperators
open DiskCovering.N21.Lower.Classification.Capacity

def kind (r i : Fin 6) : CapacityKind := if i=r then .repeated else .single

theorem role_line (S : Finset (Fin 6)) (r i : Fin 6) :
    CapacityLine (kind r i) (Data.rolePrice S i : ℝ)
      (Data.roleIntercept S r i : ℝ) := by
  have h := Capacity.ScalarPointCertificate.check_sound
    (Data.chosen (decide (i ∈ S)) (decide (i=r)))
    (Data.chosen_check (decide (i ∈ S)) (decide (i=r)))
  simpa [Data.chosen_kind,Data.chosen_price,Data.roleIntercept,kind] using h

/-- All five K6 ear roles, including a repeated owner on either side of
the cap, are handled by one once-counted two-price argument. -/
theorem exclude_K6_cap (a : Fin 6 → ℝ) (r : Fin 6) (S : Finset (Fin 6))
    (hS : S.card ≤ 2) (ha : ∀ i, capacityDomain (kind r i) (a i))
    (hwhole : 1-7*(Data.A : ℝ) ≤ ∑ i, a i)
    (houtside : 1-(Data.C4 : ℝ)-((4+S.card : ℕ) : ℝ)*(Data.A : ℝ) ≤
      ∑ i ∈ (Finset.univ \ S), a i)
    (hcover : 1 ≤ ∑ i, capacity (kind r i) (a i)) : False := by
  classical
  have hline (i : Fin 6) := role_line S r i (a i) (ha i)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hline i)
  have hpEq (i : Fin 6) :
      (Data.rolePrice S i : ℝ)*a i =
        (Data.p : ℝ)*a i + (Data.q : ℝ)*(if i ∈ S then 0 else a i) := by
    by_cases hi : i ∈ S <;> simp [Data.rolePrice,hi]; ring
  have houtEq :
      (∑ i ∈ (Finset.univ \ S), a i) =
        ∑ i, if i ∈ S then 0 else a i := by
    have hfilter : Finset.univ \ S = (Finset.univ.filter fun i => i ∉ S) := by
      ext i
      simp
    rw [hfilter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ S <;> simp [hi]
  have hpriceEq :
      (∑ i, (Data.rolePrice S i : ℝ)*a i) =
        (Data.p : ℝ)*(∑ i, a i)+
          (Data.q : ℝ)*(∑ i ∈ (Finset.univ \ S), a i) := by
    simp_rw [hpEq]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← houtEq]
  rw [Finset.sum_add_distrib,hpriceEq] at hsum
  have hp : (0 : ℝ) ≤ Data.p := by norm_num [Data.p]
  have hq : (0 : ℝ) ≤ Data.q := by norm_num [Data.q]
  have hwhole' := mul_le_mul_of_nonneg_left hwhole hp
  have houtside' := mul_le_mul_of_nonneg_left houtside hq
  have hb :
      (∑ i, (Data.roleIntercept S r i : ℝ)) -
        (Data.p : ℝ)*(1-7*(Data.A : ℝ))-
        (Data.q : ℝ)*(1-(Data.C4 : ℝ)-((4+S.card : ℕ) : ℝ)*(Data.A : ℝ)) < 1 := by
    exact_mod_cast Data.all_role_budgets S r hS
  linarith

theorem exclude_K7_no_endpoint (a : Fin 7 → ℝ)
    (ha : ∀ i, capacityDomain .single (a i))
    (hsum : 1-(Data.C4 : ℝ)-3*(Data.A : ℝ) ≤ ∑ i, a i)
    (hcover : 1 ≤ ∑ i, capacity .single (a i)) : False := by
  have hline : CapacityLine .single (Data.h0.price : ℝ) (Data.h0.intercept : ℝ) :=
    Capacity.ScalarPointCertificate.check_sound Data.h0 Data.h0_checked
  have hp : (0 : ℝ) ≤ Data.h0.price := by norm_num [Data.h0]
  have hb : (7 : ℝ)*(Data.h0.intercept : ℝ)-
      (Data.h0.price : ℝ)*(1-(Data.C4 : ℝ)-3*(Data.A : ℝ)) < 1 := by
    exact_mod_cast Data.h0_budget
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hline (a i) (ha i))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  norm_num at hs
  have hc := mul_le_mul_of_nonneg_left hsum hp
  linarith only [hs, hc, hcover, hb]

end DiskCovering.N21.Lower.Classification.B13Outer

