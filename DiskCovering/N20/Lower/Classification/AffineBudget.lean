module

public import DiskCovering.N20.Lower.Classification.CapacityPoints

@[expose] public section

/-!
Finite consumers for globally proved affine capacity bounds.  They replace
the Jensen step without assuming concavity.  All sums use a single set of
physical owner labels and therefore charge each responsibility at most once.
-/

namespace DiskCovering.N20.Lower.Classification.AffineBudget

open scoped BigOperators

theorem selected_responsibility {B : ℕ} (a : Fin B → ℝ) (S : Finset (Fin B))
    {A : ℝ} (ha : ∀ i, a i ≤ A) (hsum : ∑ i, a i = 1) :
    1-((B-S.card : ℕ) : ℝ)*A ≤ ∑ i ∈ S, a i := by
  classical
  have hrest : (∑ i ∈ Finset.univ \ S, a i) ≤ ((B-S.card : ℕ) : ℝ)*A := by
    calc
      _ ≤ ∑ _i ∈ Finset.univ \ S, A := Finset.sum_le_sum (fun i _ => ha i)
      _ = ((B-S.card : ℕ) : ℝ)*A := by
        simp [Finset.card_sdiff_of_subset (Finset.subset_univ S),nsmul_eq_mul]
  have hsplit : (∑ i ∈ Finset.univ \ S, a i) =
      (∑ i, a i)-(∑ i ∈ S, a i) :=
    Finset.sum_sdiff_eq_sub (Finset.subset_univ S)
  rw [hsum] at hsplit
  linarith

theorem affine_sum {ι : Type*} (S : Finset ι) (a : ι → ℝ) (f : ℝ → ℝ)
    {price intercept L : ℝ} (hp : 0 ≤ price)
    (hline : ∀ i ∈ S, f (a i)+price*a i ≤ intercept)
    (hresponsibility : L ≤ ∑ i ∈ S, a i) :
    (∑ i ∈ S, f (a i)) ≤ (S.card : ℝ)*intercept-price*L := by
  have hs := Finset.sum_le_sum hline
  have he : (∑ i ∈ S, (f (a i)+price*a i)) =
      (∑ i ∈ S, f (a i))+price*(∑ i ∈ S, a i) := by
    rw [Finset.sum_add_distrib,Finset.mul_sum]
  have hr := mul_le_mul_of_nonneg_left hresponsibility hp
  rw [he] at hs
  simp only [Finset.sum_const,nsmul_eq_mul] at hs
  linarith

theorem excludes_repeat_budget {B k : ℕ} (a : Fin B → ℝ) (S : Finset (Fin B))
    {price intercept : ℝ} (hp : 0 ≤ price)
    (hline : ∀ i ∈ S, DiskCovering.N20.Lower.Classification.CapacityPoints.F radiusUpper (a i)+price*a i ≤ intercept)
    (ha : ∀ i, a i ≤ arcUpper) (hsum : ∑ i, a i = 1)
    (hcapacity : 1 ≤ (∑ i ∈ S, DiskCovering.N20.Lower.Classification.CapacityPoints.F radiusUpper (a i))+
      ((k-S.card : ℕ) : ℝ)/15)
    (hstrict : (S.card : ℝ)*intercept-
      price*(1-((B-S.card : ℕ) : ℝ)*arcUpper)+((k-S.card : ℕ) : ℝ)/15 < 1) :
    False := by
  have h := affine_sum S a (DiskCovering.N20.Lower.Classification.CapacityPoints.F radiusUpper) hp hline
    (selected_responsibility a S ha hsum)
  linarith

/-- Two incident edges use the same origin disk and the same price.  All
other edges use F.  The two incident indices must be distinct. -/
theorem joint_origin_sum {k : ℕ} (a : Fin k → ℝ) (F J : ℝ → ℝ)
    (u v : Fin k) (huv : u ≠ v) {price bF bJ L : ℝ} (hp : 0 ≤ price)
    (hF : ∀ i, i ≠ u → i ≠ v → F (a i)+price*a i ≤ bF)
    (hJ : J (a u)+price*a u ≤ bJ ∧ J (a v)+price*a v ≤ bJ)
    (hresponsibility : L ≤ ∑ i, a i) :
    (∑ i, if i=u ∨ i=v then J (a i) else F (a i)) ≤
      ((k : ℝ)-2)*bF+2*bJ-price*L := by
  classical
  let b : Fin k → ℝ := fun i => if i=u ∨ i=v then bJ else bF
  have hrow (i : Fin k) :
      (if i=u ∨ i=v then J (a i) else F (a i))+price*a i ≤ b i := by
    by_cases hiu : i=u
    · subst i
      simpa [b] using hJ.1
    by_cases hiv : i=v
    · subst i
      simpa [b] using hJ.2
    · simpa [b,hiu,hiv] using hF i hiu hiv
  have hb (i : Fin k) : b i = bF+
      (if i=u then bJ-bF else 0)+(if i=v then bJ-bF else 0) := by
    by_cases hiu : i=u
    · subst i
      simp [b,huv]
    by_cases hiv : i=v
    · subst i
      simp [b,huv.symm]
    · simp [b,hiu,hiv]
  have hbsum : (∑ i, b i) = ((k : ℝ)-2)*bF+2*bJ := by
    simp_rw [hb]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
    simp
    ring
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) => hrow i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,hbsum] at hsum
  have hr := mul_le_mul_of_nonneg_left hresponsibility hp
  linarith

theorem excludes_origin_budget {k : ℕ} (a : Fin k → ℝ) (F J : ℝ → ℝ)
    (u v : Fin k) (huv : u ≠ v) {price bF bJ L : ℝ} (hp : 0 ≤ price)
    (hF : ∀ i, i ≠ u → i ≠ v → F (a i)+price*a i ≤ bF)
    (hJ : J (a u)+price*a u ≤ bJ ∧ J (a v)+price*a v ≤ bJ)
    (hresponsibility : L ≤ ∑ i, a i)
    (hcapacity : 1 ≤ ∑ i, if i=u ∨ i=v then J (a i) else F (a i))
    (hstrict : ((k : ℝ)-2)*bF+2*bJ-price*L < 1) : False := by
  have h := joint_origin_sum a F J u v huv hp hF hJ hresponsibility
  linarith

end DiskCovering.N20.Lower.Classification.AffineBudget
