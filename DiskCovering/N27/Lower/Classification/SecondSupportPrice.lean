module

public import DiskCovering.N27.Lower.Classification.PhysicalPriceCover
meta import DiskCovering.N27.Lower.Classification.PhysicalPriceCover

@[expose] public section


/-! The second supporting-price line uses the SAME accepted 512 closed
radial cells and the SAME actual owner charge. No new inverse-trigonometric
estimate and no smaller radial domain are introduced. -/
namespace DiskCovering.N27.Lower.Classification.SupportPrices
open DiskCovering.N27.Root (upperRadius)

open DiskCovering.N27.Lower.Classification.SupportPriceData

def HalfPriceBounds : Prop := ∀ i : Fin 512,
  (angles i).single + (1/2)*(angles i).beta < (121/250 : ℚ) ∧
  (angles i).multiple + (1/2)*(angles i).beta < (17/25 : ℚ)

opaque HalfPriceBounds.decision : Decidable HalfPriceBounds := by
  unfold HalfPriceBounds
  infer_instance

def halfPriceCheck : Bool := @decide HalfPriceBounds HalfPriceBounds.decision

set_option maxHeartbeats 0 in
theorem halfPrice_checked : halfPriceCheck = true := by native_decide

private theorem halfPrice_decided : HalfPriceBounds :=
  @of_decide_eq_true HalfPriceBounds HalfPriceBounds.decision halfPrice_checked

theorem halfPrice_valid (i : Fin 512) :
    (angles i).single + (1/2)*(angles i).beta < (121/250 : ℚ) ∧
    (angles i).multiple + (1/2)*(angles i).beta < (17/25 : ℚ) := by
  exact halfPrice_decided i

noncomputable section

theorem single_half_price {d : ℝ} (hd : d ∈ Set.Icc (1-upperRadius) 1) :
    singleCapacity d + (1/2)*footprint d < 121/250 := by
  obtain ⟨i,hi⟩ := exists_cell hd
  obtain ⟨hs,_hm,hb⟩ := cell_enclosures hi
  have hp := (halfPrice_valid i).1
  have hpr : ((angles i).single : ℝ)+(1/2)*((angles i).beta : ℝ) < 121/250 := by
    have hcast : (((angles i).single+(1/2)*(angles i).beta : ℚ) : ℝ) <
        ((121/250 : ℚ) : ℝ) := Rat.cast_lt.mpr hp
    push_cast at hcast
    norm_num at hcast
    exact hcast
  linarith

theorem multiple_half_price {d : ℝ} (hd : d ∈ Set.Icc (1-upperRadius) 1) :
    multipleCapacity d + (1/2)*footprint d < 17/25 := by
  obtain ⟨i,hi⟩ := exists_cell hd
  obtain ⟨_hs,hm,hb⟩ := cell_enclosures hi
  have hp := (halfPrice_valid i).2
  have hpr : ((angles i).multiple : ℝ)+(1/2)*((angles i).beta : ℝ) < 17/25 := by
    have hcast : (((angles i).multiple+(1/2)*(angles i).beta : ℚ) : ℝ) <
        ((17/25 : ℚ) : ℝ) := Rat.cast_lt.mpr hp
    push_cast at hcast
    norm_num at hcast
    exact hcast
  linarith

end
end DiskCovering.N27.Lower.Classification.SupportPrices

namespace DiskCovering.N27.Lower.Classification.SupportAccounting

open scoped BigOperators
noncomputable section

/-- The same once-per-physical-owner calculation for a nonnegative price.
Repeated supports are charged once even when their shell occurrences are
separated; the cyclic-order theorem is not an assumption here. -/
theorem paid_bound_parameterized {k b : ℕ} (owner : Fin k → Fin b)
    (charge beta : Fin b → ℝ) (p f g alpha : ℝ) (hp : 0 ≤ p)
    (hcentral : Real.pi ≤ ∑ o ∈ used owner, charge o)
    (houter : Real.pi ≤ ∑ o : Fin b, beta o)
    (hcap : ∀ o, beta o ≤ alpha)
    (hsingle : ∀ o ∈ used owner, multiplicity owner o = 1 →
      charge o + p*beta o < f)
    (hmultiple : ∀ o ∈ used owner, 2 ≤ multiplicity owner o →
      charge o + p*beta o < g) :
    (1+p)*Real.pi <
      (((used owner).card : ℝ)-(repeated owner).card)*f+
        (repeated owner).card*g+p*((b : ℝ)-(used owner).card)*alpha := by
  classical
  have hused : (used owner).Nonempty := by
    by_contra hn
    have he : used owner = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    rw [he,Finset.sum_empty] at hcentral
    linarith [Real.pi_pos]
  have hlocal (o : Fin b) (ho : o ∈ used owner) :
      charge o+p*beta o < f+(if 2 ≤ multiplicity owner o then g-f else 0) := by
    by_cases hm : 2 ≤ multiplicity owner o
    · rw [ite_eq_left hm]
      linarith [hmultiple o ho hm]
    · rw [ite_eq_right hm,add_zero]
      exact hsingle o ho (by have := multiplicity_pos owner ho; omega)
  have hlt : (∑ o ∈ used owner, (charge o+p*beta o)) <
      ∑ o ∈ used owner, (f+if 2 ≤ multiplicity owner o then g-f else 0) := by
    apply Finset.sum_lt_sum
    · intro o ho
      exact (hlocal o ho).le
    · obtain ⟨o,ho⟩ := hused
      exact ⟨o,ho,hlocal o ho⟩
  have hrepeat : (∑ o ∈ used owner,
      if 2 ≤ multiplicity owner o then g-f else 0) =
      ((repeated owner).card : ℝ)*(g-f) := by
    rw [← Finset.sum_filter]
    simp [repeated]; ring
  have hright : (∑ o ∈ used owner,
      (f+if 2 ≤ multiplicity owner o then g-f else 0)) =
      ((used owner).card : ℝ)*f+((repeated owner).card : ℝ)*(g-f) := by
    rw [Finset.sum_add_distrib,hrepeat]
    simp
  have hleft : (∑ o ∈ used owner, (charge o+p*beta o)) =
      (∑ o ∈ used owner, charge o)+p*(∑ o ∈ used owner, beta o) := by
    rw [Finset.sum_add_distrib,Finset.mul_sum]
  rw [hright,hleft] at hlt
  have hout : (∑ o ∈ (Finset.univ\used owner), beta o) ≤
      (((Finset.univ\used owner).card : ℕ) : ℝ)*alpha := by
    calc
      _ ≤ ∑ _o ∈ (Finset.univ\used owner), alpha :=
        Finset.sum_le_sum (fun o _ => hcap o)
      _ = _ := by simp
  have hsplit : (∑ o ∈ (Finset.univ\used owner), beta o) =
      (∑ o : Fin b, beta o)-∑ o ∈ used owner, beta o :=
    Finset.sum_sdiff_eq_sub (Finset.subset_univ _)
  have hcard : (Finset.univ\used owner).card+(used owner).card = b := by
    simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (used owner))
  have hcardR : (((Finset.univ\used owner).card : ℕ) : ℝ)+
      ((used owner).card : ℝ) = b := by exact_mod_cast hcard
  rw [hsplit] at hout
  have hcardR' : (((Finset.univ\used owner).card : ℕ) : ℝ) =
      (b : ℝ)-(used owner).card := by linarith only [hcardR]
  rw [hcardR'] at hout
  have hpaidOutside := mul_le_mul_of_nonneg_left hout hp
  have hpaidOuter := mul_le_mul_of_nonneg_left houter hp
  nlinarith

end
end DiskCovering.N27.Lower.Classification.SupportAccounting

namespace DiskCovering.N27.Lower.Classification.ActualCompetitor

open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N27.Lower.Classification.SupportAccounting
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R) (D : Data C.centers C.block)

theorem actual_half_paid_bound :
    (3/2)*Real.pi <
      (((used (C.edgeOwner D)).card : ℝ)-(repeated (C.edgeOwner D)).card)*(121/250)+
        (repeated (C.edgeOwner D)).card*(17/25)+
        (1/2)*((C.owners.card : ℝ)-(used (C.edgeOwner D)).card)*(233/1000) := by
  have h := paid_bound_parameterized (C.edgeOwner D) (C.centralCharge D)
    C.ownerHalfAngle (1/2) (121/250) (17/25) (233/1000) (by norm_num)
    (C.centralCharge_sum D) (by rw [C.ownerHalfAngle_sum])
    (fun o => (C.ownerHalfAngle_le_footprint o).trans
      (footprint_upper _ (C.ownerRadial_mem o)))
  rw [show (1+(1/2 : ℝ)) = 3/2 by norm_num] at h
  apply h
  · intro o ho hm
    have hn : ¬2 ≤ multiplicity (C.edgeOwner D) o := by omega
    have hp := DiskCovering.N27.Lower.Classification.SupportPrices.single_half_price (C.ownerRadial_mem o)
    have hb := C.ownerHalfAngle_le_footprint o
    simp only [centralCharge,ite_eq_left ho,ite_eq_right hn]
    change DiskCovering.N27.Lower.Classification.SupportPrices.singleCapacity (C.ownerRadial o)+(1/2)*C.ownerHalfAngle o < 121/250
    linarith
  · intro o ho hm
    have hp := DiskCovering.N27.Lower.Classification.SupportPrices.multiple_half_price (C.ownerRadial_mem o)
    have hb := C.ownerHalfAngle_le_footprint o
    simp only [centralCharge,ite_eq_left ho,ite_eq_left hm]
    change DiskCovering.N27.Lower.Classification.SupportPrices.multipleCapacity (C.ownerRadial o)+(1/2)*C.ownerHalfAngle o < 17/25
    linarith


end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
