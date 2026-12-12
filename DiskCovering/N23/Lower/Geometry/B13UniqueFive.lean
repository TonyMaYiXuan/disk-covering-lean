module

public import DiskCovering.N23.Lower.Geometry.B13RingPrice
public import DiskCovering.N23.Lower.Geometry.FixedFiveStar

@[expose] public section

/-! The two forced unique-five cyclic positions use the same actual ring.
The coupled star price is retained until cancellation with the special LL
edge. Both the small-chord and large-chord branches are included. -/
namespace DiskCovering.N23.Lower.Geometry.B13RingPrice
open Root (U U_pos upperRadiusQ)
open DiskCovering.Geometry.Basic (length_nonneg)

open DiskCovering.N23.Lower.Geometry.SeamTransport DiskCovering.N23.Lower.Geometry.FixedFiveStar DiskCovering.Geometry.Wheel.WheelTriangleGeometry DiskCovering.N23.Lower.Geometry.B13FanPrice
open scoped BigOperators

def markedOne : Finset (Fin 13) := {3,5,8,10,12}
def markedTwo : Finset (Fin 13) := {2,5,8,10,12}

theorem markedOne_card : markedOne.card=5 := by decide
theorem markedTwo_card : markedTwo.card=5 := by decide

theorem markedOne_separated : ∀ i∈markedOne,finRotate 13 i∉markedOne := by decide
theorem markedTwo_separated : ∀ i∈markedTwo,finRotate 13 i∉markedTwo := by decide

theorem model_one_heads (i : Fin 13) :
    (DiskCovering.N23.Lower.Geometry.SeamCertificate.uniqueFive1Cert.edges i).left=i ∧
    (DiskCovering.N23.Lower.Geometry.SeamCertificate.uniqueFive1Cert.edges i).right=finRotate 13 i ∧
    (DiskCovering.N23.Lower.Geometry.SeamCertificate.uniqueFive1Cert.edges i).kind=
      if i=1 then .special else if i∈markedOne then .mlLeft
        else if finRotate 13 i∈markedOne then .mlRight else .ll := by
  fin_cases i <;> decide

theorem model_two_heads (i : Fin 13) :
    (DiskCovering.N23.Lower.Geometry.SeamCertificate.uniqueFive2Cert.edges i).left=i ∧
    (DiskCovering.N23.Lower.Geometry.SeamCertificate.uniqueFive2Cert.edges i).right=finRotate 13 i ∧
    (DiskCovering.N23.Lower.Geometry.SeamCertificate.uniqueFive2Cert.edges i).kind=
      if i=3 then .special else if i∈markedTwo then .mlLeft
        else if finRotate 13 i∈markedTwo then .mlRight else .ll := by
  fin_cases i <;> decide

noncomputable section

def Ring.specialKind (R : Ring) (M : Finset (Fin 13)) (s i : Fin 13) : DiskCovering.N23.Lower.Geometry.SeamSupport.Kind :=
  if i=s then .special else R.kind M i

theorem Ring.special_price_identity (R : Ring) (M : Finset (Fin 13)) (s : Fin 13)
    (hM : R.NoAdjacent M) (hs : s∉M) (hnext : R.next s∉M) :
    (∑ i,actualValue (R.specialKind M s i) (R.center i) (R.center (R.next i)))=
      R.area-2*Real.pi*DiskCovering.N23.Lower.Geometry.SeamSupport.lambda+(M.card : ℝ)*U^2*(2918765/10^6+q*Real.pi)-
        (∑ i∈M,R.fanBudget i)-U^2*DiskCovering.N23.Lower.Geometry.SeamSupport.H1 (actualBeta (R.center s) (R.center (R.next s))) := by
  have hp (i : Fin 13) : actualValue (R.specialKind M s i) (R.center i) (R.center (R.next i))=
      actualValue (R.kind M i) (R.center i) (R.center (R.next i))-
        (if i=s then U^2*DiskCovering.N23.Lower.Geometry.SeamSupport.H1 (actualBeta (R.center s) (R.center (R.next s))) else 0) := by
    by_cases hi : i=s
    · subst i
      simp only [Ring.specialKind,Ring.kind,hs,hnext,ite_true,ite_false,actualValue]
      ring
    · simp only [Ring.specialKind,hi,ite_false,sub_zero]
  simp_rw [hp]
  rw [Finset.sum_sub_distrib,R.price_identity M hM]
  simp

theorem small_beta_budget :
    16*DiskCovering.N23.Lower.Geometry.B13StarLoss.equilateral*U^2+U^2*(starConstant+8/5)<lowerBudget 5 := by
  have hs := sqrt_three_upper
  unfold lowerBudget starConstant DiskCovering.N23.Lower.Geometry.B13StarLoss.equilateral DiskCovering.N23.Lower.Geometry.B13StarLoss.halfPlus
    cML cLL q DiskCovering.N23.Lower.Geometry.SeamSupport.lambda U upperRadiusQ
  norm_num
  nlinarith [Real.pi_gt_d20]

theorem unique_one_budget :
    16*DiskCovering.N23.Lower.Geometry.B13StarLoss.equilateral*U^2+U^2*starConstant<
      2*Real.pi*DiskCovering.N23.Lower.Geometry.SeamSupport.lambda+(DiskCovering.N23.Lower.Geometry.SeamCertificate.uniqueFive1Cert.floor : ℝ)-
        5*U^2*(2918765/10^6+q*Real.pi) := by
  have hs := sqrt_three_upper
  have hfl : (DiskCovering.N23.Lower.Geometry.SeamCertificate.uniqueFive1Cert.floor : ℝ) = -4033829170837/10^12 := by
    have hq : DiskCovering.N23.Lower.Geometry.SeamCertificate.uniqueFive1Cert.floor = (-4033829170837/1000000000000 : ℚ) := rfl
    rw [hq]
    norm_num
  rw [hfl]
  unfold starConstant DiskCovering.N23.Lower.Geometry.B13StarLoss.equilateral DiskCovering.N23.Lower.Geometry.B13StarLoss.halfPlus q DiskCovering.N23.Lower.Geometry.SeamSupport.lambda U upperRadiusQ
  norm_num
  nlinarith [Real.pi_gt_d20]

theorem unique_two_budget :
    16*DiskCovering.N23.Lower.Geometry.B13StarLoss.equilateral*U^2+U^2*starConstant<
      2*Real.pi*DiskCovering.N23.Lower.Geometry.SeamSupport.lambda+(DiskCovering.N23.Lower.Geometry.SeamCertificate.uniqueFive2Cert.floor : ℝ)-
        5*U^2*(2918765/10^6+q*Real.pi) := by
  have hs := sqrt_three_upper
  have hfl : (DiskCovering.N23.Lower.Geometry.SeamCertificate.uniqueFive2Cert.floor : ℝ) = -1007496998167/250000000000 := by
    have hq : DiskCovering.N23.Lower.Geometry.SeamCertificate.uniqueFive2Cert.floor = (-1007496998167/250000000000 : ℚ) := rfl
    rw [hq]
    norm_num
  rw [hfl]
  unfold starConstant DiskCovering.N23.Lower.Geometry.B13StarLoss.equilateral DiskCovering.N23.Lower.Geometry.B13StarLoss.halfPlus q DiskCovering.N23.Lower.Geometry.SeamSupport.lambda U upperRadiusQ
  norm_num
  nlinarith [Real.pi_gt_d20]

theorem Ring.small_beta_excludes (R : Ring) (M : Finset (Fin 13)) (s : Fin 13)
    (hM : R.NoAdjacent M) (hcard : M.card=5)
    (hsmall : actualBeta (R.center s) (R.center (R.next s))≤Real.pi/4)
    (harea : R.area≤(∑ i∈M,R.fanBudget i)+16*DiskCovering.N23.Lower.Geometry.B13StarLoss.equilateral*U^2+
      U^2*(starConstant+max (DiskCovering.N23.Lower.Geometry.SeamSupport.H1 (actualBeta (R.center s) (R.center (R.next s))))
        (H2 (actualBeta (R.center s) (R.center (R.next s)))))) : False := by
  have hb0 : 0≤actualBeta (R.center s) (R.center (R.next s)) := by
    apply Real.arcsin_nonneg.mpr
    exact div_nonneg (length_nonneg _) (mul_nonneg (by norm_num) U_pos.le)
  have hh₀ := DiskCovering.N23.Lower.Geometry.FixedFiveStar.H1_small ⟨hb0,hsmall⟩
  have hh₁ := DiskCovering.N23.Lower.Geometry.FixedFiveStar.H2_small ⟨hb0,hsmall⟩
  have hm := mul_le_mul_of_nonneg_left (max_le hh₀ hh₁) (sq_nonneg U)
  have hlo := R.area_minus_fans_lower M hM
  rw [hcard] at hlo
  linarith [small_beta_budget]

/-- The finite topology input identifies the special one-step edge and
the same five fan middles in the checked cyclic diagram. No numerical
condition on the physical special chord is required. -/
theorem Ring.fixed_five_excludes (R : Ring) (M : Finset (Fin 13)) (s : Fin 13)
    (D : DiskCovering.N23.Lower.Geometry.SeamCertificate.Cert 13 13) (checked : D.check=true)
    (hleft : ∀ i,(D.edges i).left=i) (hright : ∀ i,(D.edges i).right=R.next i)
    (hkind : ∀ i,(D.edges i).kind=R.specialKind M s i)
    (hM : R.NoAdjacent M) (hcard : M.card=5) (hs : s∉M) (hnext : R.next s∉M)
    (hbudget : 16*DiskCovering.N23.Lower.Geometry.B13StarLoss.equilateral*U^2+U^2*starConstant<
      2*Real.pi*DiskCovering.N23.Lower.Geometry.SeamSupport.lambda+(D.floor : ℝ)-5*U^2*(2918765/10^6+q*Real.pi))
    (harea : R.area≤(∑ i∈M,R.fanBudget i)+16*DiskCovering.N23.Lower.Geometry.B13StarLoss.equilateral*U^2+
      U^2*(starConstant+max (DiskCovering.N23.Lower.Geometry.SeamSupport.H1 (actualBeta (R.center s) (R.center (R.next s))))
        (H2 (actualBeta (R.center s) (R.center (R.next s)))))) : False := by
  by_cases hsmall : actualBeta (R.center s) (R.center (R.next s))≤Real.pi/4
  · exact R.small_beta_excludes M s hM hcard hsmall harea
  have hhigh : actualBeta (R.center s) (R.center (R.next s))≤Real.pi/2 :=
    Real.arcsin_le_pi_div_two _
  have hH := DiskCovering.N23.Lower.Geometry.FixedFiveStar.H2_le_H1 ⟨le_of_not_ge hsmall,hhigh⟩
  rw [max_eq_left hH] at harea
  have hlo := R.fixed_network_lower D checked hleft hright
  simp_rw [hkind] at hlo
  rw [R.special_price_identity M s hM hs hnext,hcard] at hlo
  norm_num at hlo
  linarith

theorem Ring.unique_one_excludes (R : Ring) (hnext : R.next=finRotate 13)
    (harea : R.area≤(∑ i∈markedOne,R.fanBudget i)+16*DiskCovering.N23.Lower.Geometry.B13StarLoss.equilateral*U^2+
      U^2*(starConstant+max (DiskCovering.N23.Lower.Geometry.SeamSupport.H1 (actualBeta (R.center 1) (R.center (R.next 1))))
        (H2 (actualBeta (R.center 1) (R.center (R.next 1)))))) : False := by
  apply R.fixed_five_excludes markedOne 1 DiskCovering.N23.Lower.Geometry.SeamCertificate.uniqueFive1Cert
    DiskCovering.N23.Lower.Geometry.SeamCertificate.uniqueFive1_checked
  · exact fun i=>(model_one_heads i).1
  · intro i;rw [hnext];exact (model_one_heads i).2.1
  · intro i
    simpa only [Ring.specialKind,Ring.kind,hnext] using (model_one_heads i).2.2
  · simpa only [Ring.NoAdjacent,hnext] using markedOne_separated
  · exact markedOne_card
  · decide
  · rw [hnext];decide
  · exact unique_one_budget
  · exact harea

theorem Ring.unique_two_excludes (R : Ring) (hnext : R.next=finRotate 13)
    (harea : R.area≤(∑ i∈markedTwo,R.fanBudget i)+16*DiskCovering.N23.Lower.Geometry.B13StarLoss.equilateral*U^2+
      U^2*(starConstant+max (DiskCovering.N23.Lower.Geometry.SeamSupport.H1 (actualBeta (R.center 3) (R.center (R.next 3))))
        (H2 (actualBeta (R.center 3) (R.center (R.next 3)))))) : False := by
  apply R.fixed_five_excludes markedTwo 3 DiskCovering.N23.Lower.Geometry.SeamCertificate.uniqueFive2Cert
    DiskCovering.N23.Lower.Geometry.SeamCertificate.uniqueFive2_checked
  · exact fun i=>(model_two_heads i).1
  · intro i;rw [hnext];exact (model_two_heads i).2.1
  · intro i
    simpa only [Ring.specialKind,Ring.kind,hnext] using (model_two_heads i).2.2
  · simpa only [Ring.NoAdjacent,hnext] using markedTwo_separated
  · exact markedTwo_card
  · decide
  · rw [hnext];decide
  · exact unique_two_budget
  · exact harea

end
end DiskCovering.N23.Lower.Geometry.B13RingPrice
