module

public import DiskCovering.N24.Lower.B15.Circle.SixGuardRods
meta import DiskCovering.N24.Lower.B15.Circle.SixGuardRods

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Circle.SixGuardMultiplicity
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open B14.SupportCircle Minimality.OriginalCapacity Minimality.SupportPrices Minimality.TangentData.SupportPrices
open scoped BigOperators Classical
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : DiskCovering.N24.Lower.B14.CentralGeometry D)

private theorem price : ∃ i : Fin 68, (capacityRow i).B=15 ∧
    (capacityRow i).shells=7 ∧ (capacityRow i).groups=6 := by native_decide

/-- With six actual guards a third occurrence would leave at most one
repeated guard. The seven-slot capacity row pays for exactly that budget. -/
theorem actual (H : ActualLayer D C) (hb : D.B=15) (hu : D.rho≤comparisonRadius)
    (hk : (used D C.rim).card=6) :
    (repeated D C.rim).card=2 ∧
    ∀ j∈used D C.rim, (hits D C.rim j).card = if j∈repeated D C.rim then 2 else 1 := by
  let S := used D C.rim
  let Hit := hits D C.rim
  let Re := repeated D C.rim
  have bound := repeat_count D C.rim
  rw [H.shells,hk] at bound
  have two : Re.card=2 := by
    by_contra ne
    obtain ⟨i,B,shells,groups⟩ := price
    have budget : Re.card≤1 := by change (repeated D C.rim).card≠2 at ne; dsimp only [Re]; omega
    exact excludes_with_repetitions D C.rim hu (C.winding hu) i (hb.trans B.symm).le (groups.trans hk.symm)
      (by rw [shells,groups]; change Re.card≤1; exact budget)
  have lower (j) (hj : j∈S) : (if j∈Re then 2 else 1) ≤ (Hit j).card := by
    have pos : 0<(Hit j).card := by
      obtain ⟨k,_,ko⟩ := Finset.mem_image.mp hj
      exact Finset.card_pos.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ko⟩⟩
    by_cases mem : j∈Re
    · have ne := (Finset.mem_filter.mp mem).2
      change (Hit j).card≠1 at ne
      rw [ite_eq_left mem]; omega
    · simp only [ite_eq_right mem]; omega
  have cardeq := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin C.rim.size))) (t := S) (f := owner D C.rim)
    (fun j _ => Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have total : (∑ j∈S,(Hit j).card) = 8 := by
    simpa only [Hit,hits,Finset.card_univ,Fintype.card_fin,H.shells] using cardeq.symm
  have all : (∑ j∈S,if j∈Re then 2 else 1)=8 := by
    have shape (j : Fin D.B) : (if j∈Re then 2 else 1 : ℕ) = 1+(if j∈Re then 1 else 0) := by split <;> rfl
    have subset : Re⊆S := Finset.filter_subset _ _
    have selected : S.filter (·∈Re)=Re := by ext j; simp only [Finset.mem_filter]; exact ⟨And.right,fun h=>⟨subset h,h⟩⟩
    simp_rw [shape]
    rw [Finset.sum_add_distrib,←Finset.sum_filter,selected]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one,two,S,hk]
    decide
  refine ⟨two,fun j hj=>?_⟩
  by_contra ne
  have strict := Finset.sum_lt_sum (fun t ht=>lower t ht)
    ⟨j,hj,lt_of_le_of_ne (lower j hj) (Ne.symm ne)⟩
  omega

end
end DiskCovering.N24.Lower.B15.Circle.SixGuardMultiplicity
