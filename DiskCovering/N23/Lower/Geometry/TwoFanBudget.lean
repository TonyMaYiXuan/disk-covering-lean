module

public import DiskCovering.N23.Lower.Geometry.SixTwoLongPrice

@[expose] public section

/-! Exact summation of the two original fan resources. The intermediate
normal/port type count is interpolated algebraically between the two
fixed extreme budgets; no new extremum problem is introduced. -/
namespace DiskCovering.N23.Lower.Geometry.TwoFanBudget
open Root (gapCap)

open Energy.SupportCapacity DiskCovering.N23.Lower.Geometry.SixTwoLongData
open scoped BigOperators
noncomputable section

def cost {ι : Type*} [DecidableEq ι] (inside normal : Finset ι) (c : ι) : ℝ :=
  if c ∈ inside then
    if c ∈ normal then (insideNBound : ℝ)+(fanNNBound : ℝ)/2
    else (insidePBound : ℝ)+(fanPPBound : ℝ)/2
  else if c ∈ normal then (outsideNBound : ℝ) else (outsidePBound : ℝ)

theorem typed_cost_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (inside normal : Finset ι) (hcard : Fintype.card ι=8)
    (hin : inside.card=4) (hnormal : normal.card=4) :
    let t := ((inside∩normal).card : ℝ)/4
    (∑ c,cost inside normal c) =
      t*(4*(insideNBound : ℝ)+2*(fanNNBound : ℝ)+4*(outsidePBound : ℝ))+
      (1-t)*(4*(insidePBound : ℝ)+2*(fanPPBound : ℝ)+4*(outsideNBound : ℝ)) := by
  dsimp only
  have hni : (inside∩normal).card ≤ 4 :=
    (Finset.card_le_card (Finset.inter_subset_left)).trans hin.le
  have hpn : (inside\normal).card+(inside∩normal).card=4 := by
    have h := Finset.card_sdiff_add_card_inter inside normal
    omega
  have hno : (normal\inside).card+(inside∩normal).card=4 := by
    have h := Finset.card_sdiff_add_card_inter normal inside
    rw [Finset.inter_comm normal inside] at h
    omega
  have hpo : (Finset.univ\(inside∪normal)).card=(inside∩normal).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,hcard]
    have h := Finset.card_union_add_card_inter inside normal
    omega
  have hpnR : ((inside\normal).card : ℝ)=4-((inside∩normal).card : ℝ) := by
    have h : ((inside\normal).card : ℝ)+((inside∩normal).card : ℝ)=4 := by exact_mod_cast hpn
    linarith only [h]
  have hnoR : ((normal\inside).card : ℝ)=4-((inside∩normal).card : ℝ) := by
    have h : ((normal\inside).card : ℝ)+((inside∩normal).card : ℝ)=4 := by exact_mod_cast hno
    linarith only [h]
  have h₀ : ((Finset.univ : Finset ι).filter (fun c => c∈inside)).filter
      (fun c => c∈normal) = inside∩normal := by ext c; simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_inter]
  have h₁ : ((Finset.univ : Finset ι).filter (fun c => c∈inside)).filter
      (fun c => c∉normal) = inside\normal := by ext c; simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff]
  have h₂ : ((Finset.univ : Finset ι).filter (fun c => c∉inside)).filter
      (fun c => c∈normal) = normal\inside := by
    ext c
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff]
    tauto
  have h₃ : ((Finset.univ : Finset ι).filter (fun c => c∉inside)).filter
      (fun c => c∉normal) = Finset.univ\(inside∪normal) := by
    ext c
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff,Finset.mem_union]
    tauto
  simp only [cost,Finset.sum_ite,Finset.sum_const,nsmul_eq_mul,h₀,h₁,h₂,h₃,hpo]
  rw [hpnR,hnoR]
  ring

theorem cost_budget {ι : Type*} [Fintype ι] [DecidableEq ι]
    (inside normal : Finset ι) (hcard : Fintype.card ι=8)
    (hin : inside.card=4) (hnormal : normal.card=4) :
    (∑ c,cost inside normal c)+
      (59129/50000 : ℝ)*(2*(gapCap : ℝ)-1)+(13567/20000 : ℝ)*(6*(gapCap : ℝ)-1)+
      16367/200000+2*(16367/200000 : ℝ)^2/((96/5)*(8/125)) ≤ 4997/5000 := by
  let t := ((inside∩normal).card : ℝ)/4
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    have hnat : (inside∩normal).card ≤ 4 :=
      (Finset.card_le_card (Finset.inter_subset_left)).trans hin.le
    have h : ((inside∩normal).card : ℝ) ≤ 4 := by exact_mod_cast hnat
    dsimp only [t]
    linarith only [h]
  have h₀ := mul_le_mul_of_nonneg_left DiskCovering.N23.Lower.Geometry.SixTwoLongPrice.nn_budget.le ht0
  have h₁ := mul_le_mul_of_nonneg_left DiskCovering.N23.Lower.Geometry.SixTwoLongPrice.pp_budget.le (sub_nonneg.mpr ht1)
  rw [typed_cost_sum inside normal hcard hin hnormal]
  change t*_+(1-t)*_+_+_+_+_ ≤ _
  nlinarith only [h₀,h₁]

theorem excludes {ι : Type*} [Fintype ι] [DecidableEq ι]
    (inside normal : Finset ι) (hcard : Fintype.card ι=8)
    (hin : inside.card=4) (hnormal : normal.card=4)
    (a v F : ι → ℝ) (V₀ V₁ : ℝ)
    (hF : (∑ c∈inside,F c)=2*V₀+2*V₁)
    (harc : 1-6*(gapCap : ℝ) ≤ ∑ c,a c)
    (hfan : 1-2*(gapCap : ℝ) ≤ V₀+V₁+∑ c∈Finset.univ\inside,a c)
    (hdemand : 1 ≤ (∑ c,v c)+(16367/200000 : ℝ)+
      2*(16367/200000 : ℝ)^2/((96/5)*(8/125)))
    (hprice : ∀ c,v c+(13567/20000 : ℝ)*a c+
      (if c∈inside then (59129/100000 : ℝ)*F c else (59129/50000 : ℝ)*a c) ≤
        cost inside normal c) : False := by
  have hs := Finset.sum_le_sum (fun c (_ : c∈(Finset.univ : Finset ι)) => hprice c)
  have hi : (Finset.univ : Finset ι).filter (fun c => c∈inside)=inside := by
    ext c
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  have ho : (Finset.univ : Finset ι).filter (fun c => c∉inside)=Finset.univ\inside := by
    ext c
    simp only [Finset.mem_filter,Finset.mem_sdiff,Finset.mem_univ,true_and]
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_ite,hi,ho] at hs
  rw [hF] at hs
  have h₀ := mul_le_mul_of_nonneg_left harc (by norm_num : (0 : ℝ) ≤ 13567/20000)
  have h₁ := mul_le_mul_of_nonneg_left hfan (by norm_num : (0 : ℝ) ≤ 59129/50000)
  have hc := cost_budget inside normal hcard hin hnormal
  nlinarith only [hs,h₀,h₁,hdemand,hc]

end
end DiskCovering.N23.Lower.Geometry.TwoFanBudget
