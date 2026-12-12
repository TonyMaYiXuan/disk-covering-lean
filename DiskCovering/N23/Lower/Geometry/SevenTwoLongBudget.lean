module

public import DiskCovering.N23.Lower.Geometry.SevenTwoLongPrice

@[expose] public section

/-! Pure finite summation of the two genuine fan clusters and the four
outside charges. Both resource inequalities use their original owner
arcs. The type count N/N, N/M or N/T chooses one of three exact prices. -/
namespace DiskCovering.N23.Lower.Geometry.SevenTwoLongBudget
open Root (gapCap)

open Energy.SupportCapacity DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate DiskCovering.N23.Lower.Geometry.SevenTwoLongCommonData
open scoped BigOperators
noncomputable section

section FinitePartition
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def rest (s t : Finset ι) : Finset ι := Finset.univ\(s∪t)

theorem partition (s t : Finset ι) : (s∪t)∪rest s t=Finset.univ := by
  ext c
  simp only [rest,Finset.mem_union,Finset.mem_sdiff,Finset.mem_univ,true_and]
  tauto

theorem rest_disjoint (s t : Finset ι) : Disjoint (s∪t) (rest s t) := by
  apply Finset.disjoint_left.mpr
  intro c hc hr
  exact (Finset.mem_sdiff.mp hr).2 hc

theorem sum_partition (s t : Finset ι) (hst : Disjoint s t) (w : ι→ℝ) :
    (∑ c,w c)=(∑ c∈s,w c)+(∑ c∈t,w c)+∑ c∈rest s t,w c := by
  rw [←partition s t,Finset.sum_union (rest_disjoint s t),Finset.sum_union hst]

omit [Fintype ι] [DecidableEq ι] in
private theorem filtered_disjoint (s t : Finset ι) (hst : Disjoint s t) (p : ι→Prop)
    [DecidablePred p] : Disjoint (s.filter p) (t.filter p) := by
  apply Finset.disjoint_left.mpr
  intro c hc ht
  exact Finset.disjoint_left.mp hst (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp ht).1

omit [Fintype ι] in
private theorem filter_union (s t : Finset ι) (p : ι→Prop) [DecidablePred p] :
    (s∪t).filter p=s.filter p∪t.filter p := by
  ext c
  simp only [Finset.mem_union,Finset.mem_filter]
  tauto

theorem filtered_card_partition (s t : Finset ι) (hst : Disjoint s t)
    (p : ι→Prop) [DecidablePred p] :
    (s.filter p).card+(t.filter p).card+((rest s t).filter p).card=
      ((Finset.univ : Finset ι).filter p).card := by
  rw [←partition s t,filter_union,Finset.card_union_of_disjoint
    (filtered_disjoint (s∪t) (rest s t) (rest_disjoint s t) p),
    filter_union,Finset.card_union_of_disjoint (filtered_disjoint s t hst p)]

omit [Fintype ι] in
theorem true_false_count (s : Finset ι) (flag : ι→Bool) :
    (s.filter (fun c => flag c=true)).card+(s.filter (fun c => flag c≠true)).card=s.card := by
  have hd : Disjoint (s.filter (fun c => flag c=true)) (s.filter (fun c => flag c≠true)) := by
    apply Finset.disjoint_left.mpr
    intro c hc hn
    exact (Finset.mem_filter.mp hn).2 (Finset.mem_filter.mp hc).2
  have hu : s.filter (fun c => flag c=true)∪s.filter (fun c => flag c≠true)=s := by
    ext c
    simp only [Finset.mem_union,Finset.mem_filter]
    tauto
  rw [←Finset.card_union_of_disjoint hd,hu]

def outsideCost (flag : Bool) : ℝ :=
  if flag then (normal.intercept : ℝ) else (port.bound : ℝ)

theorem outside_cost_sum (s t : Finset ι) (hst : Disjoint s t)
    (flag : ι→Bool) (k : Kind) (hsize : Fintype.card ι=8)
    (hs : s.card=2) (ht : t.card=2)
    (hall : ((Finset.univ : Finset ι).filter (fun c => flag c=true)).card=6)
    (hN : (s.filter (fun c => flag c=true)).card=2)
    (hX : (t.filter (fun c => flag c=true)).card=k.normalCount) :
    (∑ c∈rest s t,outsideCost (flag c))=
      ((4-k.normalCount : ℕ) : ℝ)*(normal.intercept : ℝ)+(k.normalCount : ℝ)*(port.bound : ℝ) := by
  have hc : (rest s t).card=4 := by
    rw [rest,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
      hsize,Finset.card_union_of_disjoint hst,hs,ht]
  have hp := filtered_card_partition s t hst (fun c => flag c=true)
  rw [hall,hN,hX] at hp
  have hpart := true_false_count (rest s t) flag
  have hk : k.normalCount≤2 := by cases k <;> decide
  have hn : ((rest s t).filter (fun c => flag c=true)).card=4-k.normalCount := by omega
  have hq : ((rest s t).filter (fun c => flag c≠true)).card=k.normalCount := by omega
  simp only [outsideCost,Finset.sum_ite,Finset.sum_const,nsmul_eq_mul,hn,hq]

theorem excludes (s t : Finset ι) (hst : Disjoint s t)
    (flag : ι→Bool) (k : Kind) (hsize : Fintype.card ι=8)
    (hs : s.card=2) (ht : t.card=2)
    (hall : ((Finset.univ : Finset ι).filter (fun c => flag c=true)).card=6)
    (hN : (s.filter (fun c => flag c=true)).card=2)
    (hX : (t.filter (fun c => flag c=true)).card=k.normalCount)
    (a v : ι→ℝ) (δ₀ δ₁ : ℝ)
    (hdemand : 1≤(∑ c,v c)+2*(eta : ℝ))
    (harc : 1-6*(gapCap : ℝ)≤∑ c,a c)
    (hfan : 1-2*(gapCap : ℝ)≤δ₀+δ₁+∑ c∈rest s t,a c)
    (hsprice : (∑ c∈s,v c)+(outerPrice : ℝ)*δ₀+(arcPrice : ℝ)*(∑ c∈s,a c)≤(limitN : ℝ))
    (htprice : (∑ c∈t,v c)+(outerPrice : ℝ)*δ₁+(arcPrice : ℝ)*(∑ c∈t,a c)≤(limit k : ℝ))
    (houtprice : ∀ c∈rest s t,v c+((outerPrice : ℝ)+(arcPrice : ℝ))*a c≤outsideCost (flag c)) : False := by
  have ho := Finset.sum_le_sum houtprice
  rw [outside_cost_sum s t hst flag k hsize hs ht hall hN hX] at ho
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at ho
  have ha := mul_le_mul_of_nonneg_left harc (show (0 : ℝ)≤arcPrice by norm_num [arcPrice])
  have hf := mul_le_mul_of_nonneg_left hfan (show (0 : ℝ)≤outerPrice by norm_num [outerPrice])
  rw [sum_partition s t hst v] at hdemand
  rw [sum_partition s t hst a] at ha
  have hb := DiskCovering.N23.Lower.Geometry.SevenTwoLongPrice.budget k
  nlinarith only [ho,hsprice,htprice,hdemand,ha,hf,hb]

end FinitePartition
end
end DiskCovering.N23.Lower.Geometry.SevenTwoLongBudget
