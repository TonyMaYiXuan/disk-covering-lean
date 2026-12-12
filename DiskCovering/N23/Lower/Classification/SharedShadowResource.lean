module

public import DiskCovering.N23.Lower.Classification.OriginEarBudget

@[expose] public section

/-! Resource accounting for actual injective root-star charges and
specified original cap-owner sets. The original cap tips remain in the
owner set. These lemmas are independent of any old six-charge closure. -/

namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (gapCap)

open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

theorem shadow_subset_disjoint_deficit (hz : ShellNeighbors D S)
    (hinj : Function.Injective D.supportOwner)
    (T : Finset (Charge D S)) (K : Finset (Fin D.B))
    (hdis : Disjoint (T.image (chargeOwner D S hz)) K) :
    (∑ c ∈ T,((gapCap : ℝ)-(Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz c))) ≤
      ((D.B : ℝ)-(K.card : ℝ))*(gapCap : ℝ)-1+(∑ o ∈ K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o) := by
  have hi : Function.Injective (chargeOwner D S hz) :=
    hinj.comp (chargeEdge_injective D S hz)
  have hsum : (∑ o ∈ T.image (chargeOwner D S hz),((gapCap : ℝ)-(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)) =
      ∑ c ∈ T,((gapCap : ℝ)-(Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz c)) := by
    rw [Finset.sum_image]
    exact fun _ _ _ _ h => hi h
  have hall := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (T.image (chargeOwner D S hz)∪K))
    (fun o _ _ => sub_nonneg.mpr (D.arc_lt_gapCap o).le)
  have htotal : (∑ o : Fin D.B,((gapCap : ℝ)-(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)) =
      (D.B : ℝ)*(gapCap : ℝ)-1 := by
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,(Energy.Analytic.RadialStrictVoronoiCover.arc_sum D)]
  have hK : (∑ o ∈ K,((gapCap : ℝ)-(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)) =
      (K.card : ℝ)*(gapCap : ℝ)-(∑ o ∈ K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o) := by
    simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  rw [Finset.sum_union hdis,hsum,htotal,hK] at hall
  linarith only [hall]

theorem shadow_subset_arc_resource (hz : ShellNeighbors D S)
    (hinj : Function.Injective D.supportOwner)
    (T : Finset (Charge D S)) (K : Finset (Fin D.B))
    (hdis : Disjoint (T.image (chargeOwner D S hz)) K) :
    1-((D.B : ℝ)-(T.card : ℝ)-(K.card : ℝ))*(gapCap : ℝ) ≤
      (∑ c ∈ T,(Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz c))+(∑ o ∈ K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o) := by
  have h := shadow_subset_disjoint_deficit D S hz hinj T K hdis
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at h
  linarith only [h]

def shadowCapCharges (hz : ShellNeighbors D S) (K : Finset (Fin D.B)) :
    Finset (Charge D S) := Finset.univ.filter (fun c => chargeOwner D S hz c ∈ K)

def shadowOutsideCharges (hz : ShellNeighbors D S) (K : Finset (Fin D.B)) :
    Finset (Charge D S) := Finset.univ\shadowCapCharges D S hz K

theorem shadow_outside_disjoint (hz : ShellNeighbors D S) (K : Finset (Fin D.B)) :
    Disjoint ((shadowOutsideCharges D S hz K).image (chargeOwner D S hz)) K := by
  apply Finset.disjoint_left.mpr
  intro o ho hK
  obtain ⟨c,hc,he⟩ := Finset.mem_image.mp ho
  exact (Finset.mem_sdiff.mp hc).2
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.symm ▸ hK⟩)

theorem shadow_cap_image (hz : ShellNeighbors D S) (K : Finset (Fin D.B)) :
    (shadowCapCharges D S hz K).image (chargeOwner D S hz) =
      Finset.univ.image (chargeOwner D S hz)∩K := by
  ext o
  constructor
  · intro ho
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp ho
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩,(Finset.mem_filter.mp hc).2⟩
  · intro ho
    obtain ⟨c,_,hc⟩ := Finset.mem_image.mp (Finset.mem_inter.mp ho).1
    exact Finset.mem_image.mpr
      ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc.symm ▸ (Finset.mem_inter.mp ho).2⟩,hc⟩

theorem shadow_cap_card (hz : ShellNeighbors D S)
    (hinj : Function.Injective D.supportOwner) (K : Finset (Fin D.B)) :
    (shadowCapCharges D S hz K).card =
      (Finset.univ.image (chargeOwner D S hz)∩K).card := by
  rw [←shadow_cap_image D S hz K]
  have howner : Function.Injective (chargeOwner D S hz) :=
    hinj.comp (chargeEdge_injective D S hz)
  rw [Finset.card_image_of_injective _ howner]

theorem shadow_outside_card (hz : ShellNeighbors D S) (K : Finset (Fin D.B)) :
    (shadowOutsideCharges D S hz K).card+
      (shadowCapCharges D S hz K).card = Fintype.card (Charge D S) := by
  rw [shadowOutsideCharges,Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ]
  have hle : (shadowCapCharges D S hz K).card ≤ Fintype.card (Charge D S) :=
    Finset.card_le_univ _
  omega

theorem shadow_mapped_resource (hz : ShellNeighbors D S)
    (hinj : Function.Injective D.supportOwner) (K : Finset (Fin D.B))
    (resource : Charge D S → ℝ)
    (hout : ∀ c ∈ shadowOutsideCharges D S hz K,
      resource c = (Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz c))
    (hcap : (∑ o ∈ K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o) ≤ ∑ c ∈ shadowCapCharges D S hz K,resource c) :
    1-((D.B : ℝ)-((shadowOutsideCharges D S hz K).card : ℝ)-(K.card : ℝ))*(gapCap : ℝ) ≤
      ∑ c : Charge D S,resource c := by
  have ha := shadow_subset_arc_resource D S hz hinj
    (shadowOutsideCharges D S hz K) K (shadow_outside_disjoint D S hz K)
  have ho : (∑ c ∈ shadowOutsideCharges D S hz K,resource c) =
      ∑ c ∈ shadowOutsideCharges D S hz K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz c) :=
    Finset.sum_congr rfl hout
  have hs : (∑ c ∈ shadowOutsideCharges D S hz K,resource c)+
      (∑ c ∈ shadowCapCharges D S hz K,resource c) =
      ∑ c : Charge D S,resource c := by
    rw [shadowOutsideCharges,Finset.sum_sdiff_eq_sub (Finset.subset_univ _)]
    ring
  linarith only [ha,ho,hs,hcap]

theorem shadow_resource_budget (hz : ShellNeighbors D S)
    (hinj : Function.Injective D.supportOwner)
    (T : Finset (Charge D S)) (K : Finset (Fin D.B))
    (hdis : Disjoint (T.image (chargeOwner D S hz)) K)
    (v cost : Charge D S → ℝ) {price remainder : ℝ}
    (hp : 0 ≤ price) (hd : 1 ≤ (∑ c : Charge D S,v c)+remainder)
    (hc : ∀ c ∈ T,v c+price*(Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz c) ≤ cost c) :
    1 ≤ (∑ c ∈ T,cost c)+(∑ c ∈ Finset.univ\T,v c)-price+
      price*((D.B : ℝ)-(T.card : ℝ)-(K.card : ℝ))*(gapCap : ℝ)+
      price*(∑ o ∈ K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)+remainder := by
  have hsplit : T∪(Finset.univ\T) = (Finset.univ : Finset (Charge D S)) := by
    ext c
    simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_univ,true_and,iff_true]
    exact Classical.em _
  have hdisT : Disjoint T (Finset.univ\T) := by
    apply Finset.disjoint_left.mpr
    intro c hc hd
    exact (Finset.mem_sdiff.mp hd).2 hc
  have hs : (∑ c : Charge D S,v c) =
      (∑ c ∈ T,v c)+(∑ c ∈ Finset.univ\T,v c) := by
    nth_rw 1 [←hsplit]
    exact Finset.sum_union hdisT
  have hcost := Finset.sum_le_sum hc
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hcost
  have ha := mul_le_mul_of_nonneg_left
    (shadow_subset_arc_resource D S hz hinj T K hdis) hp
  rw [hs] at hd
  nlinarith only [hd,hcost,ha]

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
