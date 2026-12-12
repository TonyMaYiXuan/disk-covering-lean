module

public import DiskCovering.N23.Lower.Residual.R1.RepeatedFanGeometry
public import DiskCovering.N23.Lower.Residual.R1.FanSwitchWords
public import DiskCovering.N23.Lower.Classification.R1TwoThreeFanResource

@[expose] public section

/-! The nine owners in a nonadjacent fan switch are mapped to the
original fourteen-owner circle. The four other normal owners and the
one merged owner are disjoint from the actual four-owner fan window. -/
namespace DiskCovering.N23.Lower.Residual.R1.UncappedSource.Data
open Root (gapCap)

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity
open Classification.StrictVoronoiCover.OriginEarStar DiskCovering.N23.Lower.Residual.R1.UncappedModel DiskCovering.N23.Lower.Residual.R1.RepeatedFanWords DiskCovering.N23.Lower.Residual.R1.FanSwitchWords
open scoped BigOperators Classical
noncomputable section

variable {D : StrictVoronoiCover} (P : DiskCovering.N23.Lower.Residual.R1.UncappedSource.Data D)

theorem support14 (i : Fin 8) :
    P.outer14 (support P.fan i) = D.supportOwner (P.rimIndex i) := by
  change P.outer ((«prefix» P.fan i+P.fan i)%14) = _
  rw [P.outer_mod,P.support_prefix]

private theorem disjoint_arc_lower (T K : Finset (Fin D.B)) (hdis : Disjoint T K) :
    1-((D.B : ℝ)-(T.card : ℝ)-(K.card : ℝ))*(gapCap : ℝ)-
      (∑ o ∈ K,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) o) ≤ ∑ o ∈ T,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) o := by
  have htotal : (∑ o : Fin D.B,ownerDeficit D o) = (D.B : ℝ)*(gapCap : ℝ)-1 := by
    simp only [ownerDeficit,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc_sum D)]
  have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (T∪K))
    (fun o _ _ => ownerDeficit_nonneg D o)
  rw [Finset.sum_union hdis,htotal] at h
  simp only [ownerDeficit,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at h
  linarith only [h]

theorem nonadjacent_original_resource (z i : Fin 8)
    (hz : P.fan z = 0) (hi : P.fan i = 3)
    (hp : i ≠ (finRotate 8).symm z) (hn : i ≠ finRotate 8 z) :
    1-5*(gapCap : ℝ)-D.threeFanArc P.outside (P.rimIndex i) ≤
      (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (P.rimIndex z)) +
        ∑ k ∈ rest z i,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (P.rimIndex k)) := by
  have hf := DiskCovering.N23.Lower.Residual.R1.FanSwitchWords.nonadjacent_facts
    (DiskCovering.N23.Lower.Residual.R1.FanSwitchWords.nonadjacent_checked P.fan
      ⟨P.fan_sum,P.fan_le_three,P.zero_count_eq_one z hz⟩ z i hz hi hp hn)
  let R := (rest z i).image (support P.fan)
  let T := insert (support P.fan z) R
  let K := owners P.fan i
  have hR : R.card = 4 := by
    rw [Finset.card_image_of_injOn hf.2.2.2.1,hf.1]
  have hT : T.card = 5 := by
    rw [Finset.card_insert_of_notMem hf.2.2.2.2.1,hR]
  have hK : K.card = 4 := hf.2.1
  have hdis : Disjoint T K := by
    apply Finset.disjoint_left.mpr
    intro o ho hk
    rcases Finset.mem_insert.mp ho with he | hr
    · exact hf.2.2.1 (he ▸ hk)
    · exact Finset.disjoint_left.mp hf.2.2.2.2.2 hr hk
  have hdis' : Disjoint (T.image P.outer14) (K.image P.outer14) := by
    apply Finset.disjoint_left.mpr
    intro o ho hk
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp ho
    obtain ⟨k,hk,he⟩ := Finset.mem_image.mp hk
    exact Finset.disjoint_left.mp hdis ht (P.outer14_injective he ▸ hk)
  have hT' : (T.image P.outer14).card = 5 := by
    rw [Finset.card_image_of_injective _ P.outer14_injective,hT]
  have hK' : (K.image P.outer14).card = 4 := by
    rw [Finset.card_image_of_injective _ P.outer14_injective,hK]
  have hsumT : (∑ o ∈ T.image P.outer14,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) o) =
      (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (P.rimIndex z)) +
        ∑ k ∈ rest z i,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (P.rimIndex k)) := by
    rw [Finset.sum_image (fun _ _ _ _ h => P.outer14_injective h),
      Finset.sum_insert hf.2.2.2.2.1,
      Finset.sum_image (fun _ hk _ hl h => hf.2.2.2.1 hk hl h)]
    simp only [P.support14]
  have hsumK : (∑ o ∈ K.image P.outer14,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) o) =
      D.threeFanArc P.outside (P.rimIndex i) := by
    rw [← P.fanOwners_eq]
    rfl
  have h := disjoint_arc_lower (D := D) (T.image P.outer14) (K.image P.outer14) hdis'
  rw [hT',hK',hsumT,hsumK] at h
  simp only [P.boundary] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h]

theorem flanking_original_resource (z : Fin 8) (hz : P.fan z = 0)
    (hp : P.fan ((finRotate 8).symm z) = 3)
    (hn : P.fan (finRotate 8 z) = 3) :
    1-3*(gapCap : ℝ)-D.threeFanArc P.outside (P.rimIndex ((finRotate 8).symm z))-
      D.threeFanArc P.outside (P.rimIndex (finRotate 8 z))+
        (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (P.rimIndex z)) ≤
      ∑ k ∈ flankRest z,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (P.rimIndex k)) := by
  have hf := DiskCovering.N23.Lower.Residual.R1.FanSwitchWords.flanking_facts
    (DiskCovering.N23.Lower.Residual.R1.FanSwitchWords.flanking_checked P.fan
      ⟨P.fan_sum,P.fan_le_three,P.zero_count_eq_one z hz⟩ z hz hp hn)
  let T := (flankRest z).image (support P.fan)
  let L := owners P.fan ((finRotate 8).symm z)
  let R := owners P.fan (finRotate 8 z)
  let K := L∪R
  have hT : T.card = 4 := by rw [Finset.card_image_of_injOn hf.2.2.2.1,hf.1]
  have hK : K.card = 7 := hf.2.1
  have hdis : Disjoint (T.image P.outer14) (K.image P.outer14) := by
    apply Finset.disjoint_left.mpr
    intro o ho hk
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp ho
    obtain ⟨k,hk,he⟩ := Finset.mem_image.mp hk
    exact Finset.disjoint_left.mp hf.2.2.2.2 ht (P.outer14_injective he ▸ hk)
  have hT' : (T.image P.outer14).card = 4 := by
    rw [Finset.card_image_of_injective _ P.outer14_injective,hT]
  have hK' : (K.image P.outer14).card = 7 := by
    rw [Finset.card_image_of_injective _ P.outer14_injective,hK]
  have hsumT : (∑ o ∈ T.image P.outer14,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) o) =
      ∑ k ∈ flankRest z,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (P.rimIndex k)) := by
    rw [Finset.sum_image (fun _ _ _ _ h => P.outer14_injective h),
      Finset.sum_image (fun _ hk _ hl h => hf.2.2.2.1 hk hl h)]
    simp only [P.support14]
  have hsum (j : Fin 8) : (∑ o ∈ owners P.fan j,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.outer14 o)) =
      D.threeFanArc P.outside (P.rimIndex j) := by
    rw [← Finset.sum_image (fun _ _ _ _ h => P.outer14_injective h),
      ← P.fanOwners_eq]
    rfl
  have hsumK : (∑ o ∈ K.image P.outer14,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) o) =
      D.threeFanArc P.outside (P.rimIndex ((finRotate 8).symm z))+
      D.threeFanArc P.outside (P.rimIndex (finRotate 8 z))-
        (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (P.rimIndex z)) := by
    rw [Finset.sum_image (fun _ _ _ _ h => P.outer14_injective h)]
    have h := Finset.sum_union_inter (s₁ := L) (s₂ := R) (f := fun o => (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.outer14 o))
    rw [hf.2.2.1,Finset.sum_singleton,P.support14,hsum,hsum] at h
    change (∑ o ∈ L∪R,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.outer14 o)) = _
    linarith only [h]
  have h := disjoint_arc_lower (D := D) (T.image P.outer14) (K.image P.outer14) hdis
  rw [hT',hK',hsumT,hsumK] at h
  simp only [P.boundary] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h]

end
end DiskCovering.N23.Lower.Residual.R1.UncappedSource.Data
