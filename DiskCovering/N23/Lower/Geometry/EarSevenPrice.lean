module

public import DiskCovering.N23.Lower.Geometry.EarSevenPriceInput
public import DiskCovering.N23.Lower.Classification.CapacityBounds

@[expose] public section

namespace DiskCovering.N23.Lower.Geometry.EarSevenPrice
open Root (U gapCap)
open Energy.SupportCapacity DiskCovering.N23.Lower.Geometry.EarSevenPriceInput
open scoped BigOperators Classical
noncomputable section

def E1 (a : ℝ) : ℝ := pricedEnvelope .E U eta1 a
def J1 (a : ℝ) : ℝ := pricedEnvelope .J U eta1 a
def line1 (a : ℝ) : ℝ := (cost1 : ℝ)+(price1 : ℝ)*((gapCap : ℝ)-a)
def delta1 : ℝ := 2*(cost1 : ℝ)-(npCost1 : ℝ)
def E2 (a : ℝ) : ℝ := pricedEnvelope .E U eta2 a
def J2 (a : ℝ) : ℝ := pricedEnvelope .J U eta2 a
def line2 (a : ℝ) : ℝ := (cost2 : ℝ)+(price2 : ℝ)*((gapCap : ℝ)-a)
def delta2 : ℝ := (3*(cost2 : ℝ)-(nppCost2 : ℝ))/2

theorem normal1_bound {a : ℝ} (ha : a ∈ physicalDomain U) : E1 a ≤ line1 a := by
  have h := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound normal1_checked
    Classification.CapacityBounds.maxArc_le_gapCap ha
  convert h using 1 <;> norm_num [E1,line1,normal1,cost1,price1,eta1,gapCap]; ring

theorem one_end1 {c a : ℝ} (hc : c ∈ physicalDomain U) (ha : a ∈ physicalDomain U) :
    E1 c+J1 (max c a)/2 ≤ line1 c+line1 a-delta1 := by
  have h := DiskCovering.N23.Lower.Geometry.EarOneEndPriceCertificate.sound np1_checked
    Classification.CapacityBounds.maxArc_le_gapCap hc ha
  convert h using 1 <;>
    norm_num [E1,J1,line1,delta1,np1,npE1,cost1,npCost1,price1,eta1,gapCap]; ring

theorem normal_ends1 {c : ℝ} (hc : c ∈ physicalDomain U)
    (a : Fin 2 → ℝ) (ha : ∀ j, a j ∈ physicalDomain U) (s : Finset (Fin 2))
    (hs : s.card ≤ 1) :
    E1 c+(∑ j ∈ s, J1 (max c (a j))/2) ≤
      line1 c+(∑ j ∈ s, line1 (a j))-(s.card : ℝ)*delta1 := by
  by_cases he : s = ∅
  · simp only [he,Finset.sum_empty,Finset.card_empty,Nat.cast_zero,zero_mul,sub_zero,add_zero]
    exact normal1_bound hc
  · obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr he
    have hs' : s = {j} := by
      ext k
      constructor
      · intro hk
        exact Finset.mem_singleton.mpr (Finset.card_le_one.mp hs k hk j hj)
      · intro hk
        simpa only [Finset.mem_singleton.mp hk] using hj
    rw [hs']
    simpa using one_end1 hc (ha j)

theorem normal2_bound {a : ℝ} (ha : a ∈ physicalDomain U) : E2 a ≤ line2 a := by
  have h := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound normal2_checked
    Classification.CapacityBounds.maxArc_le_gapCap ha
  convert h using 1 <;> norm_num [E2,line2,normal2,cost2,price2,eta2,gapCap]; ring

theorem two_ends2 {c a b : ℝ}
    (hc : c ∈ physicalDomain U) (ha : a ∈ physicalDomain U) (hb : b ∈ physicalDomain U) :
    E2 c+(J2 (max c a)+J2 (max c b))/2 ≤
      line2 c+line2 a+line2 b-2*delta2 := by
  have h := DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate.sound npp2_checked
    Classification.CapacityBounds.maxArc_le_gapCap hc ha hb
  convert h using 1 <;>
    norm_num [E2,J2,line2,delta2,npp2,nppE2,cost2,nppCost2,price2,eta2,gapCap]; ring

theorem one_end2 {c a : ℝ} (hc : c ∈ physicalDomain U) (ha : a ∈ physicalDomain U) :
    E2 c+J2 (max c a)/2 ≤ line2 c+line2 a-delta2 := by
  have h₀ := normal2_bound hc
  have h₂ := two_ends2 hc ha ha
  linarith only [h₀,h₂]

theorem normal_ends2 {c : ℝ} (hc : c ∈ physicalDomain U)
    (a : Fin 2 → ℝ) (ha : ∀ j, a j ∈ physicalDomain U) (s : Finset (Fin 2)) :
    E2 c+(∑ j ∈ s, J2 (max c (a j))/2) ≤
      line2 c+(∑ j ∈ s, line2 (a j))-(s.card : ℝ)*delta2 := by
  by_cases h₀ : (0 : Fin 2) ∈ s <;> by_cases h₁ : (1 : Fin 2) ∈ s
  · have he : s = {0,1} := by
      ext j
      fin_cases j <;> simp [h₀,h₁]
    rw [he,Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1),
      Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1),
      Finset.card_pair (by decide : (0 : Fin 2) ≠ 1)]
    norm_num only [Nat.cast_ofNat]
    linarith only [two_ends2 hc (ha 0) (ha 1)]
  · have he : s = {0} := by
      ext j
      fin_cases j <;> simp [h₀,h₁]
    rw [he]
    simpa using one_end2 hc (ha 0)
  · have he : s = {1} := by
      ext j
      fin_cases j <;> simp [h₀,h₁]
    rw [he]
    simpa using one_end2 hc (ha 1)
  · have he : s = ∅ := by
      ext j
      fin_cases j <;> simp [h₀,h₁]
    rw [he]
    simpa using normal2_bound hc

theorem normal3_bound {a u : ℝ} (ha : a ∈ physicalDomain U)
    (hu : u ∈ Set.Icc (0 : ℝ) (1/2)) :
    chordCapacity .E U a u ≤ (normalCost3 : ℝ)+(price3 : ℝ)*((gapCap : ℝ)-a) := by
  have he := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound normal3_checked
    Classification.CapacityBounds.maxArc_le_gapCap ha
  have hm := DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .E ha
    (by norm_num : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (3/10)) hu
  have he' : pricedEnvelope .E U 0 a ≤ (normalCost3 : ℝ)+(price3 : ℝ)*((gapCap : ℝ)-a) := by
    convert he using 1 <;> norm_num [normal3,normalCost3,price3,gapCap]; ring
  simpa only [zero_mul,sub_zero] using hm.trans he'

theorem patch3_bound {a u : ℝ} (ha : a ∈ physicalDomain U)
    (hu : u ∈ Set.Icc (0 : ℝ) (1/2)) :
    chordCapacity .J U a u/2 ≤ (patchCost3 : ℝ)+(price3 : ℝ)*((gapCap : ℝ)-a) := by
  have he := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound patch3_checked
    Classification.CapacityBounds.maxArc_le_gapCap ha
  have hm := DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .J ha
    (by norm_num : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (3/10)) hu
  have he' : pricedEnvelope .J U 0 a ≤ 2*((patchCost3 : ℝ)+(price3 : ℝ)*((gapCap : ℝ)-a)) := by
    convert he using 1 <;> norm_num [patch3,patchCost3,price3,gapCap]; ring
  simp only [zero_mul,sub_zero] at hm
  linarith only [hm,he']

theorem no_patch_budget : 7*(cost1 : ℝ)+(price1 : ℝ)*(14*(gapCap : ℝ)-1)+2*(eta1 : ℝ)<1 := by
  norm_num [cost1,price1,eta1,gapCap]

theorem one_patch_budget :
    7*(cost1 : ℝ)-2*delta1+(price1 : ℝ)*(14*(gapCap : ℝ)-1)+2*(eta1 : ℝ)<1 := by
  norm_num [delta1,cost1,npCost1,price1,eta1,gapCap]

theorem two_patch_budget :
    7*(cost2 : ℝ)-4*delta2+(price2 : ℝ)*(14*(gapCap : ℝ)-1)+2*(eta2 : ℝ)<1 := by
  norm_num [delta2,cost2,nppCost2,price2,eta2,gapCap]

theorem three_patch_budget :
    (normalCost3 : ℝ)+6*(patchCost3 : ℝ)+(price3 : ℝ)*(14*(gapCap : ℝ)-1)<1 := by
  norm_num [normalCost3,patchCost3,price3,gapCap]

end
end DiskCovering.N23.Lower.Geometry.EarSevenPrice
