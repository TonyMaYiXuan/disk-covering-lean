module

public import DiskCovering.N23.Lower.Geometry.EarMixedPriceInput
public import DiskCovering.N23.Lower.Classification.CapacityBounds

@[expose] public section

namespace DiskCovering.N23.Lower.Geometry.EarMixedPrice
open Root (U gapCap)
open Energy.SupportCapacity DiskCovering.N23.Lower.Geometry.EarMixedPriceInput
open scoped BigOperators
noncomputable section

def E (a : ℝ) : ℝ := pricedEnvelope .E U eta a
def J (a : ℝ) : ℝ := pricedEnvelope .J U eta a
def line (a : ℝ) : ℝ := (cost : ℝ)+(price : ℝ)*((gapCap : ℝ)-a)

theorem normal_bound {a : ℝ} (ha : a ∈ physicalDomain U) : E a ≤ line a := by
  have h := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound normal_checked
    Classification.CapacityBounds.maxArc_le_gapCap ha
  convert h using 1 <;>
    norm_num [E,line,normal,cost,price,eta,gapCap]; ring

theorem patch_bound {a : ℝ} (ha : a ∈ physicalDomain U) : J a ≤ 2*line a := by
  have h := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound patch_checked
    Classification.CapacityBounds.maxArc_le_gapCap ha
  convert h using 1 <;>
    norm_num [J,line,patch,cost,price,eta,gapCap]; ring

theorem normal_two_ends {c a b : ℝ}
    (hc : c ∈ physicalDomain U) (ha : a ∈ physicalDomain U) (hb : b ∈ physicalDomain U) :
    E c+(J (max c a)+J (max c b))/2 ≤
      line c+line a+line b-2*(discount : ℝ) := by
  have h := DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate.sound mixed_checked
    Classification.CapacityBounds.maxArc_le_gapCap hc ha hb
  convert h using 1 <;>
    norm_num [E,J,line,mixed,mixedE,cost,price,eta,discount,gapCap]; ring

theorem normal_one_end {c a : ℝ}
    (hc : c ∈ physicalDomain U) (ha : a ∈ physicalDomain U) :
    E c+J (max c a)/2 ≤ line c+line a-(discount : ℝ) := by
  have h₀ := normal_bound hc
  have h₂ := normal_two_ends hc ha ha
  linarith only [h₀,h₂]

theorem patch_pair {a b : ℝ} (ha : a ∈ physicalDomain U) (hb : b ∈ physicalDomain U) :
    J (max a b) ≤ line a+line b := by
  have h := patch_bound (DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate.max_physical ha hb)
  have hq : (0 : ℝ) ≤ (price : ℝ) := by norm_num [price]
  have h₀ := mul_le_mul_of_nonneg_left (le_max_left a b) hq
  have h₁ := mul_le_mul_of_nonneg_left (le_max_right a b) hq
  unfold line at *
  nlinarith only [h,h₀,h₁]

/-- All four subsets of the two physical endpoints, with the discount
paid once per attached patch end. This is finite arity, not ear-tree
enumeration. -/
theorem normal_ends {c : ℝ} (hc : c ∈ physicalDomain U)
    (a : Fin 2 → ℝ) (ha : ∀ j, a j ∈ physicalDomain U) (s : Finset (Fin 2)) :
    E c+(∑ j ∈ s, J (max c (a j))/2) ≤
      line c+(∑ j ∈ s, line (a j))-(s.card : ℝ)*(discount : ℝ) := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0,1} := by decide +kernel
  have hs : s = (if (0 : Fin 2) ∈ s then {0} else ∅) ∪
      (if (1 : Fin 2) ∈ s then {1} else ∅) := by
    ext j
    fin_cases j <;> by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s <;>
      simp [h0, h1]
  by_cases h₀ : (0 : Fin 2) ∈ s <;> by_cases h₁ : (1 : Fin 2) ∈ s
  · have he : s = {0,1} := by simpa only [h₀,h₁,ite_true,Finset.singleton_union] using hs
    rw [he]
    simp only [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1),
      Finset.card_pair (by decide : (0 : Fin 2) ≠ 1),Nat.cast_ofNat,← add_div]
    linarith only [normal_two_ends hc (ha 0) (ha 1)]
  · have he : s = {0} := by simpa only [h₀,h₁,ite_true,ite_false,Finset.union_empty] using hs
    rw [he]
    simpa using normal_one_end hc (ha 0)
  · have he : s = {1} := by simpa only [h₀,h₁,ite_true,ite_false,Finset.empty_union] using hs
    rw [he]
    simpa using normal_one_end hc (ha 1)
  · have he : s = ∅ := by simpa only [h₀,h₁,ite_false,Finset.union_empty] using hs
    rw [he]
    simpa using normal_bound hc

theorem budget_strict :
    9*(cost : ℝ)-2*(discount : ℝ)+(price : ℝ)*(13*(gapCap : ℝ)-1)+2*(eta : ℝ) < 1 := by
  norm_num [cost,discount,price,eta,gapCap]

theorem wheel_bound {a u : ℝ} (ha : a ∈ physicalDomain U)
    (hu : u ∈ Set.Icc (0 : ℝ) (1/2)) :
    chordCapacity .E U a u ≤ (wheelCost : ℝ)+
      (wheelPrice : ℝ)*((gapCap : ℝ)-a)+(wheelEta : ℝ)*u := by
  have he := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound wheel_checked
    Classification.CapacityBounds.maxArc_le_gapCap ha
  have hm := DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .E ha
    (by norm_num [wheelEta] : (wheelEta : ℝ) ∈ Set.Icc (0 : ℝ) (3/10)) hu
  have he' : pricedEnvelope .E U (wheelEta : ℝ) a ≤ (wheelCost : ℝ)+
      (wheelPrice : ℝ)*((gapCap : ℝ)-a) := by
    convert he using 1 <;> norm_num [wheel,wheelEta,wheelPrice,wheelCost,gapCap]; ring
  linarith only [he',hm]

theorem wheel_budget_strict :
    9*(wheelCost : ℝ)+(wheelPrice : ℝ)*(13*(gapCap : ℝ)-1)+2*(wheelEta : ℝ) < 1 := by
  norm_num [wheelCost,wheelPrice,wheelEta,gapCap]

end
end DiskCovering.N23.Lower.Geometry.EarMixedPrice
