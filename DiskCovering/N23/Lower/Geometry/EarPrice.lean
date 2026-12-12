module

public import DiskCovering.N23.Lower.Geometry.EarPriceInput
public import DiskCovering.N23.Lower.Classification.CapacityBounds

@[expose] public section

namespace DiskCovering.N23.Lower.Geometry.EarPrice
open Root (U gapCap)
open Energy.SupportCapacity DiskCovering.N23.Lower.Geometry.EarPriceInput
noncomputable section

theorem normal_bound {a u : ℝ} (ha : a ∈ physicalDomain U)
    (hu : u ∈ Set.Icc (0 : ℝ) (1/2)) :
    chordCapacity .E U a u ≤ (cost : ℝ)+(price : ℝ)*((gapCap : ℝ)-a)+(eta : ℝ)*u := by
  have h := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.sound normal_checked
    Classification.CapacityBounds.maxArc_le_gapCap ha hu
  convert h using 1 <;>
    norm_num [normal,cost,price,eta,gapCap]; ring

theorem patch_bound {a u : ℝ} (ha : a ∈ physicalDomain U)
    (hu : u ∈ Set.Icc (0 : ℝ) (1/2)) :
    chordCapacity .J U a u / 2 ≤
      (cost : ℝ)+(price : ℝ)*((gapCap : ℝ)-a)+(eta : ℝ)*u/2 := by
  have h := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.sound patch_checked
    Classification.CapacityBounds.maxArc_le_gapCap ha hu
  norm_num [patch,cost,price,eta,gapCap] at h ⊢
  linarith only [h]

theorem eight_budget_strict :
    8*(cost : ℝ)+(price : ℝ)*(13*(gapCap : ℝ)-1)+2*(eta : ℝ) < 1 := by
  norm_num [cost,price,eta,gapCap]

end
end DiskCovering.N23.Lower.Geometry.EarPrice
