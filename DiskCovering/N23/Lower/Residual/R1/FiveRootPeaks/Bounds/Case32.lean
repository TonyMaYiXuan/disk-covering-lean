module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Checks.Case32
public import DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.ValueChecks.Case32
public import DiskCovering.N23.Lower.Residual.R1.FiveRootPeakMonotonicity

@[expose] public section

/-! The fixed cut 32: complete continuous upper bounds derived
from the exact root cover, derivative identities, and value gates. -/
namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Bounds.Case32
open Checks.Case32 (far_cover_checked far_cover_nonempty near_cover_checked near_cover_nonempty)
open ValueChecks.Case32 (ceiling_checked far_endpoint_checked far_values_checked near_values_checked shallow_bounds_checked)
open Data.Case32 (shallowHi shallowLo)
open Values.Case32 (farCeiling nearCeiling)
open DiskCovering.N23.Lower.Residual.R1.FiveRootPeakSource DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSound DiskCovering.N23.Lower.Residual.R1.FiveRootPeakCalculus DiskCovering.N23.Lower.Residual.R1.FiveRootPeakMonotonicity
noncomputable section

theorem near_bound {t : ℝ}
    (ht : t ∈ Set.Icc (lowerEndpoint : ℝ) ((shallowHi : ℝ)+2)) :
    near (shallowHi : ℝ) t ≤ (nearCeiling : ℝ) := by
  apply near_global_upper
    ⟨shallow_bounds_checked.1.trans shallow_bounds_checked.2.1,
      shallow_bounds_checked.2.2⟩
    near_cover_checked near_cover_nonempty near_values_checked
  simpa only [Rat.cast_add,Rat.cast_ofNat] using ht

theorem far_bound {t : ℝ}
    (ht : t ∈ Set.Icc (lowerEndpoint : ℝ)
      (Real.sqrt ((comparisonScale : ℝ)^2-1))) :
    far (shallowLo : ℝ) t ≤ (farCeiling : ℝ) := by
  have hs : (1 : ℚ) ≤ shallowLo ∧ shallowLo ≤ 3/2 :=
    ⟨shallow_bounds_checked.1,
      shallow_bounds_checked.2.1.trans shallow_bounds_checked.2.2⟩
  have hu := far_endpoint_upper ⟨far_endpoint_checked.1,far_endpoint_checked.2.2⟩
  exact far_global_upper hs far_endpoint_checked.2.1
    far_cover_checked far_cover_nonempty far_values_checked ⟨ht.1,ht.2.trans hu⟩

theorem combined_bound {t u : ℝ}
    (ht : t ∈ Set.Icc (lowerEndpoint : ℝ) ((shallowHi : ℝ)+2))
    (hu : u ∈ Set.Icc (lowerEndpoint : ℝ)
      (Real.sqrt ((comparisonScale : ℝ)^2-1))) :
    (constantPrice : ℝ)+near (shallowHi : ℝ) t+far (shallowLo : ℝ) u < 99984/100000 := by
  have hn := near_bound ht
  have hf := far_bound hu
  have hc : (constantPrice : ℝ)+(nearCeiling : ℝ)+(farCeiling : ℝ) < 99984/100000 := by
    have hcast := (Rat.cast_lt (K:=ℝ)).mpr ceiling_checked
    norm_num only [Rat.cast_add, Rat.cast_div, Rat.cast_ofNat] at hcast ⊢
    exact hcast
  linarith only [hn,hf,hc]

theorem shared_radius_bound {s t u : ℝ}
    (hs : s ∈ Set.Icc (shallowLo : ℝ) (shallowHi : ℝ))
    (ht : t ∈ Set.Icc (lowerEndpoint : ℝ) (s+2))
    (hu : u ∈ Set.Icc (lowerEndpoint : ℝ)
      (Real.sqrt ((comparisonScale : ℝ)^2-1))) :
    (constantPrice : ℝ)+near s t+far s u < 99984/100000 := by
  have hbox : (1 : ℝ) ≤ shallowLo ∧ (shallowLo : ℝ) ≤ shallowHi ∧
      (shallowHi : ℝ) ≤ 3/2 := by
    obtain ⟨hlo, hmid, hhi⟩ := shallow_bounds_checked
    refine ⟨by exact_mod_cast hlo, (Rat.cast_le (K:=ℝ)).mpr hmid, ?_⟩
    have hcast := (Rat.cast_le (K:=ℝ)).mpr hhi
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at hcast
    exact hcast
  have hsR : s ∈ Set.Icc (1 : ℝ) (3/2) :=
    ⟨hbox.1.trans hs.1,hs.2.trans hbox.2.2⟩
  have hn := near_monotone_shallow hsR
    ⟨hbox.1.trans hbox.2.1,hbox.2.2⟩ hs.2 ht
  have hf := far_antitone_shallow
    ⟨hbox.1,hbox.2.1.trans hbox.2.2⟩ hsR hs.1 hu
  have hc := combined_bound ⟨ht.1,ht.2.trans (add_le_add_left hs.2 2)⟩ hu
  linarith only [hn,hf,hc]

end
end DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Bounds.Case32
