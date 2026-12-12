module

public import DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice

@[expose] public section

/-! The three original arc resources and the original root-phase demand
contradict the fixed scalar supports. This module contains only their
linear accounting; the actual owner windows are bound in R2. -/
namespace DiskCovering.N23.Lower.Geometry.FourFanSingleCapExclusion
open Root (U gapCap)
open Energy.SupportCapacity DiskCovering.N23.Lower.Geometry.SharedEarShadow DiskCovering.N23.Lower.Geometry.FourFanSingleCapData DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound
noncomputable section

theorem sevenShort {a b c d₀ d₁ d₂ d₃ δ : ℝ}
    (ha : a∈physicalDomain U)
    (hb : b∈physicalDomain U)
    (hc : c∈physicalDomain U)
    (hd₀ : d₀∈physicalDomain U)
    (hd₁ : d₁∈physicalDomain U)
    (hd₂ : d₂∈physicalDomain U)
    (hd₃ : d₃∈physicalDomain U)
    (hdemand : 1≤pricedEnvelope .E U (123 / 1000) a+pricedEnvelope .E U (123 / 1000) b+pricedEnvelope .E U (123 / 1000) c+pricedEnvelope .E U (123 / 1000) d₀+pricedEnvelope .E U (123 / 1000) d₁+pricedEnvelope .E U (123 / 1000) d₂+pricedEnvelope .E U (123 / 1000) d₃+((123 / 500) : ℝ))
    (h₁ : 1≤a+δ+(d₀+d₁+d₂+d₃)+(5 : ℝ)*gapCap)
    (h₂ : 1≤cap a+cap b+c+(d₀+d₁+d₂+d₃)+(7 : ℝ)*gapCap)
    (h₃ : 1≤cap a+cap b+δ+(d₀+d₁+d₂+d₃)+(4 : ℝ)*gapCap)
    (hδ : δ≤((263 / 1000) : ℝ)) : False := by
  have ht0:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sevenShort0 ha
  have ht1:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sevenShort1 hb
  have ht2:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sevenShort2 hc
  have ht3:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sevenShort3 hd₀
  have ht4:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sevenShort4 hd₁
  have ht5:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sevenShort4 hd₂
  have ht6:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sevenShort4 hd₃
  have hc:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sevenShort_budget
  norm_num only [gapCap,Rat.cast_div,Rat.cast_ofNat] at h₁ h₂ h₃
  linarith only [hdemand,h₁,h₂,h₃,hc,ht0,ht1,ht2,ht3,ht4,ht5,ht6,hδ]

theorem sevenLong {a b c d₀ d₁ d₂ d₃ δ : ℝ}
    (ha : a∈physicalDomain U)
    (hb : b∈physicalDomain U)
    (hc : c∈physicalDomain U)
    (hd₀ : d₀∈physicalDomain U)
    (hd₁ : d₁∈physicalDomain U)
    (hd₂ : d₂∈physicalDomain U)
    (hd₃ : d₃∈physicalDomain U)
    (hdemand : 1≤pricedEnvelope .E U (39 / 200) a+DiskCovering.N23.Lower.Geometry.TallFanPhase.mixedNormal tallPhase.intercept b+DiskCovering.N23.Lower.Geometry.TallFanPhase.mixedNormal tallPhase.intercept c+pricedEnvelope .E U (39 / 200) d₀+pricedEnvelope .E U (39 / 200) d₁+pricedEnvelope .E U (39 / 200) d₂+pricedEnvelope .E U (39 / 200) d₃+((39 / 100) : ℝ))
    (h₁ : 1≤a+δ+(d₀+d₁+d₂+d₃)+(5 : ℝ)*gapCap)
    (h₂ : 1≤cap a+cap b+c+(d₀+d₁+d₂+d₃)+(7 : ℝ)*gapCap)
    (h₃ : 1≤cap a+cap b+δ+(d₀+d₁+d₂+d₃)+(4 : ℝ)*gapCap)
    (hδ : δ≤((27 / 100) : ℝ)) : False := by
  have ht0:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sevenLong0 ha
  have ht1:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sevenLong1 hb
  have ht2:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sevenLong2 hc
  have ht3:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sevenLong3 hd₀
  have ht4:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sevenLong4 hd₁
  have ht5:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sevenLong4 hd₂
  have ht6:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sevenLong4 hd₃
  have hc:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sevenLong_budget
  norm_num only [gapCap,Rat.cast_div,Rat.cast_ofNat] at h₁ h₂ h₃
  linarith only [hdemand,h₁,h₂,h₃,hc,ht0,ht1,ht2,ht3,ht4,ht5,ht6,hδ]

theorem sixCap {a b c d₀ d₁ d₂ d₃ δ : ℝ}
    (ha : a∈physicalDomain U)
    (hb : b∈physicalDomain U)
    (hc : c∈physicalDomain U)
    (hd₀ : d₀∈physicalDomain U)
    (hd₁ : d₁∈physicalDomain U)
    (hd₂ : d₂∈physicalDomain U)
    (hd₃ : d₃∈physicalDomain U)
    (hdemand : 1≤DiskCovering.N23.Lower.Geometry.SharedEarShadow.port a+DiskCovering.N23.Lower.Geometry.SharedEarShadow.port b+pricedEnvelope .E U (3 / 50) c+pricedEnvelope .E U (3 / 50) d₀+pricedEnvelope .E U (3 / 50) d₁+pricedEnvelope .E U (3 / 50) d₂+pricedEnvelope .E U (3 / 50) d₃+((2379 / 25600) : ℝ))
    (h₁ : 1≤a+δ+(d₀+d₁+d₂+d₃)+(5 : ℝ)*gapCap)
    (h₂ : 1≤cap a+cap b+c+(d₀+d₁+d₂+d₃)+(7 : ℝ)*gapCap)
    (h₃ : 1≤cap a+cap b+δ+(d₀+d₁+d₂+d₃)+(4 : ℝ)*gapCap)
    (hδ : δ≤((27 / 100) : ℝ)) : False := by
  have ht0:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sixCap0 ha
  have ht1:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sixCap1 hb
  have ht2:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sixCap2 hc
  have ht3:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sixCap3 hd₀
  have ht4:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sixCap4 hd₁
  have ht5:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sixCap4 hd₂
  have ht6:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sixCap4 hd₃
  have hc:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sixCap_budget
  norm_num only [gapCap,Rat.cast_div,Rat.cast_ofNat] at h₁ h₂ h₃
  linarith only [hdemand,h₁,h₂,h₃,hc,ht0,ht1,ht2,ht3,ht4,ht5,ht6,hδ]

theorem sixOutside {a b c d₀ d₁ d₂ d₃ δ : ℝ}
    (ha : a∈physicalDomain U)
    (hb : b∈physicalDomain U)
    (hc : c∈physicalDomain U)
    (hd₀ : d₀∈physicalDomain U)
    (hd₁ : d₁∈physicalDomain U)
    (hd₂ : d₂∈physicalDomain U)
    (hd₃ : d₃∈physicalDomain U)
    (hdemand : 1≤DiskCovering.N23.Lower.Geometry.SharedEarShadow.port a+pricedEnvelope .E U (3 / 50) b+pricedEnvelope .E U (3 / 50) c+DiskCovering.N23.Lower.Geometry.SharedEarShadow.port d₀+pricedEnvelope .E U (3 / 50) d₁+pricedEnvelope .E U (3 / 50) d₂+pricedEnvelope .E U (3 / 50) d₃+((2379 / 25600) : ℝ))
    (h₁ : 1≤a+δ+(d₀+d₁+d₂+d₃)+(5 : ℝ)*gapCap)
    (h₂ : 1≤cap a+cap b+c+(d₀+d₁+d₂+d₃)+(7 : ℝ)*gapCap)
    (_h₃ : 1≤cap a+cap b+δ+(d₀+d₁+d₂+d₃)+(4 : ℝ)*gapCap)
    (hδ : δ≤((27 / 100) : ℝ)) : False := by
  have ht0:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sixOutside0 ha
  have ht1:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sixOutside1 hb
  have ht2:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sixOutside2 hc
  have ht3:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sixOutside3 hd₀
  have ht4:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sixOutside4 hd₁
  have ht5:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sixOutside4 hd₂
  have ht6:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sixOutside4 hd₃
  have hc:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sixOutside_budget
  norm_num only [gapCap,Rat.cast_div,Rat.cast_ofNat] at h₁ h₂ _h₃
  linarith only [hdemand,h₁,h₂,_h₃,hc,ht0,ht1,ht2,ht3,ht4,ht5,ht6,hδ]

theorem sixTipShort {a b c d₀ d₁ d₂ d₃ δ : ℝ}
    (ha : a∈physicalDomain U)
    (hb : b∈physicalDomain U)
    (hc : c∈physicalDomain U)
    (hd₀ : d₀∈physicalDomain U)
    (hd₁ : d₁∈physicalDomain U)
    (hd₂ : d₂∈physicalDomain U)
    (hd₃ : d₃∈physicalDomain U)
    (hdemand : 1≤pricedEnvelope .E U (3 / 50) a+DiskCovering.N23.Lower.Geometry.SharedEarShadow.port b+DiskCovering.N23.Lower.Geometry.SharedEarShadow.port c+pricedEnvelope .E U (3 / 50) d₀+pricedEnvelope .E U (3 / 50) d₁+pricedEnvelope .E U (3 / 50) d₂+pricedEnvelope .E U (3 / 50) d₃+((2379 / 25600) : ℝ))
    (h₁ : 1≤a+δ+(d₀+d₁+d₂+d₃)+(5 : ℝ)*gapCap)
    (h₂ : 1≤cap a+cap b+c+(d₀+d₁+d₂+d₃)+(7 : ℝ)*gapCap)
    (h₃ : 1≤cap a+cap b+δ+(d₀+d₁+d₂+d₃)+(4 : ℝ)*gapCap)
    (hδ : δ≤((263 / 1000) : ℝ)) : False := by
  have ht0:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sixTipShort0 ha
  have ht1:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sixTipShort1 hb
  have ht2:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sixTipShort2 hc
  have ht3:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sixTipShort3 hd₀
  have ht4:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sixTipShort4 hd₁
  have ht5:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sixTipShort4 hd₂
  have ht6:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sixTipShort4 hd₃
  have hc:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sixTipShort_budget
  norm_num only [gapCap,Rat.cast_div,Rat.cast_ofNat] at h₁ h₂ h₃
  linarith only [hdemand,h₁,h₂,h₃,hc,ht0,ht1,ht2,ht3,ht4,ht5,ht6,hδ]

theorem sixTipLong {a b c d₀ d₁ d₂ d₃ δ : ℝ}
    (ha : a∈physicalDomain U)
    (hb : b∈physicalDomain U)
    (hc : c∈physicalDomain U)
    (hd₀ : d₀∈physicalDomain U)
    (hd₁ : d₁∈physicalDomain U)
    (hd₂ : d₂∈physicalDomain U)
    (hd₃ : d₃∈physicalDomain U)
    (hdemand : 1≤pricedEnvelope .E U (3 / 50) a+DiskCovering.N23.Lower.Geometry.TallFanPhase.tallPort b+DiskCovering.N23.Lower.Geometry.TallFanPhase.tallPort c+pricedEnvelope .E U (3 / 50) d₀+pricedEnvelope .E U (3 / 50) d₁+pricedEnvelope .E U (3 / 50) d₂+pricedEnvelope .E U (3 / 50) d₃+((2379 / 25600) : ℝ))
    (h₁ : 1≤a+δ+(d₀+d₁+d₂+d₃)+(5 : ℝ)*gapCap)
    (h₂ : 1≤cap a+cap b+c+(d₀+d₁+d₂+d₃)+(7 : ℝ)*gapCap)
    (h₃ : 1≤cap a+cap b+δ+(d₀+d₁+d₂+d₃)+(4 : ℝ)*gapCap)
    (hδ : δ≤((27 / 100) : ℝ)) : False := by
  have ht0:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sixTipLong0 ha
  have ht1:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sixTipLong1 hb
  have ht2:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sixTipLong2 hc
  have ht3:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sixTipLong3 hd₀
  have ht4:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sixTipLong4 hd₁
  have ht5:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sixTipLong4 hd₂
  have ht6:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sixTipLong4 hd₃
  have hc:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.sixTipLong_budget
  norm_num only [gapCap,Rat.cast_div,Rat.cast_ofNat] at h₁ h₂ h₃
  linarith only [hdemand,h₁,h₂,h₃,hc,ht0,ht1,ht2,ht3,ht4,ht5,ht6,hδ]

end
end DiskCovering.N23.Lower.Geometry.FourFanSingleCapExclusion
