module

public import DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice

@[expose] public section

/-! The three original arc resources and the original root-phase demand
contradict the fixed scalar supports. This module contains only their
linear accounting; the actual owner windows are bound in R2. -/
namespace DiskCovering.N23.Geometry.FourFanSingleCapExclusion
open SupportCapacity SharedEarShadow FourFanSingleCapData SharedCapPhasePriceSound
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
  have ht0:=FourFanSingleCapPrice.sevenShort0 ha
  have ht1:=FourFanSingleCapPrice.sevenShort1 hb
  have ht2:=FourFanSingleCapPrice.sevenShort2 hc
  have ht3:=FourFanSingleCapPrice.sevenShort3 hd₀
  have ht4:=FourFanSingleCapPrice.sevenShort4 hd₁
  have ht5:=FourFanSingleCapPrice.sevenShort4 hd₂
  have ht6:=FourFanSingleCapPrice.sevenShort4 hd₃
  have hc:=FourFanSingleCapPrice.sevenShort_budget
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
    (hdemand : 1≤pricedEnvelope .E U (39 / 200) a+TallFanPhase.mixedNormal tallPhase.intercept b+TallFanPhase.mixedNormal tallPhase.intercept c+pricedEnvelope .E U (39 / 200) d₀+pricedEnvelope .E U (39 / 200) d₁+pricedEnvelope .E U (39 / 200) d₂+pricedEnvelope .E U (39 / 200) d₃+((39 / 100) : ℝ))
    (h₁ : 1≤a+δ+(d₀+d₁+d₂+d₃)+(5 : ℝ)*gapCap)
    (h₂ : 1≤cap a+cap b+c+(d₀+d₁+d₂+d₃)+(7 : ℝ)*gapCap)
    (h₃ : 1≤cap a+cap b+δ+(d₀+d₁+d₂+d₃)+(4 : ℝ)*gapCap)
    (hδ : δ≤((27 / 100) : ℝ)) : False := by
  have ht0:=FourFanSingleCapPrice.sevenLong0 ha
  have ht1:=FourFanSingleCapPrice.sevenLong1 hb
  have ht2:=FourFanSingleCapPrice.sevenLong2 hc
  have ht3:=FourFanSingleCapPrice.sevenLong3 hd₀
  have ht4:=FourFanSingleCapPrice.sevenLong4 hd₁
  have ht5:=FourFanSingleCapPrice.sevenLong4 hd₂
  have ht6:=FourFanSingleCapPrice.sevenLong4 hd₃
  have hc:=FourFanSingleCapPrice.sevenLong_budget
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
    (hdemand : 1≤SharedEarShadow.port a+SharedEarShadow.port b+pricedEnvelope .E U (3 / 50) c+pricedEnvelope .E U (3 / 50) d₀+pricedEnvelope .E U (3 / 50) d₁+pricedEnvelope .E U (3 / 50) d₂+pricedEnvelope .E U (3 / 50) d₃+((2379 / 25600) : ℝ))
    (h₁ : 1≤a+δ+(d₀+d₁+d₂+d₃)+(5 : ℝ)*gapCap)
    (h₂ : 1≤cap a+cap b+c+(d₀+d₁+d₂+d₃)+(7 : ℝ)*gapCap)
    (h₃ : 1≤cap a+cap b+δ+(d₀+d₁+d₂+d₃)+(4 : ℝ)*gapCap)
    (hδ : δ≤((27 / 100) : ℝ)) : False := by
  have ht0:=FourFanSingleCapPrice.sixCap0 ha
  have ht1:=FourFanSingleCapPrice.sixCap1 hb
  have ht2:=FourFanSingleCapPrice.sixCap2 hc
  have ht3:=FourFanSingleCapPrice.sixCap3 hd₀
  have ht4:=FourFanSingleCapPrice.sixCap4 hd₁
  have ht5:=FourFanSingleCapPrice.sixCap4 hd₂
  have ht6:=FourFanSingleCapPrice.sixCap4 hd₃
  have hc:=FourFanSingleCapPrice.sixCap_budget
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
    (hdemand : 1≤SharedEarShadow.port a+pricedEnvelope .E U (3 / 50) b+pricedEnvelope .E U (3 / 50) c+SharedEarShadow.port d₀+pricedEnvelope .E U (3 / 50) d₁+pricedEnvelope .E U (3 / 50) d₂+pricedEnvelope .E U (3 / 50) d₃+((2379 / 25600) : ℝ))
    (h₁ : 1≤a+δ+(d₀+d₁+d₂+d₃)+(5 : ℝ)*gapCap)
    (h₂ : 1≤cap a+cap b+c+(d₀+d₁+d₂+d₃)+(7 : ℝ)*gapCap)
    (_h₃ : 1≤cap a+cap b+δ+(d₀+d₁+d₂+d₃)+(4 : ℝ)*gapCap)
    (hδ : δ≤((27 / 100) : ℝ)) : False := by
  have ht0:=FourFanSingleCapPrice.sixOutside0 ha
  have ht1:=FourFanSingleCapPrice.sixOutside1 hb
  have ht2:=FourFanSingleCapPrice.sixOutside2 hc
  have ht3:=FourFanSingleCapPrice.sixOutside3 hd₀
  have ht4:=FourFanSingleCapPrice.sixOutside4 hd₁
  have ht5:=FourFanSingleCapPrice.sixOutside4 hd₂
  have ht6:=FourFanSingleCapPrice.sixOutside4 hd₃
  have hc:=FourFanSingleCapPrice.sixOutside_budget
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
    (hdemand : 1≤pricedEnvelope .E U (3 / 50) a+SharedEarShadow.port b+SharedEarShadow.port c+pricedEnvelope .E U (3 / 50) d₀+pricedEnvelope .E U (3 / 50) d₁+pricedEnvelope .E U (3 / 50) d₂+pricedEnvelope .E U (3 / 50) d₃+((2379 / 25600) : ℝ))
    (h₁ : 1≤a+δ+(d₀+d₁+d₂+d₃)+(5 : ℝ)*gapCap)
    (h₂ : 1≤cap a+cap b+c+(d₀+d₁+d₂+d₃)+(7 : ℝ)*gapCap)
    (h₃ : 1≤cap a+cap b+δ+(d₀+d₁+d₂+d₃)+(4 : ℝ)*gapCap)
    (hδ : δ≤((263 / 1000) : ℝ)) : False := by
  have ht0:=FourFanSingleCapPrice.sixTipShort0 ha
  have ht1:=FourFanSingleCapPrice.sixTipShort1 hb
  have ht2:=FourFanSingleCapPrice.sixTipShort2 hc
  have ht3:=FourFanSingleCapPrice.sixTipShort3 hd₀
  have ht4:=FourFanSingleCapPrice.sixTipShort4 hd₁
  have ht5:=FourFanSingleCapPrice.sixTipShort4 hd₂
  have ht6:=FourFanSingleCapPrice.sixTipShort4 hd₃
  have hc:=FourFanSingleCapPrice.sixTipShort_budget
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
    (hdemand : 1≤pricedEnvelope .E U (3 / 50) a+TallFanPhase.tallPort b+TallFanPhase.tallPort c+pricedEnvelope .E U (3 / 50) d₀+pricedEnvelope .E U (3 / 50) d₁+pricedEnvelope .E U (3 / 50) d₂+pricedEnvelope .E U (3 / 50) d₃+((2379 / 25600) : ℝ))
    (h₁ : 1≤a+δ+(d₀+d₁+d₂+d₃)+(5 : ℝ)*gapCap)
    (h₂ : 1≤cap a+cap b+c+(d₀+d₁+d₂+d₃)+(7 : ℝ)*gapCap)
    (h₃ : 1≤cap a+cap b+δ+(d₀+d₁+d₂+d₃)+(4 : ℝ)*gapCap)
    (hδ : δ≤((27 / 100) : ℝ)) : False := by
  have ht0:=FourFanSingleCapPrice.sixTipLong0 ha
  have ht1:=FourFanSingleCapPrice.sixTipLong1 hb
  have ht2:=FourFanSingleCapPrice.sixTipLong2 hc
  have ht3:=FourFanSingleCapPrice.sixTipLong3 hd₀
  have ht4:=FourFanSingleCapPrice.sixTipLong4 hd₁
  have ht5:=FourFanSingleCapPrice.sixTipLong4 hd₂
  have ht6:=FourFanSingleCapPrice.sixTipLong4 hd₃
  have hc:=FourFanSingleCapPrice.sixTipLong_budget
  norm_num only [gapCap,Rat.cast_div,Rat.cast_ofNat] at h₁ h₂ h₃
  linarith only [hdemand,h₁,h₂,h₃,hc,ht0,ht1,ht2,ht3,ht4,ht5,ht6,hδ]

end
end DiskCovering.N23.Geometry.FourFanSingleCapExclusion
