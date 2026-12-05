module

public import DiskCovering.N23.Lower.Geometry.AdjacentThreeSingleCapPrice

@[expose] public section

/-! The three original arc resources and the original root-phase demand
contradict the fixed scalar supports. This module contains only their
linear accounting; the actual owner windows are bound in R2. -/
namespace DiskCovering.N23.Geometry.AdjacentThreeSingleCapExclusion
open SupportCapacity SharedEarShadow AdjacentThreeSingleCapData SharedCapPhasePriceSound
noncomputable section

theorem sevenShort {a b z c d₀ d₁ d₂ δ : ℝ}
    (ha : a∈physicalDomain U)
    (hb : b∈physicalDomain U)
    (hz : z∈physicalDomain U)
    (hc : c∈physicalDomain U)
    (hd₀ : d₀∈physicalDomain U)
    (hd₁ : d₁∈physicalDomain U)
    (hd₂ : d₂∈physicalDomain U)
    (hdemand : 1≤pricedEnvelope .E U (60893 / 500000) a+pricedEnvelope .E U (60893 / 500000) b+pricedEnvelope .E U (60893 / 500000) z+pricedEnvelope .E U (60893 / 500000) c+pricedEnvelope .E U (60893 / 500000) d₀+pricedEnvelope .E U (60893 / 500000) d₁+pricedEnvelope .E U (60893 / 500000) d₂+((60893 / 250000) : ℝ))
    (h₁ : 1≤a+δ+(d₀+d₁+d₂)+(4 : ℝ)*gapCap)
    (h₂ : 1≤cap a+cap b+z+c+(d₀+d₁+d₂)+(7 : ℝ)*gapCap)
    (_h₃ : 1≤cap a+cap b+δ+(d₀+d₁+d₂)+(3 : ℝ)*gapCap)
    (hΩ : δ≤AdjacentFanEnvelope.value z)
    (hδ : δ≤(401/1000 : ℝ)) : False := by
  have ht0:=AdjacentThreeSingleCapPrice.sevenShort0 ha
  have ht1:=AdjacentThreeSingleCapPrice.sevenShort1 hb
  have ht2:=AdjacentThreeSingleCapPrice.sevenShort2 hz
  have ht3:=AdjacentThreeSingleCapPrice.sevenShort3 hc
  have ht4:=AdjacentThreeSingleCapPrice.sevenShort4 hd₀
  have ht5:=AdjacentThreeSingleCapPrice.sevenShort5 hd₁
  have ht6:=AdjacentThreeSingleCapPrice.sevenShort5 hd₂
  have hc:=AdjacentThreeSingleCapPrice.sevenShort_budget
  norm_num only [gapCap,Rat.cast_div,Rat.cast_ofNat] at h₁ h₂ _h₃
  linarith only [hdemand,h₁,h₂,_h₃,hc,ht0,ht1,ht2,ht3,ht4,ht5,ht6,hΩ,hδ]

theorem sevenLong {a b z c d₀ d₁ d₂ δ p : ℝ}
    (ha : a∈physicalDomain U)
    (hb : b∈physicalDomain U)
    (hz : z∈physicalDomain U)
    (hc : c∈physicalDomain U)
    (hd₀ : d₀∈physicalDomain U)
    (hd₁ : d₁∈physicalDomain U)
    (hd₂ : d₂∈physicalDomain U)
    (hdemand : 1≤pricedEnvelope .E U (11273 / 80000) a+pricedEnvelope .E U (11273 / 80000) b+pricedEnvelope .E U (1312094743 / 100000000000) z+pricedEnvelope .E U (11273 / 80000) c+pricedEnvelope .E U (11273 / 80000) d₀+pricedEnvelope .E U (11273 / 80000) d₁+pricedEnvelope .E U (11273 / 80000) d₂-((12779155257 / 100000000000) : ℝ)*p+((11273 / 40000) : ℝ))
    (h₁ : 1≤a+δ+(d₀+d₁+d₂)+(4 : ℝ)*gapCap)
    (h₂ : 1≤cap a+cap b+z+c+(d₀+d₁+d₂)+(7 : ℝ)*gapCap)
    (_h₃ : 1≤cap a+cap b+δ+(d₀+d₁+d₂)+(3 : ℝ)*gapCap)
    (_hΩ : δ≤AdjacentFanEnvelope.value z)
    (hδ : δ≤(199219/500000 : ℝ)-(29339/1000000 : ℝ)*(radialT U z-1)+(212423/1000000 : ℝ)*p) : False := by
  have ht0:=AdjacentThreeSingleCapPrice.sevenLong0 ha
  have ht1:=AdjacentThreeSingleCapPrice.sevenLong1 hb
  have ht2:=AdjacentThreeSingleCapPrice.sevenLong2 hz
  have ht3:=AdjacentThreeSingleCapPrice.sevenLong3 hc
  have ht4:=AdjacentThreeSingleCapPrice.sevenLong4 hd₀
  have ht5:=AdjacentThreeSingleCapPrice.sevenLong5 hd₁
  have ht6:=AdjacentThreeSingleCapPrice.sevenLong5 hd₂
  have hc:=AdjacentThreeSingleCapPrice.sevenLong_budget
  norm_num only [gapCap,Rat.cast_div,Rat.cast_ofNat] at h₁ h₂ _h₃
  linarith only [hdemand,h₁,h₂,_h₃,hc,ht0,ht1,ht2,ht3,ht4,ht5,ht6,_hΩ,hδ]

theorem sixCap {a b z c d₀ d₁ d₂ δ : ℝ}
    (ha : a∈physicalDomain U)
    (hb : b∈physicalDomain U)
    (hz : z∈physicalDomain U)
    (hc : c∈physicalDomain U)
    (hd₀ : d₀∈physicalDomain U)
    (hd₁ : d₁∈physicalDomain U)
    (hd₂ : d₂∈physicalDomain U)
    (hdemand : 1≤SharedEarShadow.port a+SharedEarShadow.port b+pricedEnvelope .E U (61 / 1000) z+pricedEnvelope .E U (61 / 1000) c+pricedEnvelope .E U (61 / 1000) d₀+pricedEnvelope .E U (61 / 1000) d₁+pricedEnvelope .E U (61 / 1000) d₂+((580781 / 6144000) : ℝ))
    (h₁ : 1≤a+δ+(d₀+d₁+d₂)+(4 : ℝ)*gapCap)
    (h₂ : 1≤cap a+cap b+z+c+(d₀+d₁+d₂)+(7 : ℝ)*gapCap)
    (_h₃ : 1≤cap a+cap b+δ+(d₀+d₁+d₂)+(3 : ℝ)*gapCap)
    (hΩ : δ≤AdjacentFanEnvelope.value z)
    : False := by
  have ht0:=AdjacentThreeSingleCapPrice.sixCap0 ha
  have ht1:=AdjacentThreeSingleCapPrice.sixCap1 hb
  have ht2:=AdjacentThreeSingleCapPrice.sixCap2 hz
  have ht3:=AdjacentThreeSingleCapPrice.sixCap3 hc
  have ht4:=AdjacentThreeSingleCapPrice.sixCap4 hd₀
  have ht5:=AdjacentThreeSingleCapPrice.sixCap5 hd₁
  have ht6:=AdjacentThreeSingleCapPrice.sixCap5 hd₂
  have hc:=AdjacentThreeSingleCapPrice.sixCap_budget
  norm_num only [gapCap,Rat.cast_div,Rat.cast_ofNat] at h₁ h₂ _h₃
  linarith only [hdemand,h₁,h₂,_h₃,hc,ht0,ht1,ht2,ht3,ht4,ht5,ht6,hΩ]

theorem sixOutside {a b z c d₀ d₁ d₂ δ : ℝ}
    (ha : a∈physicalDomain U)
    (hb : b∈physicalDomain U)
    (hz : z∈physicalDomain U)
    (hc : c∈physicalDomain U)
    (hd₀ : d₀∈physicalDomain U)
    (hd₁ : d₁∈physicalDomain U)
    (hd₂ : d₂∈physicalDomain U)
    (hdemand : 1≤SharedEarShadow.port a+pricedEnvelope .E U (55551 / 1000000) b+pricedEnvelope .E U (55551 / 1000000) z+pricedEnvelope .E U (55551 / 1000000) c+SharedEarShadow.port d₀+pricedEnvelope .E U (55551 / 1000000) d₁+pricedEnvelope .E U (55551 / 1000000) d₂+((35159172267 / 409600000000) : ℝ))
    (h₁ : 1≤a+δ+(d₀+d₁+d₂)+(4 : ℝ)*gapCap)
    (h₂ : 1≤cap a+cap b+z+c+(d₀+d₁+d₂)+(7 : ℝ)*gapCap)
    (_h₃ : 1≤cap a+cap b+δ+(d₀+d₁+d₂)+(3 : ℝ)*gapCap)
    (hΩ : δ≤AdjacentFanEnvelope.value z)
    : False := by
  have ht0:=AdjacentThreeSingleCapPrice.sixOutside0 ha
  have ht1:=AdjacentThreeSingleCapPrice.sixOutside1 hb
  have ht2:=AdjacentThreeSingleCapPrice.sixOutside2 hz
  have ht3:=AdjacentThreeSingleCapPrice.sixOutside3 hc
  have ht4:=AdjacentThreeSingleCapPrice.sixOutside4 hd₀
  have ht5:=AdjacentThreeSingleCapPrice.sixOutside5 hd₁
  have ht6:=AdjacentThreeSingleCapPrice.sixOutside5 hd₂
  have hc:=AdjacentThreeSingleCapPrice.sixOutside_budget
  norm_num only [gapCap,Rat.cast_div,Rat.cast_ofNat] at h₁ h₂ _h₃
  linarith only [hdemand,h₁,h₂,_h₃,hc,ht0,ht1,ht2,ht3,ht4,ht5,ht6,hΩ]

theorem sixTipDeficit {a b z c d₀ d₁ d₂ δ Δ : ℝ}
    (ha : a∈physicalDomain U)
    (hb : b∈physicalDomain U)
    (hz : z∈physicalDomain U)
    (hc : c∈physicalDomain U)
    (hd₀ : d₀∈physicalDomain U)
    (hd₁ : d₁∈physicalDomain U)
    (hd₂ : d₂∈physicalDomain U)
    (hdemand : 1≤pricedEnvelope .E U (61 / 1000) a+SharedEarShadow.port b+SharedEarShadow.port z+pricedEnvelope .E U (61 / 1000) c+pricedEnvelope .E U (61 / 1000) d₀+pricedEnvelope .E U (61 / 1000) d₁+pricedEnvelope .E U (61 / 1000) d₂+((580781 / 6144000) : ℝ))
    (h₁ : 1≤a+δ+(d₀+d₁+d₂)+(4 : ℝ)*gapCap)
    (h₂ : 1≤cap a+cap b+z+c+(d₀+d₁+d₂)+(7 : ℝ)*gapCap-Δ)
    (h₃ : 1≤cap a+cap b+δ+(d₀+d₁+d₂)+(3 : ℝ)*gapCap)
    (hΩ : δ≤AdjacentFanEnvelope.value z)
    (hΔ : (3/1250 : ℝ)≤Δ) : False := by
  have ht0:=AdjacentThreeSingleCapPrice.sixTipDeficit0 ha
  have ht1:=AdjacentThreeSingleCapPrice.sixTipDeficit1 hb
  have ht2:=AdjacentThreeSingleCapPrice.sixTipDeficit2 hz
  have ht3:=AdjacentThreeSingleCapPrice.sixTipDeficit3 hc
  have ht4:=AdjacentThreeSingleCapPrice.sixTipDeficit4 hd₀
  have ht5:=AdjacentThreeSingleCapPrice.sixTipDeficit5 hd₁
  have ht6:=AdjacentThreeSingleCapPrice.sixTipDeficit5 hd₂
  have hc:=AdjacentThreeSingleCapPrice.sixTipDeficit_budget
  norm_num only [gapCap,Rat.cast_div,Rat.cast_ofNat] at h₁ h₂ h₃
  linarith only [hdemand,h₁,h₂,h₃,hc,ht0,ht1,ht2,ht3,ht4,ht5,ht6,hΩ,hΔ]

theorem sixTipTall {a b z c d₀ d₁ d₂ δ : ℝ}
    (ha : a∈physicalDomain U)
    (hb : b∈physicalDomain U)
    (hz : z∈physicalDomain U)
    (hc : c∈physicalDomain U)
    (hd₀ : d₀∈physicalDomain U)
    (hd₁ : d₁∈physicalDomain U)
    (hd₂ : d₂∈physicalDomain U)
    (hdemand : 1≤pricedEnvelope .E U (61 / 1000) a+TallFanPhase.tallPort b+TallFanPhase.tallPort z+pricedEnvelope .E U (61 / 1000) c+pricedEnvelope .E U (61 / 1000) d₀+pricedEnvelope .E U (61 / 1000) d₁+pricedEnvelope .E U (61 / 1000) d₂+((580781 / 6144000) : ℝ))
    (h₁ : 1≤a+δ+(d₀+d₁+d₂)+(4 : ℝ)*gapCap)
    (h₂ : 1≤cap a+cap b+z+c+(d₀+d₁+d₂)+(7 : ℝ)*gapCap)
    (h₃ : 1≤cap a+cap b+δ+(d₀+d₁+d₂)+(3 : ℝ)*gapCap)
    (hΩ : δ≤AdjacentFanEnvelope.value z)
    : False := by
  have ht0:=AdjacentThreeSingleCapPrice.sixTipTall0 ha
  have ht1:=AdjacentThreeSingleCapPrice.sixTipTall1 hb
  have ht2:=AdjacentThreeSingleCapPrice.sixTipTall2 hz
  have ht3:=AdjacentThreeSingleCapPrice.sixTipTall3 hc
  have ht4:=AdjacentThreeSingleCapPrice.sixTipTall4 hd₀
  have ht5:=AdjacentThreeSingleCapPrice.sixTipTall5 hd₁
  have ht6:=AdjacentThreeSingleCapPrice.sixTipTall5 hd₂
  have hc:=AdjacentThreeSingleCapPrice.sixTipTall_budget
  norm_num only [gapCap,Rat.cast_div,Rat.cast_ofNat] at h₁ h₂ h₃
  linarith only [hdemand,h₁,h₂,h₃,hc,ht0,ht1,ht2,ht3,ht4,ht5,ht6,hΩ]

end
end DiskCovering.N23.Geometry.AdjacentThreeSingleCapExclusion
