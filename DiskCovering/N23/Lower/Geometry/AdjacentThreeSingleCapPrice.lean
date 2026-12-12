module

public import DiskCovering.N23.Lower.Geometry.AdjacentThreeSingleCapCheck
public import DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound
public import DiskCovering.N23.Lower.Geometry.AdjacentFanTangentSound
public import DiskCovering.N23.Lower.Geometry.TallFanPhaseSound

@[expose] public section

/-! The supplied one-point supports on the full closed physical arc domain. -/
namespace DiskCovering.N23.Lower.Geometry.AdjacentThreeSingleCapPrice
open Root (U)
open Energy.SupportCapacity DiskCovering.N23.Lower.Geometry.SharedEarShadow DiskCovering.N23.Lower.Geometry.AdjacentThreeSingleCapData DiskCovering.N23.Lower.Geometry.AdjacentThreeSingleCapCheck DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound
noncomputable section

theorem tallPhase_bound {p : ℝ} (hp : p∈Set.Icc (0 : ℝ) (1/2)) :
    DiskCovering.N23.Lower.Geometry.TallFanPhase.phase p-(39/100 : ℝ)*p≤((22405813 / 1000000000) : ℝ) := by
  have h := DiskCovering.N23.Lower.Geometry.TallFanPhaseCertificate.phase_bound tallPhase_checked hp
  norm_num [tallPhase] at h ⊢
  exact h

theorem tip_bound : DiskCovering.N23.Lower.Geometry.TallFanPhase.tip≤((390896963 / 2500000000) : ℝ) := by
  have h := DiskCovering.N23.Lower.Geometry.TallFanPhaseCertificate.tip_bound tip_checked (by norm_num) (by norm_num) tip_comparison
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at h ⊢
  exact h

theorem sevenShort0 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (60893 / 500000) a+((30929 / 50000) : ℝ)*a+((28253 / 50000) : ℝ)*cap a≤((18859639 / 100000000) : ℝ) := by
  have hsevenShort0D:=d_affine sevenShort0D_checked rfl ha
  have hsevenShort0D : basicCapacity .D U a≤((1190241 / 10000000) : ℝ)-((166626949 / 500000000) : ℝ)*a := by
    norm_num only [sevenShort0D, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsevenShort0D ⊢
    exact hsevenShort0D
  have hsevenShort0E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sevenShort0E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsevenShort0E : pricedEnvelope .E U (60893 / 500000) a≤((15496851 / 100000000) : ℝ)-((40347788809903 / 50000000000000) : ℝ)*a := by
    norm_num only [sevenShort0E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsevenShort0E ⊢
    exact hsevenShort0E
  simp only [cap]
  nlinarith only [hsevenShort0D,hsevenShort0E]

theorem sevenShort1 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (60893 / 500000) a+((28253 / 50000) : ℝ)*cap a≤((16322849 / 100000000) : ℝ) := by
  have hsevenShort1D:=d_affine sevenShort1D_checked rfl ha
  have hsevenShort1D : basicCapacity .D U a≤((68237 / 625000) : ℝ)-((12055337 / 125000000) : ℝ)*a := by
    norm_num only [sevenShort1D, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsevenShort1D ⊢
    exact hsevenShort1D
  have hsevenShort1E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sevenShort1E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsevenShort1E : pricedEnvelope .E U (60893 / 500000) a≤((13238209 / 100000000) : ℝ)-((3191025563739 / 12500000000000) : ℝ)*a := by
    norm_num only [sevenShort1E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsevenShort1E ⊢
    exact hsevenShort1E
  simp only [cap]
  nlinarith only [hsevenShort1D,hsevenShort1E]

theorem sevenShort2 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (60893 / 500000) a+((28253 / 50000) : ℝ)*a+((629 / 25000) : ℝ)*DiskCovering.N23.Lower.Geometry.AdjacentFanEnvelope.value a≤((15303499 / 100000000) : ℝ) := by
  have hsevenShort2Omega:=DiskCovering.N23.Lower.Geometry.AdjacentFanTangent.affine_bound sevenShort2Omega_checked ha
  have hsevenShort2Omega : ((629 / 25000) : ℝ)*DiskCovering.N23.Lower.Geometry.AdjacentFanEnvelope.value a-(0 : ℝ)*(radialT U a-1)+((6655417 / 1000000000) : ℝ)*a≤((5358167 / 500000000) : ℝ) := by
    norm_num only [sevenShort2Omega, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsevenShort2Omega ⊢
    exact hsevenShort2Omega
  have hsevenShort2E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sevenShort2E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsevenShort2E : pricedEnvelope .E U (60893 / 500000) a≤((2846373 / 20000000) : ℝ)-((558404583 / 1000000000) : ℝ)*a := by
    norm_num only [sevenShort2E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsevenShort2E ⊢
    exact hsevenShort2E
  nlinarith only [hsevenShort2Omega,hsevenShort2E]

theorem sevenShort3 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (60893 / 500000) a+((28253 / 50000) : ℝ)*a≤((7130509 / 50000000) : ℝ) := by
  have hsevenShort3E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sevenShort3E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsevenShort3E : pricedEnvelope .E U (60893 / 500000) a≤((7130509 / 50000000) : ℝ)-((28253 / 50000) : ℝ)*a := by
    norm_num only [sevenShort3E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsevenShort3E ⊢
    exact hsevenShort3E
  nlinarith only [hsevenShort3E]

theorem sevenShort4 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (60893 / 500000) a+((29591 / 25000) : ℝ)*a≤((4475687 / 25000000) : ℝ) := by
  have hsevenShort4E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sevenShort4E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsevenShort4E : pricedEnvelope .E U (60893 / 500000) a≤((4475687 / 25000000) : ℝ)-((29591 / 25000) : ℝ)*a := by
    norm_num only [sevenShort4E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsevenShort4E ⊢
    exact hsevenShort4E
  nlinarith only [hsevenShort4E]

theorem sevenShort5 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (60893 / 500000) a+((29591 / 25000) : ℝ)*a≤((4475687 / 25000000) : ℝ) := by
  have hsevenShort5E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sevenShort5E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsevenShort5E : pricedEnvelope .E U (60893 / 500000) a≤((4475687 / 25000000) : ℝ)-((29591 / 25000) : ℝ)*a := by
    norm_num only [sevenShort5E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsevenShort5E ⊢
    exact hsevenShort5E
  nlinarith only [hsevenShort5E]

theorem sevenShort_budget : ((18859639 / 100000000)+(16322849 / 100000000)+(15303499 / 100000000)+(7130509 / 50000000)+(4475687 / 25000000)+2*(4475687 / 25000000)+(-46264070528359 / 250000000000000) : ℝ)<(2499 / 2500) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr DiskCovering.N23.Lower.Geometry.AdjacentThreeSingleCapCheck.sevenShort_budget
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast
  convert hcast using 1
  norm_num

theorem sevenLong0 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (11273 / 80000) a+((60159 / 100000) : ℝ)*a+((118887 / 200000) : ℝ)*cap a≤((2306823 / 12500000) : ℝ) := by
  have hsevenLong0D:=d_affine sevenLong0D_checked rfl ha
  have hsevenLong0D : basicCapacity .D U a≤((237421 / 2000000) : ℝ)-((65551017 / 200000000) : ℝ)*a := by
    norm_num only [sevenLong0D, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsevenLong0D ⊢
    exact hsevenLong0D
  have hsevenLong0E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sevenLong0E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsevenLong0E : pricedEnvelope .E U (11273 / 80000) a≤((149263 / 1000000) : ℝ)-((64111436241921 / 80000000000000) : ℝ)*a := by
    norm_num only [sevenLong0E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsevenLong0E ⊢
    exact hsevenLong0E
  simp only [cap]
  nlinarith only [hsevenLong0D,hsevenLong0E]

theorem sevenLong1 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (11273 / 80000) a+((118887 / 200000) : ℝ)*cap a≤((319767 / 2000000) : ℝ) := by
  have hsevenLong1D:=d_affine sevenLong1D_checked rfl ha
  have hsevenLong1D : basicCapacity .D U a≤((1092601 / 10000000) : ℝ)-((100196409 / 1000000000) : ℝ)*a := by
    norm_num only [sevenLong1D, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsevenLong1D ⊢
    exact hsevenLong1D
  have hsevenLong1E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sevenLong1E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsevenLong1E : pricedEnvelope .E U (11273 / 80000) a≤((3185237 / 25000000) : ℝ)-((106974949523217 / 400000000000000) : ℝ)*a := by
    norm_num only [sevenLong1E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsevenLong1E ⊢
    exact hsevenLong1E
  simp only [cap]
  nlinarith only [hsevenLong1D,hsevenLong1E]

theorem sevenLong2 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (1312094743 / 100000000000) a+((118887 / 200000) : ℝ)*a-((1765004901 / 100000000000) : ℝ)*(radialT U a-1)≤((349693 / 2500000) : ℝ) := by
  have hsevenLong2Omega:=DiskCovering.N23.Lower.Geometry.AdjacentFanTangent.affine_bound sevenLong2Omega_checked ha
  have hsevenLong2Omega : (0 : ℝ)*DiskCovering.N23.Lower.Geometry.AdjacentFanEnvelope.value a-((1765004901 / 100000000000) : ℝ)*(radialT U a-1)+((21066209 / 200000000) : ℝ)*a≤((-4114741 / 125000000) : ℝ) := by
    norm_num only [sevenLong2Omega, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsevenLong2Omega ⊢
    exact hsevenLong2Omega
  have hsevenLong2E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sevenLong2E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsevenLong2E : pricedEnvelope .E U (1312094743 / 100000000000) a≤((2159939 / 12500000) : ℝ)-((97820791 / 200000000) : ℝ)*a := by
    norm_num only [sevenLong2E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsevenLong2E ⊢
    exact hsevenLong2E
  nlinarith only [hsevenLong2Omega,hsevenLong2E]

theorem sevenLong3 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (11273 / 80000) a+((118887 / 200000) : ℝ)*a≤((13860687 / 100000000) : ℝ) := by
  have hsevenLong3E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sevenLong3E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsevenLong3E : pricedEnvelope .E U (11273 / 80000) a≤((13860687 / 100000000) : ℝ)-((118887 / 200000) : ℝ)*a := by
    norm_num only [sevenLong3E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsevenLong3E ⊢
    exact hsevenLong3E
  nlinarith only [hsevenLong3E]

theorem sevenLong4 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (11273 / 80000) a+((47841 / 40000) : ℝ)*a≤((17441209 / 100000000) : ℝ) := by
  have hsevenLong4E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sevenLong4E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsevenLong4E : pricedEnvelope .E U (11273 / 80000) a≤((17441209 / 100000000) : ℝ)-((47841 / 40000) : ℝ)*a := by
    norm_num only [sevenLong4E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsevenLong4E ⊢
    exact hsevenLong4E
  nlinarith only [hsevenLong4E]

theorem sevenLong5 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (11273 / 80000) a+((47841 / 40000) : ℝ)*a≤((17441209 / 100000000) : ℝ) := by
  have hsevenLong5E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sevenLong5E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsevenLong5E : pricedEnvelope .E U (11273 / 80000) a≤((17441209 / 100000000) : ℝ)-((47841 / 40000) : ℝ)*a := by
    norm_num only [sevenLong5E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsevenLong5E ⊢
    exact hsevenLong5E
  nlinarith only [hsevenLong5E]

theorem sevenLong_budget : ((2306823 / 12500000)+(319767 / 2000000)+(349693 / 2500000)+(13860687 / 100000000)+(17441209 / 100000000)+2*(17441209 / 100000000)+(-146382995715217 / 1000000000000000) : ℝ)<(19997 / 20000) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr DiskCovering.N23.Lower.Geometry.AdjacentThreeSingleCapCheck.sevenLong_budget
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast
  convert hcast using 1
  norm_num

theorem sixCap0 {a : ℝ} (ha : a∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.SharedEarShadow.port a+((30411 / 50000) : ℝ)*a+((8243 / 12500) : ℝ)*cap a≤((1323781 / 6250000) : ℝ) := by
  have hsixCap0D:=d_affine sixCap0D_checked rfl ha
  have hsixCap0D : basicCapacity .D U a≤((289047 / 2500000) : ℝ)-((270230159 / 1000000000) : ℝ)*a := by
    norm_num only [sixCap0D, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixCap0D ⊢
    exact hsixCap0D
  have hsixCap0F:=DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound sixCap0F_checked
    concaveOn_normal DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixCap0F : normal a≤((1831021 / 10000000) : ℝ)-((38462261 / 62500000) : ℝ)*a := by
    norm_num only [sixCap0F, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixCap0F ⊢
    exact hsixCap0F
  have hsixCap0C:=DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound sixCap0C_checked
    concaveOn_wide DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixCap0C : wide a≤((319769 / 625000) : ℝ)-((17374766699363 / 6250000000000) : ℝ)*a := by
    norm_num only [sixCap0C, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixCap0C ⊢
    exact hsixCap0C
  simp only [cap,port]
  nlinarith only [hsixCap0D,hsixCap0F,hsixCap0C]

theorem sixCap1 {a : ℝ} (ha : a∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.SharedEarShadow.port a+((8243 / 12500) : ℝ)*cap a≤((20047387 / 100000000) : ℝ) := by
  have hsixCap1D:=d_affine sixCap1D_checked rfl ha
  have hsixCap1D : basicCapacity .D U a≤((540781 / 5000000) : ℝ)-((9651561 / 1000000000) : ℝ)*a := by
    norm_num only [sixCap1D, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixCap1D ⊢
    exact hsixCap1D
  have hsixCap1F:=DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound sixCap1F_checked
    concaveOn_normal DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixCap1F : normal a≤((416561 / 2500000) : ℝ)-((5907591 / 250000000) : ℝ)*a := by
    norm_num only [sixCap1F, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixCap1F ⊢
    exact hsixCap1F
  have hsixCap1C:=DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound sixCap1C_checked
    concaveOn_wide DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixCap1C : wide a≤((246313 / 500000) : ℝ)-((8015752407677 / 6250000000000) : ℝ)*a := by
    norm_num only [sixCap1C, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixCap1C ⊢
    exact hsixCap1C
  simp only [cap,port]
  nlinarith only [hsixCap1D,hsixCap1F,hsixCap1C]

theorem sixCap2 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (61 / 1000) a+((8243 / 12500) : ℝ)*a+((30411 / 50000) : ℝ)*DiskCovering.N23.Lower.Geometry.AdjacentFanEnvelope.value a≤((20839889 / 50000000) : ℝ) := by
  have hsixCap2Omega:=DiskCovering.N23.Lower.Geometry.AdjacentFanTangent.affine_bound sixCap2Omega_checked ha
  have hsixCap2Omega : ((30411 / 50000) : ℝ)*DiskCovering.N23.Lower.Geometry.AdjacentFanEnvelope.value a-(0 : ℝ)*(radialT U a-1)+((18754063 / 125000000) : ℝ)*a≤((258594761 / 1000000000) : ℝ) := by
    norm_num only [sixCap2Omega, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixCap2Omega ⊢
    exact hsixCap2Omega
  have hsixCap2E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sixCap2E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixCap2E : pricedEnvelope .E U (61 / 1000) a≤((15820301 / 100000000) : ℝ)-((63675937 / 125000000) : ℝ)*a := by
    norm_num only [sixCap2E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixCap2E ⊢
    exact hsixCap2E
  nlinarith only [hsixCap2Omega,hsixCap2E]

theorem sixCap3 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (61 / 1000) a+((8243 / 12500) : ℝ)*a≤((16518377 / 100000000) : ℝ) := by
  have hsixCap3E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sixCap3E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixCap3E : pricedEnvelope .E U (61 / 1000) a≤((16518377 / 100000000) : ℝ)-((8243 / 12500) : ℝ)*a := by
    norm_num only [sixCap3E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixCap3E ⊢
    exact hsixCap3E
  nlinarith only [hsixCap3E]

theorem sixCap4 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (61 / 1000) a+((63383 / 50000) : ℝ)*a≤((636273 / 3125000) : ℝ) := by
  have hsixCap4E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sixCap4E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixCap4E : pricedEnvelope .E U (61 / 1000) a≤((636273 / 3125000) : ℝ)-((63383 / 50000) : ℝ)*a := by
    norm_num only [sixCap4E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixCap4E ⊢
    exact hsixCap4E
  nlinarith only [hsixCap4E]

theorem sixCap5 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (61 / 1000) a+((63383 / 50000) : ℝ)*a≤((636273 / 3125000) : ℝ) := by
  have hsixCap5E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sixCap5E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixCap5E : pricedEnvelope .E U (61 / 1000) a≤((636273 / 3125000) : ℝ)-((63383 / 50000) : ℝ)*a := by
    norm_num only [sixCap5E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixCap5E ⊢
    exact hsixCap5E
  nlinarith only [hsixCap5E]

theorem sixCap_budget : ((1323781 / 6250000)+(20047387 / 100000000)+(20839889 / 50000000)+(16518377 / 100000000)+(636273 / 3125000)+2*(636273 / 3125000)+(-909430054295491 / 1500000000000000) : ℝ)<(999 / 1000) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr DiskCovering.N23.Lower.Geometry.AdjacentThreeSingleCapCheck.sixCap_budget
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast
  convert hcast using 1
  norm_num

theorem sixOutside0 {a : ℝ} (ha : a∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.SharedEarShadow.port a+((16093 / 25000) : ℝ)*a+((29391 / 50000) : ℝ)*cap a≤((10407041 / 50000000) : ℝ) := by
  have hsixOutside0D:=d_affine sixOutside0D_checked rfl ha
  have hsixOutside0D : basicCapacity .D U a≤((1159489 / 10000000) : ℝ)-((138360613 / 500000000) : ℝ)*a := by
    norm_num only [sixOutside0D, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixOutside0D ⊢
    exact hsixOutside0D
  have hsixOutside0F:=DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound sixOutside0F_checked
    concaveOn_normal DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixOutside0F : normal a≤((1837749 / 10000000) : ℝ)-((628626839 / 1000000000) : ℝ)*a := by
    norm_num only [sixOutside0F, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixOutside0F ⊢
    exact hsixOutside0F
  have hsixOutside0C:=DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound sixOutside0C_checked
    concaveOn_wide DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixOutside0C : wide a≤((2562371 / 5000000) : ℝ)-((34957107735817 / 12500000000000) : ℝ)*a := by
    norm_num only [sixOutside0C, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixOutside0C ⊢
    exact hsixOutside0C
  simp only [cap,port]
  nlinarith only [hsixOutside0D,hsixOutside0F,hsixOutside0C]

theorem sixOutside1 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (55551 / 1000000) a+((29391 / 50000) : ℝ)*cap a≤((1150229 / 6250000) : ℝ) := by
  have hsixOutside1D:=d_affine sixOutside1D_checked rfl ha
  have hsixOutside1D : basicCapacity .D U a≤((218687 / 2000000) : ℝ)-((51967569 / 500000000) : ℝ)*a := by
    norm_num only [sixOutside1D, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixOutside1D ⊢
    exact hsixOutside1D
  have hsixOutside1E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sixOutside1E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixOutside1E : pricedEnvelope .E U (55551 / 1000000) a≤((15189949 / 100000000) : ℝ)-((13168121179521 / 50000000000000) : ℝ)*a := by
    norm_num only [sixOutside1E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixOutside1E ⊢
    exact hsixOutside1E
  simp only [cap]
  nlinarith only [hsixOutside1D,hsixOutside1E]

theorem sixOutside2 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (55551 / 1000000) a+((29391 / 50000) : ℝ)*a+((16093 / 25000) : ℝ)*DiskCovering.N23.Lower.Geometry.AdjacentFanEnvelope.value a≤((5380013 / 12500000) : ℝ) := by
  have hsixOutside2Omega:=DiskCovering.N23.Lower.Geometry.AdjacentFanTangent.affine_bound sixOutside2Omega_checked ha
  have hsixOutside2Omega : ((16093 / 25000) : ℝ)*DiskCovering.N23.Lower.Geometry.AdjacentFanEnvelope.value a-(0 : ℝ)*(radialT U a-1)+((68683577 / 500000000) : ℝ)*a≤((17052479 / 62500000) : ℝ) := by
    norm_num only [sixOutside2Omega, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixOutside2Omega ⊢
    exact hsixOutside2Omega
  have hsixOutside2E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sixOutside2E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixOutside2E : pricedEnvelope .E U (55551 / 1000000) a≤((15756137 / 100000000) : ℝ)-((225226423 / 500000000) : ℝ)*a := by
    norm_num only [sixOutside2E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixOutside2E ⊢
    exact hsixOutside2E
  nlinarith only [hsixOutside2Omega,hsixOutside2E]

theorem sixOutside3 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (55551 / 1000000) a+((29391 / 50000) : ℝ)*a≤((16338129 / 100000000) : ℝ) := by
  have hsixOutside3E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sixOutside3E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixOutside3E : pricedEnvelope .E U (55551 / 1000000) a≤((16338129 / 100000000) : ℝ)-((29391 / 50000) : ℝ)*a := by
    norm_num only [sixOutside3E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixOutside3E ⊢
    exact hsixOutside3E
  nlinarith only [hsixOutside3E]

theorem sixOutside4 {a : ℝ} (ha : a∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.SharedEarShadow.port a+((61577 / 50000) : ℝ)*a≤((3955211 / 20000000) : ℝ) := by
  have hsixOutside4F:=DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound sixOutside4F_checked
    concaveOn_normal DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixOutside4F : normal a≤((2173291 / 10000000) : ℝ)-((145539873 / 125000000) : ℝ)*a := by
    norm_num only [sixOutside4F, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixOutside4F ⊢
    exact hsixOutside4F
  have hsixOutside4C:=DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound sixOutside4C_checked
    concaveOn_wide DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixOutside4C : wide a≤((5737131 / 10000000) : ℝ)-((470230127 / 125000000) : ℝ)*a := by
    norm_num only [sixOutside4C, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixOutside4C ⊢
    exact hsixOutside4C
  simp only [port]
  nlinarith only [hsixOutside4F,hsixOutside4C]

theorem sixOutside5 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (55551 / 1000000) a+((61577 / 50000) : ℝ)*a≤((20283589 / 100000000) : ℝ) := by
  have hsixOutside5E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sixOutside5E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixOutside5E : pricedEnvelope .E U (55551 / 1000000) a≤((20283589 / 100000000) : ℝ)-((61577 / 50000) : ℝ)*a := by
    norm_num only [sixOutside5E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixOutside5E ⊢
    exact hsixOutside5E
  nlinarith only [hsixOutside5E]

theorem sixOutside_budget : ((10407041 / 50000000)+(1150229 / 6250000)+(5380013 / 12500000)+(16338129 / 100000000)+(3955211 / 20000000)+2*(20283589 / 100000000)+(-19448112563564401 / 32000000000000000) : ℝ)<(491 / 500) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr DiskCovering.N23.Lower.Geometry.AdjacentThreeSingleCapCheck.sixOutside_budget
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast
  convert hcast using 1
  norm_num

theorem sixTipDeficit0 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (61 / 1000) a+((9373 / 25000) : ℝ)*a+((834953 / 1000000) : ℝ)*cap a≤((21448819 / 100000000) : ℝ) := by
  have hsixTipDeficit0D:=d_affine sixTipDeficit0D_checked rfl ha
  have hsixTipDeficit0D : basicCapacity .D U a≤((1162559 / 10000000) : ℝ)-((28267021 / 100000000) : ℝ)*a := by
    norm_num only [sixTipDeficit0D, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixTipDeficit0D ⊢
    exact hsixTipDeficit0D
  have hsixTipDeficit0E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sixTipDeficit0E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixTipDeficit0E : pricedEnvelope .E U (61 / 1000) a≤((1037213 / 6250000) : ℝ)-((134877666014987 / 200000000000000) : ℝ)*a := by
    norm_num only [sixTipDeficit0E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixTipDeficit0E ⊢
    exact hsixTipDeficit0E
  simp only [cap]
  nlinarith only [hsixTipDeficit0D,hsixTipDeficit0E]

theorem sixTipDeficit1 {a : ℝ} (ha : a∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.SharedEarShadow.port a+((834953 / 1000000) : ℝ)*cap a≤((5254791 / 25000000) : ℝ) := by
  have hsixTipDeficit1D:=d_affine sixTipDeficit1D_checked rfl ha
  have hsixTipDeficit1D : basicCapacity .D U a≤((108167 / 1000000) : ℝ)-((13743373 / 1000000000) : ℝ)*a := by
    norm_num only [sixTipDeficit1D, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixTipDeficit1D ⊢
    exact hsixTipDeficit1D
  have hsixTipDeficit1F:=DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound sixTipDeficit1F_checked
    concaveOn_normal DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixTipDeficit1F : normal a≤((416627 / 2500000) : ℝ)-((8411029 / 250000000) : ℝ)*a := by
    norm_num only [sixTipDeficit1F, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixTipDeficit1F ⊢
    exact hsixTipDeficit1F
  have hsixTipDeficit1C:=DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound sixTipDeficit1C_checked
    concaveOn_wide DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixTipDeficit1C : wide a≤((493487 / 1000000) : ℝ)-((806655871483531 / 500000000000000) : ℝ)*a := by
    norm_num only [sixTipDeficit1C, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixTipDeficit1C ⊢
    exact hsixTipDeficit1C
  simp only [cap,port]
  nlinarith only [hsixTipDeficit1D,hsixTipDeficit1F,hsixTipDeficit1C]

theorem sixTipDeficit2 {a : ℝ} (ha : a∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.SharedEarShadow.port a+((205171 / 250000) : ℝ)*a+((389189 / 1000000) : ℝ)*DiskCovering.N23.Lower.Geometry.AdjacentFanEnvelope.value a≤((6676611 / 20000000) : ℝ) := by
  have hsixTipDeficit2Omega:=DiskCovering.N23.Lower.Geometry.AdjacentFanTangent.affine_bound sixTipDeficit2Omega_checked ha
  have hsixTipDeficit2Omega : ((389189 / 1000000) : ℝ)*DiskCovering.N23.Lower.Geometry.AdjacentFanEnvelope.value a-(0 : ℝ)*(radialT U a-1)+((38623333 / 500000000) : ℝ)*a≤((10296567 / 62500000) : ℝ) := by
    norm_num only [sixTipDeficit2Omega, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixTipDeficit2Omega ⊢
    exact hsixTipDeficit2Omega
  have hsixTipDeficit2F:=DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound sixTipDeficit2F_checked
    concaveOn_normal DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixTipDeficit2F : normal a≤((1739399 / 10000000) : ℝ)-((20194451 / 50000000) : ℝ)*a := by
    norm_num only [sixTipDeficit2F, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixTipDeficit2F ⊢
    exact hsixTipDeficit2F
  have hsixTipDeficit2C:=DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound sixTipDeficit2C_checked
    concaveOn_wide DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixTipDeficit2C : wide a≤((251201 / 500000) : ℝ)-((642465079 / 250000000) : ℝ)*a := by
    norm_num only [sixTipDeficit2C, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixTipDeficit2C ⊢
    exact hsixTipDeficit2C
  simp only [port]
  nlinarith only [hsixTipDeficit2Omega,hsixTipDeficit2F,hsixTipDeficit2C]

theorem sixTipDeficit3 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (61 / 1000) a+((205171 / 250000) : ℝ)*a≤((174099 / 1000000) : ℝ) := by
  have hsixTipDeficit3E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sixTipDeficit3E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixTipDeficit3E : pricedEnvelope .E U (61 / 1000) a≤((174099 / 1000000) : ℝ)-((205171 / 250000) : ℝ)*a := by
    norm_num only [sixTipDeficit3E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixTipDeficit3E ⊢
    exact hsixTipDeficit3E
  nlinarith only [hsixTipDeficit3E]

theorem sixTipDeficit4 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (61 / 1000) a+((1209873 / 1000000) : ℝ)*a≤((9976661 / 50000000) : ℝ) := by
  have hsixTipDeficit4E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sixTipDeficit4E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixTipDeficit4E : pricedEnvelope .E U (61 / 1000) a≤((9976661 / 50000000) : ℝ)-((1209873 / 1000000) : ℝ)*a := by
    norm_num only [sixTipDeficit4E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixTipDeficit4E ⊢
    exact hsixTipDeficit4E
  nlinarith only [hsixTipDeficit4E]

theorem sixTipDeficit5 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (61 / 1000) a+((1209873 / 1000000) : ℝ)*a≤((9976661 / 50000000) : ℝ) := by
  have hsixTipDeficit5E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sixTipDeficit5E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixTipDeficit5E : pricedEnvelope .E U (61 / 1000) a≤((9976661 / 50000000) : ℝ)-((1209873 / 1000000) : ℝ)*a := by
    norm_num only [sixTipDeficit5E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixTipDeficit5E ⊢
    exact hsixTipDeficit5E
  nlinarith only [hsixTipDeficit5E]

theorem sixTipDeficit_budget : ((21448819 / 100000000)+(5254791 / 25000000)+(6676611 / 20000000)+(174099 / 1000000)+(9976661 / 50000000)+2*(9976661 / 50000000)+(-317601299998111 / 600000000000000) : ℝ)<(50097 / 50000) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr DiskCovering.N23.Lower.Geometry.AdjacentThreeSingleCapCheck.sixTipDeficit_budget
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast
  convert hcast using 1
  norm_num

theorem sixTipTall0 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (61 / 1000) a+((18743 / 50000) : ℝ)*a+((21073 / 25000) : ℝ)*cap a≤((5377419 / 25000000) : ℝ) := by
  have hsixTipTall0D:=d_affine sixTipTall0D_checked rfl ha
  have hsixTipTall0D : basicCapacity .D U a≤((116313 / 1000000) : ℝ)-((141884431 / 500000000) : ℝ)*a := by
    norm_num only [sixTipTall0D, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixTipTall0D ⊢
    exact hsixTipTall0D
  have hsixTipTall0E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sixTipTall0E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixTipTall0E : pricedEnvelope .E U (61 / 1000) a≤((4151887 / 25000000) : ℝ)-((16918069385537 / 25000000000000) : ℝ)*a := by
    norm_num only [sixTipTall0E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixTipTall0E ⊢
    exact hsixTipTall0E
  simp only [cap]
  nlinarith only [hsixTipTall0D,hsixTipTall0E]

theorem sixTipTall1 {a : ℝ} (ha : a∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.TallFanPhase.tallPort a+((21073 / 25000) : ℝ)*cap a≤((20808863 / 100000000) : ℝ) := by
  have hsixTipTall1D:=d_affine sixTipTall1D_checked rfl ha
  have hsixTipTall1D : basicCapacity .D U a≤((540847 / 5000000) : ℝ)-((3622739 / 250000000) : ℝ)*a := by
    norm_num only [sixTipTall1D, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixTipTall1D ⊢
    exact hsixTipTall1D
  have hsixTipTall1C:=DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound sixTipTall1C_checked
    concaveOn_wide DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixTipTall1C : wide a≤((2468197 / 5000000) : ℝ)-((5191908021053 / 3125000000000) : ℝ)*a := by
    norm_num only [sixTipTall1C, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixTipTall1C ⊢
    exact hsixTipTall1C
  simp only [cap,DiskCovering.N23.Lower.Geometry.TallFanPhase.tallPort]
  nlinarith only [hsixTipTall1D,hsixTipTall1C,tip_bound]

theorem sixTipTall2 {a : ℝ} (ha : a∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.TallFanPhase.tallPort a+((75093 / 100000) : ℝ)*a+((9337 / 20000) : ℝ)*DiskCovering.N23.Lower.Geometry.AdjacentFanEnvelope.value a≤((18144593 / 50000000) : ℝ) := by
  have hsixTipTall2Omega:=DiskCovering.N23.Lower.Geometry.AdjacentFanTangent.affine_bound sixTipTall2Omega_checked ha
  have hsixTipTall2Omega : ((9337 / 20000) : ℝ)*DiskCovering.N23.Lower.Geometry.AdjacentFanEnvelope.value a-(0 : ℝ)*(radialT U a-1)+((101821399 / 1000000000) : ℝ)*a≤((197956729 / 1000000000) : ℝ) := by
    norm_num only [sixTipTall2Omega, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixTipTall2Omega ⊢
    exact hsixTipTall2Omega
  have hsixTipTall2C:=DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound sixTipTall2C_checked
    concaveOn_wide DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixTipTall2C : wide a≤((5033817 / 10000000) : ℝ)-((649108601 / 250000000) : ℝ)*a := by
    norm_num only [sixTipTall2C, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixTipTall2C ⊢
    exact hsixTipTall2C
  simp only [DiskCovering.N23.Lower.Geometry.TallFanPhase.tallPort]
  nlinarith only [hsixTipTall2Omega,hsixTipTall2C,tip_bound]

theorem sixTipTall3 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (61 / 1000) a+((75093 / 100000) : ℝ)*a≤((17008637 / 100000000) : ℝ) := by
  have hsixTipTall3E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sixTipTall3E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixTipTall3E : pricedEnvelope .E U (61 / 1000) a≤((17008637 / 100000000) : ℝ)-((75093 / 100000) : ℝ)*a := by
    norm_num only [sixTipTall3E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixTipTall3E ⊢
    exact hsixTipTall3E
  nlinarith only [hsixTipTall3E]

theorem sixTipTall4 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (61 / 1000) a+((60889 / 50000) : ℝ)*a≤((10004299 / 50000000) : ℝ) := by
  have hsixTipTall4E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sixTipTall4E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixTipTall4E : pricedEnvelope .E U (61 / 1000) a≤((10004299 / 50000000) : ℝ)-((60889 / 50000) : ℝ)*a := by
    norm_num only [sixTipTall4E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixTipTall4E ⊢
    exact hsixTipTall4E
  nlinarith only [hsixTipTall4E]

theorem sixTipTall5 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (61 / 1000) a+((60889 / 50000) : ℝ)*a≤((10004299 / 50000000) : ℝ) := by
  have hsixTipTall5E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sixTipTall5E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixTipTall5E : pricedEnvelope .E U (61 / 1000) a≤((10004299 / 50000000) : ℝ)-((60889 / 50000) : ℝ)*a := by
    norm_num only [sixTipTall5E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixTipTall5E ⊢
    exact hsixTipTall5E
  nlinarith only [hsixTipTall5E]

theorem sixTipTall_budget : ((5377419 / 25000000)+(20808863 / 100000000)+(18144593 / 50000000)+(17008637 / 100000000)+(10004299 / 50000000)+2*(10004299 / 50000000)+(-836665472650507 / 1500000000000000) : ℝ)<(2497 / 2500) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr DiskCovering.N23.Lower.Geometry.AdjacentThreeSingleCapCheck.sixTipTall_budget
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast
  convert hcast using 1
  norm_num

end
end DiskCovering.N23.Lower.Geometry.AdjacentThreeSingleCapPrice
