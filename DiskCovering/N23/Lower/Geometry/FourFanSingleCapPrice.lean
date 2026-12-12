module

public import DiskCovering.N23.Lower.Geometry.FourFanSingleCapCheck
public import DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound
public import DiskCovering.N23.Lower.Geometry.AdjacentFanTangentSound
public import DiskCovering.N23.Lower.Geometry.TallFanPhaseSound

@[expose] public section

/-! The supplied one-point supports on the full closed physical arc domain. -/
namespace DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice
open Root (U)
open Energy.SupportCapacity DiskCovering.N23.Lower.Geometry.SharedEarShadow DiskCovering.N23.Lower.Geometry.FourFanSingleCapData DiskCovering.N23.Lower.Geometry.FourFanSingleCapCheck DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound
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
    pricedEnvelope .E U (123 / 1000) a+((77 / 100) : ℝ)*a+((99 / 250) : ℝ)*cap a≤((18380633 / 100000000) : ℝ) := by
  have hsevenShort0D:=d_affine sevenShort0D_checked rfl ha
  have hsevenShort0D : basicCapacity .D U a≤((151827 / 1250000) : ℝ)-((374484321 / 1000000000) : ℝ)*a := by
    norm_num only [sevenShort0D, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsevenShort0D ⊢
    exact hsevenShort0D
  have hsevenShort0E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sevenShort0E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsevenShort0E : pricedEnvelope .E U (123 / 1000) a≤((15975693 / 100000000) : ℝ)-((446926052221 / 500000000000) : ℝ)*a := by
    norm_num only [sevenShort0E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsevenShort0E ⊢
    exact hsevenShort0E
  simp only [cap]
  nlinarith only [hsevenShort0D,hsevenShort0E]

theorem sevenShort1 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (123 / 1000) a+((99 / 250) : ℝ)*cap a≤((15226803 / 100000000) : ℝ) := by
  have hsevenShort1D:=d_affine sevenShort1D_checked rfl ha
  have hsevenShort1D : basicCapacity .D U a≤((217361 / 2000000) : ℝ)-((8644927 / 125000000) : ℝ)*a := by
    norm_num only [sevenShort1D, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsevenShort1D ⊢
    exact hsevenShort1D
  have hsevenShort1E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sevenShort1E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsevenShort1E : pricedEnvelope .E U (123 / 1000) a≤((13074929 / 100000000) : ℝ)-((11519152227 / 62500000000) : ℝ)*a := by
    norm_num only [sevenShort1E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsevenShort1E ⊢
    exact hsevenShort1E
  simp only [cap]
  nlinarith only [hsevenShort1D,hsevenShort1E]

theorem sevenShort2 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (123 / 1000) a+((263 / 1000) : ℝ)*a≤((6610543 / 50000000) : ℝ) := by
  have hsevenShort2E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sevenShort2E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsevenShort2E : pricedEnvelope .E U (123 / 1000) a≤((6610543 / 50000000) : ℝ)-((263 / 1000) : ℝ)*a := by
    norm_num only [sevenShort2E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsevenShort2E ⊢
    exact hsevenShort2E
  nlinarith only [hsevenShort2E]

theorem sevenShort3 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (123 / 1000) a+((583 / 500) : ℝ)*a≤((3549231 / 20000000) : ℝ) := by
  have hsevenShort3E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sevenShort3E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsevenShort3E : pricedEnvelope .E U (123 / 1000) a≤((3549231 / 20000000) : ℝ)-((583 / 500) : ℝ)*a := by
    norm_num only [sevenShort3E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsevenShort3E ⊢
    exact hsevenShort3E
  nlinarith only [hsevenShort3E]

theorem sevenShort4 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (123 / 1000) a+((583 / 500) : ℝ)*a≤((3549231 / 20000000) : ℝ) := by
  have hsevenShort4E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sevenShort4E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsevenShort4E : pricedEnvelope .E U (123 / 1000) a≤((3549231 / 20000000) : ℝ)-((583 / 500) : ℝ)*a := by
    norm_num only [sevenShort4E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsevenShort4E ⊢
    exact hsevenShort4E
  nlinarith only [hsevenShort4E]

theorem sevenShort_budget : ((18380633 / 100000000)+(15226803 / 100000000)+(6610543 / 50000000)+(3549231 / 20000000)+3*(3549231 / 20000000)+(-910428939111 / 5000000000000) : ℝ)<(997 / 1000) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr DiskCovering.N23.Lower.Geometry.FourFanSingleCapCheck.sevenShort_budget
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast
  convert hcast using 1
  norm_num

theorem sevenLong0 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (39 / 200) a+((111 / 125) : ℝ)*a+((51 / 250) : ℝ)*cap a≤((781161 / 5000000) : ℝ) := by
  have hsevenLong0D:=d_affine sevenLong0D_checked rfl ha
  have hsevenLong0D : basicCapacity .D U a≤((1225913 / 10000000) : ℝ)-((392846007 / 1000000000) : ℝ)*a := by
    norm_num only [sevenLong0D, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsevenLong0D ⊢
    exact hsevenLong0D
  have hsevenLong0E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sevenLong0E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsevenLong0E : pricedEnvelope .E U (39 / 200) a≤((3593197 / 25000000) : ℝ)-((474964853643 / 500000000000) : ℝ)*a := by
    norm_num only [sevenLong0E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsevenLong0E ⊢
    exact hsevenLong0E
  simp only [cap]
  nlinarith only [hsevenLong0D,hsevenLong0E]

theorem sevenLong1 {a : ℝ} (ha : a∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.TallFanPhase.mixedNormal tallPhase.intercept a+((51 / 250) : ℝ)*cap a≤((10641201 / 100000000) : ℝ) := by
  have hsevenLong1D:=d_affine sevenLong1D_checked rfl ha
  have hsevenLong1D : basicCapacity .D U a≤((1088157 / 10000000) : ℝ)-((38737187 / 500000000) : ℝ)*a := by
    norm_num only [sevenLong1D, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsevenLong1D ⊢
    exact hsevenLong1D
  have hsevenLong1F:=DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound sevenLong1F_checked
    concaveOn_normal DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsevenLong1F : normal a≤((841099 / 5000000) : ℝ)-((23524403463 / 125000000000) : ℝ)*a := by
    norm_num only [sevenLong1F, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsevenLong1F ⊢
    exact hsevenLong1F
  simp only [cap,DiskCovering.N23.Lower.Geometry.TallFanPhase.mixedNormal,tallPhase]
  nlinarith only [hsevenLong1D,hsevenLong1F]

theorem sevenLong2 {a : ℝ} (ha : a∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.TallFanPhase.mixedNormal tallPhase.intercept a+((79 / 500) : ℝ)*a≤((9676861 / 100000000) : ℝ) := by
  have hsevenLong2F:=DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound sevenLong2F_checked
    concaveOn_normal DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsevenLong2F : normal a≤((855657 / 5000000) : ℝ)-((79 / 250) : ℝ)*a := by
    norm_num only [sevenLong2F, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsevenLong2F ⊢
    exact hsevenLong2F
  simp only [DiskCovering.N23.Lower.Geometry.TallFanPhase.mixedNormal,tallPhase]
  nlinarith only [hsevenLong2F]

theorem sevenLong3 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (39 / 200) a+((273 / 250) : ℝ)*a≤((15287853 / 100000000) : ℝ) := by
  have hsevenLong3E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sevenLong3E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsevenLong3E : pricedEnvelope .E U (39 / 200) a≤((15287853 / 100000000) : ℝ)-((273 / 250) : ℝ)*a := by
    norm_num only [sevenLong3E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsevenLong3E ⊢
    exact hsevenLong3E
  nlinarith only [hsevenLong3E]

theorem sevenLong4 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (39 / 200) a+((273 / 250) : ℝ)*a≤((15287853 / 100000000) : ℝ) := by
  have hsevenLong4E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sevenLong4E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsevenLong4E : pricedEnvelope .E U (39 / 200) a≤((15287853 / 100000000) : ℝ)-((273 / 250) : ℝ)*a := by
    norm_num only [sevenLong4E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsevenLong4E ⊢
    exact hsevenLong4E
  nlinarith only [hsevenLong4E]

theorem sevenLong_budget : ((781161 / 5000000)+(10641201 / 100000000)+(9676861 / 100000000)+(15287853 / 100000000)+3*(15287853 / 100000000)+(5480202939 / 500000000000) : ℝ)<(123 / 125) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr DiskCovering.N23.Lower.Geometry.FourFanSingleCapCheck.sevenLong_budget
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast
  convert hcast using 1
  norm_num

theorem sixCap0 {a : ℝ} (ha : a∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.SharedEarShadow.port a+((67 / 100) : ℝ)*a+((249 / 500) : ℝ)*cap a≤((5065437 / 25000000) : ℝ) := by
  have hsixCap0D:=d_affine sixCap0D_checked rfl ha
  have hsixCap0D : basicCapacity .D U a≤((1157233 / 10000000) : ℝ)-((272295817 / 1000000000) : ℝ)*a := by
    norm_num only [sixCap0D, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixCap0D ⊢
    exact hsixCap0D
  have hsixCap0F:=DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound sixCap0F_checked
    concaveOn_normal DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixCap0F : normal a≤((916577 / 5000000) : ℝ)-((154903287 / 250000000) : ℝ)*a := by
    norm_num only [sixCap0F, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixCap0F ⊢
    exact hsixCap0F
  have hsixCap0C:=DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound sixCap0C_checked
    concaveOn_wide DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixCap0C : wide a≤((5118941 / 10000000) : ℝ)-((696295054567 / 250000000000) : ℝ)*a := by
    norm_num only [sixCap0C, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixCap0C ⊢
    exact hsixCap0C
  simp only [cap,port]
  nlinarith only [hsixCap0D,hsixCap0F,hsixCap0C]

theorem sixCap1 {a : ℝ} (ha : a∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.SharedEarShadow.port a+((249 / 500) : ℝ)*cap a≤((3831929 / 20000000) : ℝ) := by
  have hsixCap1D:=d_affine sixCap1D_checked rfl ha
  have hsixCap1D : basicCapacity .D U a≤((108151 / 1000000) : ℝ)-((849177 / 125000000) : ℝ)*a := by
    norm_num only [sixCap1D, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixCap1D ⊢
    exact hsixCap1D
  have hsixCap1F:=DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound sixCap1F_checked
    concaveOn_normal DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixCap1F : normal a≤((333223 / 2000000) : ℝ)-((16633709 / 1000000000) : ℝ)*a := by
    norm_num only [sixCap1F, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixCap1F ⊢
    exact hsixCap1F
  have hsixCap1C:=DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound sixCap1C_checked
    concaveOn_wide DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixCap1C : wide a≤((4920559 / 10000000) : ℝ)-((121575006083 / 125000000000) : ℝ)*a := by
    norm_num only [sixCap1C, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixCap1C ⊢
    exact hsixCap1C
  simp only [cap,port]
  nlinarith only [hsixCap1D,hsixCap1F,hsixCap1C]

theorem sixCap2 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (3 / 50) a+((169 / 500) : ℝ)*a≤((15245557 / 100000000) : ℝ) := by
  have hsixCap2E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sixCap2E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixCap2E : pricedEnvelope .E U (3 / 50) a≤((15245557 / 100000000) : ℝ)-((169 / 500) : ℝ)*a := by
    norm_num only [sixCap2E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixCap2E ⊢
    exact hsixCap2E
  nlinarith only [hsixCap2E]

theorem sixCap3 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (3 / 50) a+((146 / 125) : ℝ)*a≤((9846961 / 50000000) : ℝ) := by
  have hsixCap3E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sixCap3E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixCap3E : pricedEnvelope .E U (3 / 50) a≤((9846961 / 50000000) : ℝ)-((146 / 125) : ℝ)*a := by
    norm_num only [sixCap3E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixCap3E ⊢
    exact hsixCap3E
  nlinarith only [hsixCap3E]

theorem sixCap4 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (3 / 50) a+((146 / 125) : ℝ)*a≤((9846961 / 50000000) : ℝ) := by
  have hsixCap4E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sixCap4E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixCap4E : pricedEnvelope .E U (3 / 50) a≤((9846961 / 50000000) : ℝ)-((146 / 125) : ℝ)*a := by
    norm_num only [sixCap4E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixCap4E ⊢
    exact hsixCap4E
  nlinarith only [hsixCap4E]

theorem sixCap_budget : ((5065437 / 25000000)+(3831929 / 20000000)+(15245557 / 100000000)+(9846961 / 50000000)+3*(9846961 / 50000000)+(-212406155199 / 625000000000) : ℝ)<(249 / 250) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr DiskCovering.N23.Lower.Geometry.FourFanSingleCapCheck.sixCap_budget
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast
  convert hcast using 1
  norm_num

theorem sixOutside0 {a : ℝ} (ha : a∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.SharedEarShadow.port a+((803 / 1000) : ℝ)*a+((313 / 1000) : ℝ)*cap a≤((977149 / 5000000) : ℝ) := by
  have hsixOutside0D:=d_affine sixOutside0D_checked rfl ha
  have hsixOutside0D : basicCapacity .D U a≤((1183359 / 10000000) : ℝ)-((80279909 / 250000000) : ℝ)*a := by
    norm_num only [sixOutside0D, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixOutside0D ⊢
    exact hsixOutside0D
  have hsixOutside0F:=DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound sixOutside0F_checked
    concaveOn_normal DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixOutside0F : normal a≤((2357 / 12500) : ℝ)-((358824003 / 500000000) : ℝ)*a := by
    norm_num only [sixOutside0F, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixOutside0F ⊢
    exact hsixOutside0F
  have hsixOutside0C:=DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound sixOutside0C_checked
    concaveOn_wide DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixOutside0C : wide a≤((5190809 / 10000000) : ℝ)-((364916387733 / 125000000000) : ℝ)*a := by
    norm_num only [sixOutside0C, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixOutside0C ⊢
    exact hsixOutside0C
  simp only [cap,port]
  nlinarith only [hsixOutside0D,hsixOutside0F,hsixOutside0C]

theorem sixOutside1 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (3 / 50) a+((313 / 1000) : ℝ)*cap a≤((16546329 / 100000000) : ℝ) := by
  have hsixOutside1D:=d_affine sixOutside1D_checked rfl ha
  have hsixOutside1D : basicCapacity .D U a≤((271289 / 2500000) : ℝ)-((57456229 / 1000000000) : ℝ)*a := by
    norm_num only [sixOutside1D, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixOutside1D ⊢
    exact hsixOutside1D
  have hsixOutside1E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sixOutside1E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixOutside1E : pricedEnvelope .E U (3 / 50) a≤((14848059 / 100000000) : ℝ)-((295016200323 / 2000000000000) : ℝ)*a := by
    norm_num only [sixOutside1E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixOutside1E ⊢
    exact hsixOutside1E
  simp only [cap]
  nlinarith only [hsixOutside1D,hsixOutside1E]

theorem sixOutside2 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (3 / 50) a+((313 / 1000) : ℝ)*a≤((3035247 / 20000000) : ℝ) := by
  have hsixOutside2E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sixOutside2E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixOutside2E : pricedEnvelope .E U (3 / 50) a≤((3035247 / 20000000) : ℝ)-((313 / 1000) : ℝ)*a := by
    norm_num only [sixOutside2E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixOutside2E ⊢
    exact hsixOutside2E
  nlinarith only [hsixOutside2E]

theorem sixOutside3 {a : ℝ} (ha : a∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.SharedEarShadow.port a+((279 / 250) : ℝ)*a≤((1898123 / 10000000) : ℝ) := by
  have hsixOutside3F:=DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound sixOutside3F_checked
    concaveOn_normal DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixOutside3F : normal a≤((1035467 / 5000000) : ℝ)-((507747023 / 500000000) : ℝ)*a := by
    norm_num only [sixOutside3F, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixOutside3F ⊢
    exact hsixOutside3F
  have hsixOutside3C:=DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound sixOutside3C_checked
    concaveOn_wide DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixOutside3C : wide a≤((2760779 / 5000000) : ℝ)-((1724252977 / 500000000) : ℝ)*a := by
    norm_num only [sixOutside3C, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixOutside3C ⊢
    exact hsixOutside3C
  simp only [port]
  nlinarith only [hsixOutside3F,hsixOutside3C]

theorem sixOutside4 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (3 / 50) a+((279 / 250) : ℝ)*a≤((9668179 / 50000000) : ℝ) := by
  have hsixOutside4E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sixOutside4E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixOutside4E : pricedEnvelope .E U (3 / 50) a≤((9668179 / 50000000) : ℝ)-((279 / 250) : ℝ)*a := by
    norm_num only [sixOutside4E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixOutside4E ⊢
    exact hsixOutside4E
  nlinarith only [hsixOutside4E]

theorem sixOutside_budget : ((977149 / 5000000)+(16546329 / 100000000)+(3035247 / 20000000)+(1898123 / 10000000)+3*(9668179 / 50000000)+(-768005406521 / 2500000000000) : ℝ)<(977 / 1000) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr DiskCovering.N23.Lower.Geometry.FourFanSingleCapCheck.sixOutside_budget
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast
  convert hcast using 1
  norm_num

theorem sixTipShort0 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (3 / 50) a+((181 / 500) : ℝ)*a+((221 / 250) : ℝ)*cap a≤((21789689 / 100000000) : ℝ) := by
  have hsixTipShort0D:=d_affine sixTipShort0D_checked rfl ha
  have hsixTipShort0D : basicCapacity .D U a≤((1163603 / 10000000) : ℝ)-((142337741 / 500000000) : ℝ)*a := by
    norm_num only [sixTipShort0D, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixTipShort0D ⊢
    exact hsixTipShort0D
  have hsixTipShort0E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sixTipShort0E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixTipShort0E : pricedEnvelope .E U (3 / 50) a≤((16646563 / 100000000) : ℝ)-((169543359239 / 250000000000) : ℝ)*a := by
    norm_num only [sixTipShort0E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixTipShort0E ⊢
    exact hsixTipShort0E
  simp only [cap]
  nlinarith only [hsixTipShort0D,hsixTipShort0E]

theorem sixTipShort1 {a : ℝ} (ha : a∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.SharedEarShadow.port a+((221 / 250) : ℝ)*cap a≤((21292467 / 100000000) : ℝ) := by
  have hsixTipShort1D:=d_affine sixTipShort1D_checked rfl ha
  have hsixTipShort1D : basicCapacity .D U a≤((1081717 / 10000000) : ℝ)-((3039723 / 200000000) : ℝ)*a := by
    norm_num only [sixTipShort1D, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixTipShort1D ⊢
    exact hsixTipShort1D
  have hsixTipShort1F:=DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound sixTipShort1F_checked
    concaveOn_normal DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixTipShort1F : normal a≤((26041 / 156250) : ℝ)-((9301109 / 250000000) : ℝ)*a := by
    norm_num only [sixTipShort1F, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixTipShort1F ⊢
    exact hsixTipShort1F
  have hsixTipShort1C:=DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound sixTipShort1C_checked
    concaveOn_wide DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixTipShort1C : wide a≤((4937887 / 10000000) : ℝ)-((42598110317 / 25000000000) : ℝ)*a := by
    norm_num only [sixTipShort1C, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixTipShort1C ⊢
    exact hsixTipShort1C
  simp only [cap,port]
  nlinarith only [hsixTipShort1D,hsixTipShort1F,hsixTipShort1C]

theorem sixTipShort2 {a : ℝ} (ha : a∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.SharedEarShadow.port a+((27 / 40) : ℝ)*a≤((3342271 / 20000000) : ℝ) := by
  have hsixTipShort2F:=DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound sixTipShort2F_checked
    concaveOn_normal DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixTipShort2F : normal a≤((338413 / 2000000) : ℝ)-((119511947 / 500000000) : ℝ)*a := by
    norm_num only [sixTipShort2F, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixTipShort2F ⊢
    exact hsixTipShort2F
  have hsixTipShort2C:=DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound sixTipShort2C_checked
    concaveOn_wide DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixTipShort2C : wide a≤((4992477 / 10000000) : ℝ)-((1230488053 / 500000000) : ℝ)*a := by
    norm_num only [sixTipShort2C, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixTipShort2C ⊢
    exact hsixTipShort2C
  simp only [port]
  nlinarith only [hsixTipShort2F,hsixTipShort2C]

theorem sixTipShort3 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (3 / 50) a+((623 / 500) : ℝ)*a≤((20240007 / 100000000) : ℝ) := by
  have hsixTipShort3E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sixTipShort3E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixTipShort3E : pricedEnvelope .E U (3 / 50) a≤((20240007 / 100000000) : ℝ)-((623 / 500) : ℝ)*a := by
    norm_num only [sixTipShort3E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixTipShort3E ⊢
    exact hsixTipShort3E
  nlinarith only [hsixTipShort3E]

theorem sixTipShort4 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (3 / 50) a+((623 / 500) : ℝ)*a≤((20240007 / 100000000) : ℝ) := by
  have hsixTipShort4E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sixTipShort4E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixTipShort4E : pricedEnvelope .E U (3 / 50) a≤((20240007 / 100000000) : ℝ)-((623 / 500) : ℝ)*a := by
    norm_num only [sixTipShort4E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixTipShort4E ⊢
    exact hsixTipShort4E
  nlinarith only [hsixTipShort4E]

theorem sixTipShort_budget : ((21789689 / 100000000)+(21292467 / 100000000)+(3342271 / 20000000)+(20240007 / 100000000)+3*(20240007 / 100000000)+(-2050775941447 / 5000000000000) : ℝ)<(499 / 500) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr DiskCovering.N23.Lower.Geometry.FourFanSingleCapCheck.sixTipShort_budget
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast
  convert hcast using 1
  norm_num

theorem sixTipLong0 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (3 / 50) a+((79 / 200) : ℝ)*a+((761 / 1000) : ℝ)*cap a≤((5254251 / 25000000) : ℝ) := by
  have hsixTipLong0D:=d_affine sixTipLong0D_checked rfl ha
  have hsixTipLong0D : basicCapacity .D U a≤((290331 / 2500000) : ℝ)-((140143077 / 500000000) : ℝ)*a := by
    norm_num only [sixTipLong0D, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixTipLong0D ⊢
    exact hsixTipLong0D
  have hsixTipLong0E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sixTipLong0E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixTipLong0E : pricedEnvelope .E U (3 / 50) a≤((8299083 / 50000000) : ℝ)-((668851118403 / 1000000000000) : ℝ)*a := by
    norm_num only [sixTipLong0E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixTipLong0E ⊢
    exact hsixTipLong0E
  simp only [cap]
  nlinarith only [hsixTipLong0D,hsixTipLong0E]

theorem sixTipLong1 {a : ℝ} (ha : a∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.TallFanPhase.tallPort a+((761 / 1000) : ℝ)*cap a≤((20354031 / 100000000) : ℝ) := by
  have hsixTipLong1D:=d_affine sixTipLong1D_checked rfl ha
  have hsixTipLong1D : basicCapacity .D U a≤((8653 / 80000) : ℝ)-((2440821 / 200000000) : ℝ)*a := by
    norm_num only [sixTipLong1D, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixTipLong1D ⊢
    exact hsixTipLong1D
  have hsixTipLong1C:=DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound sixTipLong1C_checked
    concaveOn_wide DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixTipLong1C : wide a≤((4931791 / 10000000) : ℝ)-((150342535219 / 100000000000) : ℝ)*a := by
    norm_num only [sixTipLong1C, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixTipLong1C ⊢
    exact hsixTipLong1C
  simp only [cap,DiskCovering.N23.Lower.Geometry.TallFanPhase.tallPort]
  nlinarith only [hsixTipLong1D,hsixTipLong1C,tip_bound]

theorem sixTipLong2 {a : ℝ} (ha : a∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.TallFanPhase.tallPort a+((157 / 250) : ℝ)*a≤((4105587 / 25000000) : ℝ) := by
  have hsixTipLong2C:=DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound sixTipLong2C_checked
    concaveOn_wide DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixTipLong2C : wide a≤((5005351 / 10000000) : ℝ)-((314 / 125) : ℝ)*a := by
    norm_num only [sixTipLong2C, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixTipLong2C ⊢
    exact hsixTipLong2C
  simp only [DiskCovering.N23.Lower.Geometry.TallFanPhase.tallPort]
  nlinarith only [hsixTipLong2C,tip_bound]

theorem sixTipLong3 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (3 / 50) a+((289 / 250) : ℝ)*a≤((1961093 / 10000000) : ℝ) := by
  have hsixTipLong3E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sixTipLong3E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixTipLong3E : pricedEnvelope .E U (3 / 50) a≤((1961093 / 10000000) : ℝ)-((289 / 250) : ℝ)*a := by
    norm_num only [sixTipLong3E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixTipLong3E ⊢
    exact hsixTipLong3E
  nlinarith only [hsixTipLong3E]

theorem sixTipLong4 {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (3 / 50) a+((289 / 250) : ℝ)*a≤((1961093 / 10000000) : ℝ) := by
  have hsixTipLong4E:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sixTipLong4E_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hsixTipLong4E : pricedEnvelope .E U (3 / 50) a≤((1961093 / 10000000) : ℝ)-((289 / 250) : ℝ)*a := by
    norm_num only [sixTipLong4E, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hsixTipLong4E ⊢
    exact hsixTipLong4E
  nlinarith only [hsixTipLong4E]

theorem sixTipLong_budget : ((5254251 / 25000000)+(20354031 / 100000000)+(4105587 / 25000000)+(1961093 / 10000000)+3*(1961093 / 10000000)+(-1827013044371 / 5000000000000) : ℝ)<(499 / 500) := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr DiskCovering.N23.Lower.Geometry.FourFanSingleCapCheck.sixTipLong_budget
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg, Int.cast_ofNat] at hcast
  convert hcast using 1
  norm_num

end
end DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice
