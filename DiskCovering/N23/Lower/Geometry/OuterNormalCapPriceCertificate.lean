module

public import DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceCertificate

@[expose] public section

/-! Two cap positions share one parameterized NP/cap price kernel.
Every point is reused: 71/1000, 3/40, 31/600, and the existing J row
at 6/125. Each actual consumer retains the original four paired maxima.
-/
namespace DiskCovering.N23.Lower.Geometry.OuterNormalCapPriceCertificate
open Root (U gapCap)

open Energy.SupportCapacity DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceCertificate
open scoped BigOperators

structure PriceCertificate where
  low : DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceCertificate.Pair
  high : DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceCertificate.Pair
  cap : DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceCertificate.Pair
  price : ℚ
  npCap : ℚ
  capCap : ℚ
  deriving DecidableEq, Repr

def capAnchor : ℚ := 31/600
def resource : ℚ := 1-5*gapCap
def outerPrice : ℚ := 1873/1000
def outerNppCap : ℚ := 778858/1000000
def outerNPCap : ℚ := 523972/1000000
def middleNPCap : ℚ := 508772/1000000
def capBound : ℚ := 311106/1000000
def outerLimit : ℚ := 999737/1000000
def middleLimit : ℚ := 99973/100000

def theta (d : PriceCertificate) : ℚ :=
  (2*d.price-bSlope d.low)/(bSlope d.high-bSlope d.low)

def npNormalSlope (d : PriceCertificate) : ℚ :=
  theta d*slope d.high.normal+(1-theta d)*slope d.low.normal

def npPatchSlope (d : PriceCertificate) : ℚ :=
  (theta d*slope d.high.patch+(1-theta d)*slope d.low.patch)/2

def npIntercept (d : PriceCertificate) : ℚ :=
  theta d*bIntercept d.high+(1-theta d)*bIntercept d.low

def capSlope (d : PriceCertificate) : ℚ := bSlope d.cap/2
def capBase (d : PriceCertificate) : ℚ := bIntercept d.cap-2*capSlope d*capAnchor

def PriceFacts (d : PriceCertificate) : Prop :=
  0≤d.price ∧
  (0≤theta d ∧ theta d≤1 ∧ npNormalSlope d+npPatchSlope d=2*d.price ∧
    d.price≤npPatchSlope d) ∧
  (0≤slope d.cap.normal ∧ slope d.cap.normal≤slope d.cap.patch/2 ∧
    capSlope d≤d.price) ∧
  (npIntercept d≤d.npCap ∧ capBase d≤d.capCap)

instance (d : PriceCertificate) : Decidable (PriceFacts d) := by
  unfold PriceFacts
  infer_instance

def checkPrices (d : PriceCertificate) : Bool :=
  pairCheck d.low (71/1000) && pairCheck d.high (3/40) &&
    pairCheck d.cap capAnchor && decide (PriceFacts d)

theorem price_parts {d : PriceCertificate} (h : checkPrices d=true) :
    pairCheck d.low (71/1000)=true ∧ pairCheck d.high (3/40)=true ∧
      pairCheck d.cap capAnchor=true ∧ PriceFacts d := by
  unfold checkPrices at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,of_decide_eq_true h.2⟩

structure Certificate where
  npp : DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate.Certificate
  prices : PriceCertificate
  deriving DecidableEq, Repr

def Facts (d : Certificate) : Prop :=
  (d.npp.e=d.prices.low.normal ∧ d.npp.j=d.prices.low.patch ∧
    d.npp.e.eta=0 ∧ d.npp.price=d.prices.price ∧ d.npp.intercept=outerNppCap) ∧
  (d.prices.price=outerPrice ∧ d.prices.npCap=outerNPCap ∧ d.prices.capCap=capBound)

instance (d : Certificate) : Decidable (Facts d) := by
  unfold Facts
  infer_instance

def check (d : Certificate) : Bool :=
  DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate.check d.npp && checkPrices d.prices && decide (Facts d)

theorem check_parts {d : Certificate} (h : check d=true) :
    DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate.check d.npp=true ∧ checkPrices d.prices=true ∧ Facts d := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1,h.1.2,of_decide_eq_true h.2⟩

structure MiddleCertificate where
  prices : PriceCertificate
  extraPatch : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate
  deriving DecidableEq, Repr

def MiddleFacts (d : MiddleCertificate) : Prop :=
  (d.extraPatch.kind=.J ∧ d.extraPatch.eta=0 ∧ d.extraPatch.anchor=6/125) ∧
  (d.prices.price=slope d.extraPatch/2 ∧ d.prices.npCap=middleNPCap ∧
    d.prices.capCap=capBound) ∧
  2*d.prices.npCap+d.prices.capCap+intercept d.extraPatch/2-
    d.prices.price*(resource-27/100)≤middleLimit

instance (d : MiddleCertificate) : Decidable (MiddleFacts d) := by
  unfold MiddleFacts
  infer_instance

def checkMiddle (d : MiddleCertificate) : Bool :=
  checkPrices d.prices && DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.extraPatch && decide (MiddleFacts d)

theorem middle_parts {d : MiddleCertificate} (h : checkMiddle d=true) :
    checkPrices d.prices=true ∧ DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.extraPatch=true ∧ MiddleFacts d := by
  unfold checkMiddle at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1,h.1.2,of_decide_eq_true h.2⟩

noncomputable section

/-- One proof for both chosen prices. The convex-combined half-J
coefficient is at least q, and the total negative coefficient is 2q.
The actual paired max is retained in either ordering of its two arcs. -/
theorem np_bound {d : PriceCertificate} (h : checkPrices d=true) {c a : ℝ}
    (hc : c∈physicalDomain U) (ha : a∈physicalDomain U) :
    pricedEnvelope .E U 0 c+pricedEnvelope .J U 0 (max c a)/2≤
      (d.npCap : ℝ)-(d.price : ℝ)*(c+a) := by
  obtain ⟨hl,hh,_,hq,hθ,_,hcap⟩ := price_parts h
  have hEl := normal_line hl hc
  have hJl := patch_line hl (DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate.max_physical hc ha)
  have hEh := normal_line hh hc
  have hJh := patch_line hh (DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate.max_physical hc ha)
  have hlow : pricedEnvelope .E U 0 c+pricedEnvelope .J U 0 (max c a)/2≤
      (bIntercept d.low : ℝ)-(slope d.low.normal : ℝ)*c-
        (slope d.low.patch : ℝ)/2*max c a := by
    norm_num only [bIntercept,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat]
    linarith only [hEl,hJl]
  have hhigh : pricedEnvelope .E U 0 c+pricedEnvelope .J U 0 (max c a)/2≤
      (bIntercept d.high : ℝ)-(slope d.high.normal : ℝ)*c-
        (slope d.high.patch : ℝ)/2*max c a := by
    norm_num only [bIntercept,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat]
    linarith only [hEh,hJh]
  have hθ0 : (0 : ℝ)≤(theta d : ℝ) := by exact_mod_cast hθ.1
  have hθ1 : (theta d : ℝ)≤1 := by exact_mod_cast hθ.2.1
  have hlw := mul_le_mul_of_nonneg_left hlow (sub_nonneg.mpr hθ1)
  have hhw := mul_le_mul_of_nonneg_left hhigh hθ0
  have hmix : pricedEnvelope .E U 0 c+pricedEnvelope .J U 0 (max c a)/2≤
      (npIntercept d : ℝ)-(npNormalSlope d : ℝ)*c-(npPatchSlope d : ℝ)*max c a := by
    norm_num only [npIntercept,npNormalSlope,npPatchSlope,Rat.cast_add,
      Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    nlinarith only [hlw,hhw]
  have hs : (npNormalSlope d : ℝ)+(npPatchSlope d : ℝ)=2*(d.price : ℝ) := by
    exact_mod_cast hθ.2.2.1
  have hJ : (d.price : ℝ)≤(npPatchSlope d : ℝ) := by exact_mod_cast hθ.2.2.2
  have hq0 : (0 : ℝ)≤(d.price : ℝ) := by exact_mod_cast hq
  have hm₀ := mul_le_mul_of_nonneg_left (le_max_right c a) hq0
  have hm₁ := mul_le_mul_of_nonneg_left (le_max_left c a) (sub_nonneg.mpr hJ)
  have hid := congrArg (fun y : ℝ=>y*c) hs
  have hi : (npIntercept d : ℝ)≤(d.npCap : ℝ) := by exact_mod_cast hcap.1
  nlinarith only [hmix,hm₀,hm₁,hid,hi]

/-- The cap NP pair shares the prescribed 31/600 anchor. Its two raw
arc coefficients are combined only after applying the max inequality. -/
theorem cap_bound {d : PriceCertificate} (h : checkPrices d=true) {c z γ : ℝ}
    (hc : c∈physicalDomain U) (hz : z∈physicalDomain U)
    (hcap : c+z+γ≤27/100) (hγ : γ≤1/6) :
    pricedEnvelope .E U 0 c+pricedEnvelope .J U 0 (max c z)/2+
      (d.price : ℝ)*(c+z+γ)≤(d.capCap : ℝ)+(d.price : ℝ)*(27/100) := by
  obtain ⟨_,_,hc0,_,_,hs,hfinal⟩ := price_parts h
  have he := normal_line hc0 hc
  have hj := patch_line hc0 (DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate.max_physical hc hz)
  have hm := weighted_max_lower (x:=c) (y:=z)
    (show (0 : ℝ)≤(slope d.cap.normal : ℝ) by exact_mod_cast hs.1)
    (show (slope d.cap.normal : ℝ)≤(slope d.cap.patch : ℝ)/2 by exact_mod_cast hs.2.1)
  have hk0 : (0 : ℝ)≤(capSlope d : ℝ) := by
    have hp : (0 : ℝ)≤(slope d.cap.normal : ℝ) := by exact_mod_cast hs.1
    have hq : (slope d.cap.normal : ℝ)≤(slope d.cap.patch : ℝ)/2 := by
      exact_mod_cast hs.2.1
    norm_num only [capSlope,bSlope,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat]
    linarith only [hp,hq]
  have hkq : (capSlope d : ℝ)≤(d.price : ℝ) := by exact_mod_cast hs.2.2
  have ht : pricedEnvelope .E U 0 c+pricedEnvelope .J U 0 (max c z)/2≤
      (bIntercept d.cap : ℝ)-(capSlope d : ℝ)*(c+z) := by
    norm_num only [bIntercept,capSlope,bSlope,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat]
    nlinarith only [he,hj,hm]
  have hfive := mul_le_mul_of_nonneg_left hcap (sub_nonneg.mpr hkq)
  have hshort := mul_le_mul_of_nonneg_left hγ hk0
  have hid : 2*(capAnchor : ℝ)+1/6=27/100 := by norm_num [capAnchor]
  have hidk := congrArg (fun y : ℝ=>(capSlope d : ℝ)*y) hid
  have hb : (bIntercept d.cap : ℝ)-2*(capSlope d : ℝ)*(capAnchor : ℝ)≤(d.capCap : ℝ) := by
    exact_mod_cast hfinal.2
  nlinarith only [ht,hfive,hshort,hidk,hb]

theorem npp_bound {d : Certificate} (h : check d=true)
    (hA : maxArc U≤(gapCap : ℝ)) {c w a : ℝ}
    (hc : c∈physicalDomain U) (hw : w∈physicalDomain U)
    (ha : a∈physicalDomain U) :
    pricedEnvelope .E U 0 c+
      (pricedEnvelope .J U 0 (max c w)+pricedEnvelope .J U 0 (max c a))/2≤
        (outerNppCap : ℝ)-(d.prices.price : ℝ)*(c+w+a) := by
  obtain ⟨hnpp,_,hn,_⟩ := check_parts h
  have he := DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate.sound hnpp hA hc hw ha
  simpa only [hn.2.2.1,hn.2.2.2.1,hn.2.2.2.2,Rat.cast_zero] using he

/-- Exterior cap: NPP(c1,w,a21), NP(c3,a23), cap NP(c4,z,gamma). -/
theorem paired_sound {d : Certificate} (h : check d=true)
    (hA : maxArc U≤(gapCap : ℝ)) {a : Fin 5→ℝ} {w z γ : ℝ}
    (ha : ∀i,a i∈physicalDomain U) (hw : w∈physicalDomain U) (hz : z∈physicalDomain U)
    (hresource : (resource : ℝ)≤(∑i,a i)+w+z+γ)
    (hcap : a 2+z+γ≤27/100) (hγ : γ≤1/6) :
    DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceCertificate.pairedCapacity a w z≤(outerLimit : ℝ) := by
  obtain ⟨_,hp,_,hf⟩ := check_parts h
  have hnpp := npp_bound h hA (ha 0) hw (ha 3)
  have hnp := np_bound hp (ha 1) (ha 4)
  have hcp := cap_bound hp (ha 2) hz hcap hγ
  rw [hf.1] at hnpp hnp hcp
  rw [hf.2.1] at hnp
  rw [hf.2.2] at hcp
  have hr := mul_le_mul_of_nonneg_left hresource
    (show (0 : ℝ)≤(outerPrice : ℝ) by norm_num [outerPrice])
  norm_num [Fin.sum_univ_succ] at hr
  have hbudget : (outerNppCap : ℝ)+(outerNPCap : ℝ)+(capBound : ℝ)+
      (outerPrice : ℝ)*(27/100)-(outerPrice : ℝ)*(resource : ℝ)≤(outerLimit : ℝ) := by
    norm_num [outerNppCap,outerNPCap,capBound,outerPrice,resource,outerLimit,gapCap]
  unfold DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceCertificate.pairedCapacity
  nlinarith only [hnpp,hnp,hcp,hr,hbudget]

theorem extra_patch_bound {d : MiddleCertificate} (h : checkMiddle d=true) {c a : ℝ}
    (hc : c∈physicalDomain U) (ha : a∈physicalDomain U) :
    pricedEnvelope .J U 0 (max c a)/2≤
      (intercept d.extraPatch : ℝ)/2-(d.prices.price : ℝ)*a := by
  obtain ⟨hp,hJ,htag,hq,_⟩ := middle_parts h
  have hj := row_line hJ (DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate.max_physical hc ha)
  rw [htag.1,htag.2.1] at hj
  norm_num only [Rat.cast_zero] at hj
  have hq0 : (0 : ℝ)≤(d.prices.price : ℝ) := by
    exact_mod_cast (price_parts hp).2.2.2.1
  have hs : (d.prices.price : ℝ)=(slope d.extraPatch : ℝ)/2 := by
    exact_mod_cast hq.1
  have hm := mul_le_mul_of_nonneg_left (le_max_right c a) hq0
  rw [hs] at hm ⊢
  linarith only [hj,hm]

/-- Middle cap: cap NP(c1,w,gamma), one original P port at a21,
NP(c3,a23), and NP(c4,z). The four original maxima remain intact. -/
theorem paired_middle_sound {d : MiddleCertificate} (h : checkMiddle d=true)
    {a : Fin 5→ℝ} {w z γ : ℝ}
    (ha : ∀i,a i∈physicalDomain U) (hw : w∈physicalDomain U) (hz : z∈physicalDomain U)
    (hresource : (resource : ℝ)≤(∑i,a i)+w+z+γ)
    (hcap : a 0+w+γ≤27/100) (hγ : γ≤1/6) :
    DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceCertificate.pairedCapacity a w z≤(middleLimit : ℝ) := by
  obtain ⟨hp,_,_,_,hf⟩ := middle_parts h
  have hcp := cap_bound hp (ha 0) hw hcap hγ
  have he := extra_patch_bound h (ha 0) (ha 3)
  have hn1 := np_bound hp (ha 1) (ha 4)
  have hn2 := np_bound hp (ha 2) hz
  have hq0 : (0 : ℝ)≤(d.prices.price : ℝ) := by
    exact_mod_cast (price_parts hp).2.2.2.1
  have hr := mul_le_mul_of_nonneg_left hresource hq0
  norm_num [Fin.sum_univ_succ] at hr
  have hb : 2*(d.prices.npCap : ℝ)+(d.prices.capCap : ℝ)+(intercept d.extraPatch : ℝ)/2-
      (d.prices.price : ℝ)*((resource : ℝ)-27/100)≤(middleLimit : ℝ) := by
    have hcast := (Rat.cast_le (K:=ℝ)).mpr hf
    norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_sub, Rat.cast_add,
      Rat.cast_mul] at hcast
    exact hcast
  unfold DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceCertificate.pairedCapacity
  nlinarith only [hcp,he,hn1,hn2,hr,hb]

end
end DiskCovering.N23.Lower.Geometry.OuterNormalCapPriceCertificate
