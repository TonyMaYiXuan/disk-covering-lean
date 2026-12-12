module

public import DiskCovering.N23.Lower.Geometry.EarSevenPriceInput

@[expose] public section

/-! Five original charges coupled to a two-port cap. Only the three
prescribed eta=0 E/J points 6/125, 8/125 and 3/40 are accepted. Two
rational convex combinations have exactly the common charge price 5/2.
The cap-port version keeps both original max expressions. It uses
nonnegative negative slopes, without a separate global antitonicity API.
-/
namespace DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceCertificate
open Root (U gapCap)

open Energy.SupportCapacity
open scoped BigOperators

structure Pair where
  normal : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate
  patch : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate
  deriving DecidableEq, Repr

structure Certificate where
  at48 : Pair
  at64 : Pair
  at75 : Pair
  deriving DecidableEq, Repr

def PairFacts (p : Pair) (a : ℚ) : Prop :=
  p.normal.kind=.E ∧ p.patch.kind=.J ∧ p.normal.eta=0 ∧ p.patch.eta=0 ∧
    p.normal.anchor=a ∧ p.patch.anchor=a

instance (p : Pair) (a : ℚ) : Decidable (PairFacts p a) := by
  unfold PairFacts
  infer_instance

def pairCheck (p : Pair) (a : ℚ) : Bool :=
  decide (PairFacts p a) && DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check p.normal &&
    DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check p.patch

def value (p : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate) : ℚ :=
  p.value-p.eta*p.phase+(DiskCovering.N23.Lower.Geometry.EarPriceCertificate.phaseError p).hi

def slope (p : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate) : ℚ :=
  (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope p).lo

def intercept (p : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate) : ℚ :=
  value p+(DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope p).hi*p.anchor

def bSlope (p : Pair) : ℚ := slope p.normal+slope p.patch/2
def bIntercept (p : Pair) : ℚ := intercept p.normal+intercept p.patch/2
def price : ℚ := 5/2
def resource : ℚ := 1-5*gapCap-27/100
def limit : ℚ := 993/1000

def coarseSlope : ℚ := 2*DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3
def coarseIntercept : ℚ := DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3+
  DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3+2*DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3*gapCap

def theta (d : Certificate) : ℚ :=
  (price-bSlope d.at48)/(bSlope d.at64-bSlope d.at48)

def lambda (d : Certificate) : ℚ :=
  (price-bSlope d.at48)/(coarseSlope-bSlope d.at48)

def middleSlope (d : Certificate) : ℚ := bSlope d.at75/2

def firstIntercept (d : Certificate) : ℚ :=
  theta d*bIntercept d.at64+(1-theta d)*bIntercept d.at48+
    intercept d.at64.patch/2+(price-slope d.at64.patch/2)*gapCap

def middleIntercept (d : Certificate) : ℚ :=
  bIntercept d.at75+2*(price-middleSlope d)*gapCap

def lastIntercept (d : Certificate) : ℚ :=
  lambda d*coarseIntercept+(1-lambda d)*bIntercept d.at48

def firstCap : ℚ := 747378/1000000
def middleCap : ℚ := 621868/1000000
def lastCap : ℚ := 442869/1000000

def Facts (d : Certificate) : Prop :=
  (0≤theta d ∧ theta d≤1 ∧
    theta d*bSlope d.at64+(1-theta d)*bSlope d.at48=price) ∧
  (0≤lambda d ∧ lambda d≤1 ∧
    lambda d*coarseSlope+(1-lambda d)*bSlope d.at48=price) ∧
  (0≤slope d.at48.patch ∧ 0≤slope d.at64.patch ∧
    0≤slope d.at75.normal ∧ slope d.at75.normal≤slope d.at75.patch/2 ∧
    slope d.at64.patch/2≤price ∧ middleSlope d≤price) ∧
  (firstIntercept d≤firstCap ∧ middleIntercept d≤middleCap ∧ lastIntercept d≤lastCap)

instance (d : Certificate) : Decidable (Facts d) := by
  unfold Facts
  infer_instance

def check (d : Certificate) : Bool :=
  pairCheck d.at48 (6/125) && pairCheck d.at64 (8/125) &&
    pairCheck d.at75 (3/40) && decide (Facts d)

theorem pair_parts {p : Pair} {a : ℚ} (h : pairCheck p a=true) :
    PairFacts p a ∧ DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check p.normal=true ∧
      DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check p.patch=true := by
  unfold pairCheck at h
  simp only [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1,h.1.2,h.2⟩

theorem check_parts {d : Certificate} (h : check d=true) :
    pairCheck d.at48 (6/125)=true ∧ pairCheck d.at64 (8/125)=true ∧
      pairCheck d.at75 (3/40)=true ∧ Facts d := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,of_decide_eq_true h.2⟩

noncomputable section

/-- The two extra cap-port arguments do not consume additional resource.
They remain inside their actual paired max, and must be physical arcs. -/
def pairedCapacity (a : Fin 5→ℝ) (w z : ℝ) : ℝ :=
  (pricedEnvelope .E U 0 (a 0)+pricedEnvelope .J U 0 (max (a 0) w)/2+
    pricedEnvelope .J U 0 (max (a 0) (a 3))/2)+
  (pricedEnvelope .E U 0 (a 1)+pricedEnvelope .J U 0 (max (a 1) (a 4))/2)+
  (pricedEnvelope .E U 0 (a 2)+pricedEnvelope .J U 0 (max (a 2) z)/2)

def capacity (a : Fin 5→ℝ) : ℝ :=
  (pricedEnvelope .E U 0 (a 0)+pricedEnvelope .J U 0 (a 0)/2+
    pricedEnvelope .J U 0 (max (a 0) (a 3))/2)+
  (pricedEnvelope .E U 0 (a 1)+pricedEnvelope .J U 0 (max (a 1) (a 4))/2)+
  (pricedEnvelope .E U 0 (a 2)+pricedEnvelope .J U 0 (a 2)/2)

theorem row_line {p : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate}
    (h : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check p=true) {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope p.kind U p.eta a≤(intercept p : ℝ)-(slope p : ℝ)*a := by
  simpa only [intercept,value,slope,Rat.cast_add,Rat.cast_sub,Rat.cast_mul] using
    DiskCovering.N23.Lower.Geometry.EarPriceCertificate.linear_envelope h ha

theorem normal_line {p : Pair} {t : ℚ} (h : pairCheck p t=true)
    {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U 0 a≤(intercept p.normal : ℝ)-(slope p.normal : ℝ)*a := by
  obtain ⟨hf,hE,_⟩ := pair_parts h
  have he := row_line hE ha
  simpa only [hf.1,hf.2.2.1,Rat.cast_zero] using he

theorem patch_line {p : Pair} {t : ℚ} (h : pairCheck p t=true)
    {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .J U 0 a≤(intercept p.patch : ℝ)-(slope p.patch : ℝ)*a := by
  obtain ⟨hf,_,hJ⟩ := pair_parts h
  have hj := row_line hJ ha
  simpa only [hf.2.1,hf.2.2.2.1,Rat.cast_zero] using hj

/-- A cap endpoint can have a larger paired arc. Its negative tangent
slope makes the same B-line at the normal owner's arc valid. -/
theorem paired_b_line {p : Pair} {t : ℚ} (h : pairCheck p t=true)
    (hJ : 0≤slope p.patch) {a b : ℝ}
    (ha : a∈physicalDomain U) (hb : b∈physicalDomain U) (hab : a≤b) :
    pricedEnvelope .E U 0 a+pricedEnvelope .J U 0 b/2≤
      (bIntercept p : ℝ)-(bSlope p : ℝ)*a := by
  have he := normal_line h ha
  have hj := patch_line h hb
  have hm := mul_le_mul_of_nonneg_left hab
    (show (0 : ℝ)≤(slope p.patch : ℝ) by exact_mod_cast hJ)
  norm_num only [bIntercept,bSlope,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat]
  linarith only [he,hj,hm]

theorem coarse_b_line (hA : maxArc U≤(gapCap : ℝ)) {a b : ℝ}
    (ha : a∈physicalDomain U) (hb : b∈physicalDomain U) (hab : a≤b) :
    pricedEnvelope .E U 0 a+pricedEnvelope .J U 0 b/2≤
      (coarseIntercept : ℝ)-(coarseSlope : ℝ)*a := by
  have he := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normal3_checked hA ha
  have hj := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patch3_checked hA hb
  have he' : pricedEnvelope .E U 0 a≤
      (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3 : ℝ)+(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3 : ℝ)*
        ((gapCap : ℝ)-a) := by
    convert he using 1 <;>
      norm_num [DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normal3,DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3,
        DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3,gapCap]; ring
  have hj' : pricedEnvelope .J U 0 b≤
      2*((DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3 : ℝ)+(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3 : ℝ)*
        ((gapCap : ℝ)-b)) := by
    convert hj using 1 <;>
      norm_num [DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patch3,DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3,
        DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3,gapCap]; ring
  have hm := mul_le_mul_of_nonneg_left hab
    (show (0 : ℝ)≤(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3 : ℝ) by norm_num [DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3])
  norm_num only [coarseIntercept,coarseSlope,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat]
  linarith only [he',hj',hm]

theorem convex_line {f x I₀ I₁ s₀ s₁ θ q : ℝ}
    (h₀ : f≤I₀-s₀*x) (h₁ : f≤I₁-s₁*x)
    (hθ0 : 0≤θ) (hθ1 : θ≤1) (hq : θ*s₀+(1-θ)*s₁=q) :
    f≤θ*I₀+(1-θ)*I₁-q*x := by
  have hleft := mul_le_mul_of_nonneg_left h₀ hθ0
  have hright := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hθ1)
  have hid := congrArg (fun y : ℝ=>y*x) hq
  nlinarith only [hleft,hright,hid]

theorem first_block {d : Certificate} (h : check d=true)
    (hA : maxArc U≤(gapCap : ℝ)) {c a b : ℝ}
    (hc : c∈physicalDomain U) (ha : a∈physicalDomain U)
    (hb : b∈physicalDomain U) (hcb : c≤b) :
    pricedEnvelope .E U 0 c+pricedEnvelope .J U 0 b/2+
      pricedEnvelope .J U 0 (max c a)/2≤
        (firstIntercept d : ℝ)-(price : ℝ)*(c+a) := by
  obtain ⟨h48,h64,_,hθ,_,hs,_⟩ := check_parts h
  have hl := paired_b_line h48 hs.1 hc hb hcb
  have hh := paired_b_line h64 hs.2.1 hc hb hcb
  have hcq := convex_line hh hl
    (show (0 : ℝ)≤(theta d : ℝ) by exact_mod_cast hθ.1)
    (show (theta d : ℝ)≤1 by exact_mod_cast hθ.2.1)
    (show (theta d : ℝ)*(bSlope d.at64 : ℝ)+(1-(theta d : ℝ))*
      (bSlope d.at48 : ℝ)=(price : ℝ) by exact_mod_cast hθ.2.2)
  have hj := patch_line h64 (DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate.max_physical hc ha)
  have hm := mul_le_mul_of_nonneg_left (le_max_right c a)
    (show (0 : ℝ)≤(slope d.at64.patch : ℝ) by exact_mod_cast hs.2.1)
  have hq : (slope d.at64.patch : ℝ)/2≤(price : ℝ) := by
    exact_mod_cast hs.2.2.2.2.1
  have hpad := mul_le_mul_of_nonneg_left (ha.2.trans hA)
    (sub_nonneg.mpr hq)
  norm_num only [firstIntercept,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,
    Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  nlinarith only [hcq,hj,hm,hpad]

theorem weighted_max_lower {p h x y : ℝ} (hp : 0≤p) (hph : p≤h) :
    (p+h)/2*(x+y)≤p*x+h*max x y := by
  by_cases hxy : x≤y
  · rw [max_eq_right hxy]
    have hh := mul_nonneg (sub_nonneg.mpr hph) (sub_nonneg.mpr hxy)
    nlinarith only [hh]
  · rw [max_eq_left (le_of_not_ge hxy)]
    have hh := mul_nonneg (show 0≤p+h by linarith)
      (sub_nonneg.mpr (le_of_not_ge hxy))
    nlinarith only [hh]

theorem middle_block {d : Certificate} (h : check d=true)
    (hA : maxArc U≤(gapCap : ℝ)) {c a : ℝ}
    (hc : c∈physicalDomain U) (ha : a∈physicalDomain U) :
    pricedEnvelope .E U 0 c+pricedEnvelope .J U 0 (max c a)/2≤
      (middleIntercept d : ℝ)-(price : ℝ)*(c+a) := by
  obtain ⟨_,_,h75,_,_,hs,_⟩ := check_parts h
  have he := normal_line h75 hc
  have hj := patch_line h75 (DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate.max_physical hc ha)
  have hm := weighted_max_lower (x:=c) (y:=a)
    (show (0 : ℝ)≤(slope d.at75.normal : ℝ) by exact_mod_cast hs.2.2.1)
    (show (slope d.at75.normal : ℝ)≤(slope d.at75.patch : ℝ)/2 by
      exact_mod_cast hs.2.2.2.1)
  have hq : (middleSlope d : ℝ)≤(price : ℝ) := by exact_mod_cast hs.2.2.2.2.2
  have hsum : c+a≤2*(gapCap : ℝ) := by linarith [hc.2.trans hA,ha.2.trans hA]
  have hpad := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hq)
  norm_num only [middleIntercept,bIntercept,middleSlope,bSlope,
    Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] at hpad ⊢
  nlinarith only [he,hj,hm,hpad]

theorem last_block {d : Certificate} (h : check d=true)
    (hA : maxArc U≤(gapCap : ℝ)) {c b : ℝ}
    (hc : c∈physicalDomain U) (hb : b∈physicalDomain U) (hcb : c≤b) :
    pricedEnvelope .E U 0 c+pricedEnvelope .J U 0 b/2≤
      (lastIntercept d : ℝ)-(price : ℝ)*c := by
  obtain ⟨h48,_,_,_,hweight,hs,_⟩ := check_parts h
  have hcq := convex_line (coarse_b_line hA hc hb hcb)
    (paired_b_line h48 hs.1 hc hb hcb)
    (show (0 : ℝ)≤(lambda d : ℝ) by exact_mod_cast hweight.1)
    (show (lambda d : ℝ)≤1 by exact_mod_cast hweight.2.1)
    (show (lambda d : ℝ)*(coarseSlope : ℝ)+(1-(lambda d : ℝ))*
      (bSlope d.at48 : ℝ)=(price : ℝ) by exact_mod_cast hweight.2.2)
  simpa only [lastIntercept,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_one] using hcq

theorem paired_sound {d : Certificate} (h : check d=true)
    (hA : maxArc U≤(gapCap : ℝ)) {a : Fin 5→ℝ} {w z : ℝ}
    (ha : ∀i,a i∈physicalDomain U) (hw : w∈physicalDomain U) (hz : z∈physicalDomain U)
    (hsum : (resource : ℝ)≤∑i,a i) : pairedCapacity a w z≤(limit : ℝ) := by
  have hfirst := first_block h hA (ha 0) (ha 3)
    (DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate.max_physical (ha 0) hw) (le_max_left _ _)
  have hmiddle := middle_block h hA (ha 1) (ha 4)
  have hlast := last_block h hA (ha 2)
    (DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate.max_physical (ha 2) hz) (le_max_left _ _)
  have hc := (check_parts h).2.2.2.2.2.2
  have hc1 : (firstIntercept d : ℝ)≤(firstCap : ℝ) := by exact_mod_cast hc.1
  have hc2 : (middleIntercept d : ℝ)≤(middleCap : ℝ) := by exact_mod_cast hc.2.1
  have hc3 : (lastIntercept d : ℝ)≤(lastCap : ℝ) := by exact_mod_cast hc.2.2
  have hbudget : (firstCap : ℝ)+(middleCap : ℝ)+(lastCap : ℝ)-
      (price : ℝ)*(resource : ℝ)≤(limit : ℝ) := by
    norm_num [firstCap,middleCap,lastCap,price,resource,limit,gapCap]
  have hr := mul_le_mul_of_nonneg_left hsum
    (show (0 : ℝ)≤(price : ℝ) by norm_num [price])
  rw [Fin.sum_univ_five] at hr
  unfold pairedCapacity
  nlinarith only [hfirst,hmiddle,hlast,hc1,hc2,hc3,hbudget,hr]

theorem sound {d : Certificate} (h : check d=true)
    (hA : maxArc U≤(gapCap : ℝ)) {a : Fin 5→ℝ}
    (ha : ∀i,a i∈physicalDomain U) (hsum : (resource : ℝ)≤∑i,a i) :
    capacity a≤(limit : ℝ) := by
  simpa only [pairedCapacity,capacity,max_self] using
    paired_sound h hA ha (ha 0) (ha 2) hsum

end
end DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceCertificate
