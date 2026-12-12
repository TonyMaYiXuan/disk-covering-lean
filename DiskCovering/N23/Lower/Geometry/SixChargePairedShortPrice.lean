module

public import DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceInput

@[expose] public section

/-! Four original E charges and the two ports of one original patch.
The two patch ports have distinct actual E mates. Pairing each half-J
with its own E mate retains the max and gives the common negative
slope (p+h)/2. Only the old E/J records at 6/125 are reused.

The two unmatched E charges contribute at most two gap caps. The six
original arcs supply 1-9*gapCap in a fifteen-owner zero-repeat cover.
No cap, fan-length, or patch-adjacency premise enters this price.
-/
namespace DiskCovering.N23.Lower.Geometry.SixChargePairedShortPrice
open Root (U gapCap)

open Energy.SupportCapacity
open scoped BigOperators

abbrev Certificate := DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceCertificate.Pair

def normalSlope (d : Certificate) : ℚ := DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceCertificate.slope d.normal
def halfSlope (d : Certificate) : ℚ := DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceCertificate.slope d.patch/2
def pairSlope (d : Certificate) : ℚ := (normalSlope d+halfSlope d)/2
def normalIntercept (d : Certificate) : ℚ := DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceCertificate.intercept d.normal
def patchIntercept (d : Certificate) : ℚ := DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceCertificate.intercept d.patch
def budget (d : Certificate) : ℚ :=
  4*normalIntercept d+patchIntercept d+
    (11*pairSlope d-2*normalSlope d)*gapCap-pairSlope d
def limit : ℚ := 1249/1250

def Facts (d : Certificate) : Prop :=
  0≤normalSlope d ∧ normalSlope d≤halfSlope d ∧ budget d≤limit

instance (d : Certificate) : Decidable (Facts d) := by
  unfold Facts
  infer_instance

def check (d : Certificate) : Bool :=
  DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceCertificate.pairCheck d (6/125) && decide (Facts d)

theorem check_parts {d : Certificate} (h : check d=true) :
    DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceCertificate.pairCheck d (6/125)=true ∧ Facts d := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1,of_decide_eq_true h.2⟩

def actual : Certificate := DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceInput.certificate.at48

/-- The two old point checks are inherited. Only the new rational
accounting is evaluated again; no new native gate is introduced. -/
theorem facts_checked : Facts actual := by decide +kernel

theorem checked : check actual=true := by
  have hp := (DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceCertificate.check_parts
    DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceInput.checked).1
  change DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceCertificate.pairCheck actual (6/125)=true at hp
  simp only [check,hp,Bool.true_and,decide_eq_true_eq]
  exact facts_checked

theorem rejects_wrong_kind :
    check {actual with normal:={actual.normal with kind:=.J}}=false := by
  have hp : DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceCertificate.pairCheck
      {actual with normal:={actual.normal with kind:=.J}} (6/125)=false := by
    simp [DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceCertificate.pairCheck,
      DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceCertificate.PairFacts]
  simp only [check,hp,Bool.false_and]

theorem rejects_wrong_phase_price :
    check {actual with patch:={actual.patch with eta:=1/100}}=false := by
  have hp : DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceCertificate.pairCheck
      {actual with patch:={actual.patch with eta:=1/100}} (6/125)=false := by
    norm_num [DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceCertificate.pairCheck,
      DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceCertificate.PairFacts]
  simp only [check,hp,Bool.false_and]

noncomputable section

theorem normal_line {d : Certificate} (h : check d=true) {a : ℝ}
    (ha : a∈physicalDomain U) :
    pricedEnvelope .E U 0 a≤(normalIntercept d : ℝ)-(normalSlope d : ℝ)*a :=
  DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceCertificate.normal_line (check_parts h).1 ha

/-- The max belongs to the actual paired port. This inequality does
not replace it by an independently chosen arc or phase. -/
theorem pair_line {d : Certificate} (h : check d=true) {a b : ℝ}
    (ha : a∈physicalDomain U) (hb : b∈physicalDomain U) :
    pricedEnvelope .E U 0 a+pricedEnvelope .J U 0 (max a b)/2≤
      (normalIntercept d : ℝ)+(patchIntercept d : ℝ)/2-
        (pairSlope d : ℝ)*(a+b) := by
  have he := normal_line h ha
  have hj := DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceCertificate.patch_line (check_parts h).1
    (DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate.max_physical ha hb)
  have hf := (check_parts h).2
  have hp : (0 : ℝ)≤(normalSlope d : ℝ) := by exact_mod_cast hf.1
  have hph : (normalSlope d : ℝ)≤(halfSlope d : ℝ) := by exact_mod_cast hf.2.1
  have hm := DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceCertificate.weighted_max_lower
    (x:=a) (y:=b) hp hph
  change pricedEnvelope .J U 0 (max a b)≤
    (patchIntercept d : ℝ)-
      (DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceCertificate.slope d.patch : ℝ)*max a b at hj
  norm_num only [pairSlope,halfSlope,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat] at hm ⊢
  nlinarith only [he,hj,hm]

/-- A generic four-element E family and an injective choice of the
two actual mates. The remaining E family has exactly two elements.
-/
theorem sound {d : Certificate} (h : check d=true)
    (hA : maxArc U≤(gapCap : ℝ))
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card ι=4) (m : Fin 2→ι) (hm : Function.Injective m)
    (a : ι→ℝ) (b : Fin 2→ℝ)
    (ha : ∀i,a i∈physicalDomain U) (hb : ∀j,b j∈physicalDomain U)
    (hresource : 1-9*(gapCap : ℝ)≤(∑ i,a i)+(∑ j,b j)) :
    (∑ i,pricedEnvelope .E U 0 (a i))+
      (∑ j,pricedEnvelope .J U 0 (max (a (m j)) (b j))/2)≤(limit : ℝ) := by
  classical
  have hne : m 0≠m 1 := fun he=>by
    have hh : (0 : Fin 2)=1 := hm he
    norm_num at hh
  let R : Finset ι := Finset.univ\{m 0,m 1}
  have hR : R.card=2 := by
    dsimp only [R]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ,hcard,Finset.card_pair hne]
  have split (v : ι→ℝ) : (∑ i,v i)=(∑ i∈R,v i)+v (m 0)+v (m 1) := by
    have hs : (∑ i∈R,v i)=(∑ i,v i)-(v (m 0)+v (m 1)) := by
      dsimp only [R]
      rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ _),Finset.sum_pair hne]
    linarith only [hs]
  have hzero := pair_line h (ha (m 0)) (hb 0)
  have hone := pair_line h (ha (m 1)) (hb 1)
  have hrest := Finset.sum_le_sum (s:=R) (fun i _=>normal_line h (ha i))
  simp only [Finset.sum_sub_distrib,Finset.sum_const,hR,nsmul_eq_mul,
    Nat.cast_ofNat,←Finset.mul_sum] at hrest
  have hcap : (∑ i∈R,a i)≤2*(gapCap : ℝ) := by
    have hh := Finset.sum_le_sum (s:=R) (fun i _=>(ha i).2.trans hA)
    simpa only [Finset.sum_const,hR,nsmul_eq_mul,Nat.cast_ofNat] using hh
  have hf := (check_parts h).2
  have hp : (0 : ℝ)≤(normalSlope d : ℝ) := by exact_mod_cast hf.1
  have hph : (normalSlope d : ℝ)≤(halfSlope d : ℝ) := by exact_mod_cast hf.2.1
  have hr : (0 : ℝ)≤(pairSlope d : ℝ) := by
    norm_num only [pairSlope,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat]
    linarith only [hp,hph]
  have hrp : (0 : ℝ)≤(pairSlope d : ℝ)-(normalSlope d : ℝ) := by
    norm_num only [pairSlope,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat]
    linarith only [hph]
  have htot := mul_le_mul_of_nonneg_left hresource hr
  have hrem := mul_le_mul_of_nonneg_left hcap hrp
  have hprice : (budget d : ℝ)≤(limit : ℝ) := by exact_mod_cast hf.2.2
  norm_num only [budget,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat] at hprice
  rw [split a] at htot
  rw [split (fun i=>pricedEnvelope .E U 0 (a i))]
  simp only [Fin.sum_univ_two] at htot ⊢
  nlinarith only [hzero,hone,hrest,htot,hrem,hprice]

theorem envelope_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card ι=4) (m : Fin 2→ι) (hm : Function.Injective m)
    (a : ι→ℝ) (b : Fin 2→ℝ)
    (ha : ∀i,a i∈physicalDomain U) (hb : ∀j,b j∈physicalDomain U)
    (hresource : 1-9*(gapCap : ℝ)≤(∑ i,a i)+(∑ j,b j)) :
    (∑ i,pricedEnvelope .E U 0 (a i))+
      (∑ j,pricedEnvelope .J U 0 (max (a (m j)) (b j))/2)≤(limit : ℝ) :=
  sound checked Classification.CapacityBounds.maxArc_le_gapCap
    hcard m hm a b ha hb hresource

theorem envelope_strict
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card ι=4) (m : Fin 2→ι) (hm : Function.Injective m)
    (a : ι→ℝ) (b : Fin 2→ℝ)
    (ha : ∀i,a i∈physicalDomain U) (hb : ∀j,b j∈physicalDomain U)
    (hresource : 1-9*(gapCap : ℝ)≤(∑ i,a i)+(∑ j,b j)) :
    (∑ i,pricedEnvelope .E U 0 (a i))+
      (∑ j,pricedEnvelope .J U 0 (max (a (m j)) (b j))/2)<1 :=
  (envelope_bound hcard m hm a b ha hb hresource).trans_lt (by norm_num [limit])

end
end DiskCovering.N23.Lower.Geometry.SixChargePairedShortPrice
