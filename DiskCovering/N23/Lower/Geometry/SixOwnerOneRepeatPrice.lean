module

public import DiskCovering.N23.Lower.Geometry.RepeatedOwnerNormalComparison
public import DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceInput

@[expose] public section

/-! Six different original owners, one of which supplies a merged
repeated-normal pair. The ordinary eta=0 tangent at the old 6/125
point prices all six owners; the analytic H-F comparison costs 1/15.
The total six-owner arc resource is supplied by the actual consumer.
No new certificate row or native gate is introduced.
-/
namespace DiskCovering.N23.Lower.Geometry.SixOwnerOneRepeatPrice
open Root (U gapCap)

open Energy.SupportCapacity
open scoped BigOperators

abbrev Certificate := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate
def slope (d : Certificate) : ℚ := DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceCertificate.slope d
def intercept (d : Certificate) : ℚ := DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceCertificate.intercept d
def budget (d : Certificate) : ℚ := 6*intercept d-slope d*(1-9*gapCap)+1/15
def limit : ℚ := 199/200

def Facts (d : Certificate) : Prop :=
  d.kind=.E ∧ d.eta=0 ∧ 0≤slope d ∧ budget d≤limit

instance (d : Certificate) : Decidable (Facts d) := by unfold Facts;infer_instance

def check (d : Certificate) : Bool := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d && decide (Facts d)

theorem check_parts {d : Certificate} (h : check d=true) :
    DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d=true ∧ Facts d := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1,of_decide_eq_true h.2⟩

theorem facts_checked : Facts DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceInput.normal48 := by decide +kernel

theorem checked : check DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceInput.normal48=true := by
  have hr := (DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceCertificate.pair_parts
    (DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceCertificate.check_parts DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceInput.checked).1).2.1
  change DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceInput.normal48=true at hr
  simp only [check,hr,Bool.true_and,decide_eq_true_eq]
  exact facts_checked

theorem rejects_wrong_kind :
    check {DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceInput.normal48 with kind:=.J}=false := by
  have hf : ¬Facts {DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceInput.normal48 with kind:=.J} := by
    intro h
    cases h.1
  have hd : decide (Facts {DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceInput.normal48 with kind:=.J})=false := by
    simp [hf]
  simp only [check,hd,Bool.and_false]

theorem rejects_wrong_phase_price :
    check {DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceInput.normal48 with eta:=1/100}=false := by
  have hf : ¬Facts {DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceInput.normal48 with eta:=1/100} := by
    intro h
    have hh : (1/100 : ℚ)=0 := h.2.1
    norm_num at hh
  have hd : decide (Facts {DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceInput.normal48 with eta:=1/100})=false :=
    decide_eq_false hf
  simp only [check,hd,Bool.and_false]

noncomputable section

theorem line_bound {d : Certificate} (h : check d=true) {a : ℝ}
    (ha : a∈physicalDomain U) :
    pricedEnvelope .E U 0 a≤(intercept d : ℝ)-(slope d : ℝ)*a := by
  obtain ⟨hr,hk,hη,_⟩ := check_parts h
  have hl := DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceCertificate.row_line hr ha
  simpa only [hk,hη,Rat.cast_zero,intercept,slope] using hl

theorem sound {d : Certificate} (h : check d=true)
    {ι : Type*} [DecidableEq ι] (I : Finset ι) (hc : I.card=6)
    (a : ι→ℝ) (ha : ∀i∈I,a i∈physicalDomain U)
    (hresource : 1-9*(gapCap : ℝ)≤∑i∈I,a i) :
    (∑i∈I,pricedEnvelope .E U 0 (a i))+1/15≤(limit : ℝ) := by
  obtain ⟨_,_,_,hp,hbudget⟩ := check_parts h
  have hl := Finset.sum_le_sum (s:=I) (fun i hi=>line_bound h (ha i hi))
  simp only [Finset.sum_sub_distrib,Finset.sum_const,hc,nsmul_eq_mul,
    Nat.cast_ofNat,←Finset.mul_sum] at hl
  have hpr : (0 : ℝ)≤(slope d : ℝ) := by exact_mod_cast hp
  have hm := mul_le_mul_of_nonneg_left hresource hpr
  have hb : (budget d : ℝ)≤(limit : ℝ) := by exact_mod_cast hbudget
  norm_num only [budget,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,
    Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at hb
  nlinarith only [hl,hm,hb]

theorem finset_bound {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (hc : I.card=6) (a : ι→ℝ)
    (ha : ∀i∈I,a i∈physicalDomain U)
    (hresource : 1-9*(gapCap : ℝ)≤∑i∈I,a i) :
    (∑i∈I,pricedEnvelope .E U 0 (a i))+1/15≤(limit : ℝ) :=
  sound checked I hc a ha hresource

theorem finset_strict {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (hc : I.card=6) (a : ι→ℝ)
    (ha : ∀i∈I,a i∈physicalDomain U)
    (hresource : 1-9*(gapCap : ℝ)≤∑i∈I,a i) :
    (∑i∈I,pricedEnvelope .E U 0 (a i))+1/15<1 :=
  (finset_bound I hc a ha hresource).trans_lt (by norm_num [limit])

end
end DiskCovering.N23.Lower.Geometry.SixOwnerOneRepeatPrice
