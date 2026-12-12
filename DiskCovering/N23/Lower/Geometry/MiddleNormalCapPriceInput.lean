module

public import DiskCovering.N23.Lower.Geometry.OuterNormalCapPriceInput
meta import DiskCovering.N23.Lower.Geometry.OuterNormalCapPriceInput

@[expose] public section

/-! The middle-normal price is the exact lower half-slope of the
already checked J record at 6/125. There is no new point or decimal
choice of price. The NP/cap proofs are the shared parameterized kernel. -/
namespace DiskCovering.N23.Lower.Geometry.MiddleNormalCapPriceInput
open Root (U gapCap)

open Energy.SupportCapacity
open scoped BigOperators

def price : ℚ := DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceCertificate.slope DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceInput.patch48/2

def prices : DiskCovering.N23.Lower.Geometry.OuterNormalCapPriceCertificate.PriceCertificate :=
  { DiskCovering.N23.Lower.Geometry.OuterNormalCapPriceInput.prices with
    price:=price, npCap:=DiskCovering.N23.Lower.Geometry.OuterNormalCapPriceCertificate.middleNPCap }

def certificate : DiskCovering.N23.Lower.Geometry.OuterNormalCapPriceCertificate.MiddleCertificate where
  prices := prices
  extraPatch := DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceInput.patch48

theorem checked : DiskCovering.N23.Lower.Geometry.OuterNormalCapPriceCertificate.checkMiddle certificate=true := by native_decide

theorem prices_checked : DiskCovering.N23.Lower.Geometry.OuterNormalCapPriceCertificate.checkPrices prices=true :=
  (DiskCovering.N23.Lower.Geometry.OuterNormalCapPriceCertificate.middle_parts checked).1

theorem rejects_wrong_price : DiskCovering.N23.Lower.Geometry.OuterNormalCapPriceCertificate.checkMiddle
    { certificate with prices:={ prices with price:=1873/1000 } }=false := by native_decide

theorem rejects_wrong_extra_anchor : DiskCovering.N23.Lower.Geometry.OuterNormalCapPriceCertificate.checkMiddle
    { certificate with extraPatch:=DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceInput.patch64 }=false := by native_decide

noncomputable section

theorem np_bound {c a : ℝ} (hc : c∈physicalDomain U) (ha : a∈physicalDomain U) :
    pricedEnvelope .E U 0 c+pricedEnvelope .J U 0 (max c a)/2≤
      508772/1000000-(price : ℝ)*(c+a) := by
  have h:=DiskCovering.N23.Lower.Geometry.OuterNormalCapPriceCertificate.np_bound prices_checked hc ha
  change _≤(DiskCovering.N23.Lower.Geometry.OuterNormalCapPriceCertificate.middleNPCap : ℝ)-(price : ℝ)*(c+a) at h
  simpa only [DiskCovering.N23.Lower.Geometry.OuterNormalCapPriceCertificate.middleNPCap,Rat.cast_div,Rat.cast_ofNat] using h

theorem paired_middle_normal_bound {a : Fin 5→ℝ} {w z γ : ℝ}
    (ha : ∀i,a i∈physicalDomain U) (hw : w∈physicalDomain U) (hz : z∈physicalDomain U)
    (hresource : 1-5*(gapCap : ℝ)≤(∑i,a i)+w+z+γ)
    (hcap : a 0+w+γ≤27/100) (hγ : γ≤1/6) :
    DiskCovering.N23.Lower.Geometry.FiveChargeCapPriceInput.pairedCapacity a w z≤99973/100000 := by
  have hr : (DiskCovering.N23.Lower.Geometry.OuterNormalCapPriceCertificate.resource : ℝ)≤(∑i,a i)+w+z+γ := by
    simpa only [DiskCovering.N23.Lower.Geometry.OuterNormalCapPriceCertificate.resource,Rat.cast_sub,Rat.cast_mul,
      Rat.cast_one,Rat.cast_ofNat] using hresource
  simpa only [DiskCovering.N23.Lower.Geometry.OuterNormalCapPriceCertificate.middleLimit,Rat.cast_div,Rat.cast_ofNat] using
    DiskCovering.N23.Lower.Geometry.OuterNormalCapPriceCertificate.paired_middle_sound checked ha hw hz hr hcap hγ

end
end DiskCovering.N23.Lower.Geometry.MiddleNormalCapPriceInput
