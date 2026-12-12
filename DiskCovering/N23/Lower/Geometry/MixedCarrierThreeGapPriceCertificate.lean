module

public import DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore

@[expose] public section

/-! The second four-mixed-edge incidence: H,E,H,E,E,E. The E between
the H carriers is used by two mixed edges, the two end E carriers by
one mixed edge and one half-normal edge, and the middle E by two half
normal edges. All four original E arcs remain separate. -/
namespace DiskCovering.N23.Lower.Geometry.MixedCarrierThreeGapPriceCertificate
open Root (U gapCap)

open DiskCovering.Energy.SupportCapacity
open scoped BigOperators

structure Certificate where
  isolated : DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.Certificate
  side : DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.Certificate
  middle : DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.Certificate
  deriving DecidableEq, Repr

def hPrice (d : Certificate) : ℚ := d.isolated.leftSlope.lo+d.side.leftSlope.lo
def isolatedPrice (d : Certificate) : ℚ := 2*d.isolated.rightSlope.lo
def sidePrice (d : Certificate) : ℚ := d.side.rightSlope.lo+d.side.normalSlope.lo/2
def middlePrice (d : Certificate) : ℚ := d.middle.normalSlope.lo
def intercept (d : Certificate) : ℚ :=
  2*DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.heIntercept d.isolated+
    2*DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.heIntercept d.side+
    DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.normalIntercept d.side+
    DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.normalIntercept d.middle
def budget (d : Certificate) : ℚ :=
  intercept d-hPrice d*(1-8*gapCap)+
    (hPrice d-isolatedPrice d)*gapCap+
    2*(hPrice d-sidePrice d)*gapCap+
    (hPrice d-middlePrice d)*gapCap

def Facts (d : Certificate) : Prop :=
  0≤hPrice d ∧ isolatedPrice d≤hPrice d ∧ sidePrice d≤hPrice d ∧
    middlePrice d≤hPrice d ∧ budget d≤499/500

instance (d : Certificate) : Decidable (Facts d) := by
  unfold Facts
  infer_instance

def check (d : Certificate) : Bool :=
  decide (Facts d) && DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.check d.isolated &&
    DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.check d.side && DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.check d.middle

theorem check_parts {d : Certificate} (h : check d=true) :
    Facts d ∧ DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.check d.isolated=true ∧
      DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.check d.side=true ∧ DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.check d.middle=true := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1.1,h.1.1.2,h.1.2,h.2⟩

noncomputable section

def capacity (x : Fin 2→ℝ) (a : ℝ) (b : Fin 2→ℝ) (c : ℝ) : ℝ :=
  DiskCovering.N23.Lower.Geometry.MixedCarrierCapacity.HE (x 0) a+DiskCovering.N23.Lower.Geometry.MixedCarrierCapacity.HE (x 1) a+
    DiskCovering.N23.Lower.Geometry.MixedCarrierCapacity.HE (x 1) (b 0)+DiskCovering.N23.Lower.Geometry.MixedCarrierCapacity.HE (x 0) (b 1)+
    (pricedEnvelope .E U 0 (b 0)+pricedEnvelope .E U 0 (b 1))/2+
    pricedEnvelope .E U 0 c

theorem sum_lines {d : Certificate} (h : check d=true)
    {x : Fin 2→ℝ} {a : ℝ} {b : Fin 2→ℝ} {c : ℝ}
    (hx : ∀i,x i∈physicalDomain U) (ha : a∈physicalDomain U)
    (hb : ∀i,b i∈physicalDomain U) (hc : c∈physicalDomain U) :
    capacity x a b c≤(intercept d : ℝ)-
      (hPrice d : ℝ)*(∑i,x i)-(isolatedPrice d : ℝ)*a-
      (sidePrice d : ℝ)*(∑i,b i)-(middlePrice d : ℝ)*c := by
  obtain ⟨_,hi,hs,hm⟩:=check_parts h
  have h₀:=DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.he_line hi (hx 0) ha
  have h₁:=DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.he_line hi (hx 1) ha
  have h₂:=DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.he_line hs (hx 1) (hb 0)
  have h₃:=DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.he_line hs (hx 0) (hb 1)
  have h₄:=DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.normal_line hs (hb 0)
  have h₅:=DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.normal_line hs (hb 1)
  have h₆:=DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.normal_line hm hc
  norm_num [capacity,intercept,hPrice,isolatedPrice,sidePrice,middlePrice,
    Fin.sum_univ_succ]
  nlinarith only [h₀,h₁,h₂,h₃,h₄,h₅,h₆]

theorem sound {d : Certificate} (h : check d=true)
    (hA : maxArc U≤(gapCap : ℝ))
    {x : Fin 2→ℝ} {a : ℝ} {b : Fin 2→ℝ} {c : ℝ}
    (hx : ∀i,x i∈physicalDomain U) (ha : a∈physicalDomain U)
    (hb : ∀i,b i∈physicalDomain U) (hc : c∈physicalDomain U)
    (hresource : 1-8*(gapCap : ℝ)≤(∑i,x i)+a+(∑i,b i)+c) :
    capacity x a b c≤499/500 := by
  obtain ⟨hp0,hia,hsb,hmc,hbd⟩:=(check_parts h).1
  have hp0' : (0 : ℝ)≤hPrice d := by exact_mod_cast hp0
  have hia' : (isolatedPrice d : ℝ)≤hPrice d := by exact_mod_cast hia
  have hsb' : (sidePrice d : ℝ)≤hPrice d := by exact_mod_cast hsb
  have hmc' : (middlePrice d : ℝ)≤hPrice d := by exact_mod_cast hmc
  have haA : a≤(gapCap : ℝ):=ha.2.trans hA
  have hcA : c≤(gapCap : ℝ):=hc.2.trans hA
  have hbA : (∑i,b i)≤2*(gapCap : ℝ) := by
    have hs:=Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin 2)))=>
      (hb i).2.trans hA)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using hs
  have hmass:=mul_le_mul_of_nonneg_left hresource hp0'
  have hpadA:=mul_le_mul_of_nonneg_left haA (sub_nonneg.mpr hia')
  have hpadB:=mul_le_mul_of_nonneg_left hbA (sub_nonneg.mpr hsb')
  have hpadC:=mul_le_mul_of_nonneg_left hcA (sub_nonneg.mpr hmc')
  have hline:=sum_lines h hx ha hb hc
  have hbudget : (budget d : ℝ)≤499/500 := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hbd
  unfold budget at hbudget
  push_cast at hbudget
  nlinarith only [hline,hmass,hpadA,hpadB,hpadC,hbudget]

end
end DiskCovering.N23.Lower.Geometry.MixedCarrierThreeGapPriceCertificate
