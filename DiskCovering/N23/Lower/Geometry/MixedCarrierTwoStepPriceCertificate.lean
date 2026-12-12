module

public import DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore
public import DiskCovering.Energy.SupportCapacity.SupportCapacityThirdTangent

@[expose] public section

/-! The H,H,E,E,E,E incidence uses one genuine H-H shared-point
bound, two complete mixed bounds, and three E-E shared-point bounds.
Each H contributes half of G, each end E half of F and one mixed edge,
and each middle E contributes F. Only the actual six owner arcs occur.
-/
namespace DiskCovering.N23.Lower.Geometry.MixedCarrierTwoStepPriceCertificate
open Root (U gapCap upperRadiusQ)

open DiskCovering.Energy.SupportCapacity
open scoped BigOperators

structure Certificate where
  mixed : DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.Certificate
  normal : DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.Certificate
  repeated : DiskCovering.Energy.SupportCapacity.TangentCertificate.Certificate
  deriving DecidableEq, Repr

def hPrice (d : Certificate) : ℚ := d.mixed.leftSlope.lo+d.repeated.price/2
def sidePrice (d : Certificate) : ℚ := d.mixed.rightSlope.lo+d.mixed.normalSlope.lo/2
def middlePrice (d : Certificate) : ℚ := d.normal.normalSlope.lo
def intercept (d : Certificate) : ℚ :=
  2*DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.heIntercept d.mixed+d.repeated.intercept+
    DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.normalIntercept d.mixed+
    2*DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.normalIntercept d.normal
def budget (d : Certificate) : ℚ :=
  intercept d-sidePrice d*(1-8*gapCap)+
    2*(sidePrice d-hPrice d)*gapCap+
    2*(sidePrice d-middlePrice d)*gapCap

def Facts (d : Certificate) : Prop :=
  d.repeated.kind=.G ∧ 0≤sidePrice d ∧ hPrice d≤sidePrice d ∧
    middlePrice d≤sidePrice d ∧ budget d≤4999/5000

instance (d : Certificate) : Decidable (Facts d) := by
  unfold Facts
  infer_instance

def check (d : Certificate) : Bool :=
  decide (Facts d) && DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.check d.mixed &&
    DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.check d.normal &&
      DiskCovering.Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap d.repeated

theorem check_parts {d : Certificate} (h : check d=true) :
    Facts d ∧ DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.check d.mixed=true ∧
      DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.check d.normal=true ∧
        DiskCovering.Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap d.repeated=true := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1.1,h.1.1.2,h.1.2,h.2⟩

noncomputable section

def capacity (x b c : Fin 2→ℝ) : ℝ :=
  (basicCapacity .G U (x 0)+basicCapacity .G U (x 1))/2+
    DiskCovering.N23.Lower.Geometry.MixedCarrierCapacity.HE (x 1) (b 0)+DiskCovering.N23.Lower.Geometry.MixedCarrierCapacity.HE (x 0) (b 1)+
    (pricedEnvelope .E U 0 (b 0)+pricedEnvelope .E U 0 (b 1))/2+
    pricedEnvelope .E U 0 (c 0)+pricedEnvelope .E U 0 (c 1)

theorem sum_lines {d : Certificate} (h : check d=true)
    (hA : maxArc U≤(gapCap : ℝ)) {x b c : Fin 2→ℝ}
    (hx : ∀i,x i∈physicalDomain U) (hb : ∀i,b i∈physicalDomain U)
    (hc : ∀i,c i∈physicalDomain U) :
    capacity x b c≤(intercept d : ℝ)-
      (hPrice d : ℝ)*(∑i,x i)-(sidePrice d : ℝ)*(∑i,b i)-
      (middlePrice d : ℝ)*(∑i,c i) := by
  obtain ⟨hf,hm,hn,hg⟩:=check_parts h
  have hkind : DiskCovering.Energy.SupportCapacity.ThirdRadius.Admissible d.repeated.kind := by
    rw [hf.1]
    decide
  have hU : (upperRadiusQ : ℝ)<1/3 := by
    change U<1/3
    linarith [DiskCovering.N23.Lower.Geometry.EarCurvature.upper_lt_quarter]
  have h₀:=DiskCovering.Energy.SupportCapacity.TangentCertificate.sound_third hg hU hkind hA (hx 0)
  have h₁:=DiskCovering.Energy.SupportCapacity.TangentCertificate.sound_third hg hU hkind hA (hx 1)
  rw [hf.1] at h₀ h₁
  change basicCapacity .G U (x 0) ≤ _ at h₀
  change basicCapacity .G U (x 1) ≤ _ at h₁
  have h₂:=DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.he_line hm (hx 1) (hb 0)
  have h₃:=DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.he_line hm (hx 0) (hb 1)
  have h₄:=DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.normal_line hm (hb 0)
  have h₅:=DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.normal_line hm (hb 1)
  have h₆:=DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.normal_line hn (hc 0)
  have h₇:=DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.normal_line hn (hc 1)
  norm_num [capacity,intercept,hPrice,sidePrice,middlePrice,Fin.sum_univ_succ]
  nlinarith only [h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇]

theorem sound {d : Certificate} (h : check d=true)
    (hA : maxArc U≤(gapCap : ℝ)) {x b c : Fin 2→ℝ}
    (hx : ∀i,x i∈physicalDomain U) (hb : ∀i,b i∈physicalDomain U)
    (hc : ∀i,c i∈physicalDomain U)
    (hresource : 1-8*(gapCap : ℝ)≤(∑i,x i)+(∑i,b i)+(∑i,c i)) :
    capacity x b c≤4999/5000 := by
  obtain ⟨_,hp0,hpx,hpc,hbd⟩:=(check_parts h).1
  have hp0' : (0 : ℝ)≤sidePrice d := by exact_mod_cast hp0
  have hpx' : (hPrice d : ℝ)≤sidePrice d := by exact_mod_cast hpx
  have hpc' : (middlePrice d : ℝ)≤sidePrice d := by exact_mod_cast hpc
  have pair_upper (a : Fin 2→ℝ) (ha : ∀i,a i∈physicalDomain U) :
      (∑i,a i)≤2*(gapCap : ℝ) := by
    have hs:=Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin 2)))=>
      (ha i).2.trans hA)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using hs
  have hmass:=mul_le_mul_of_nonneg_left hresource hp0'
  have hpadX:=mul_le_mul_of_nonneg_left (pair_upper x hx) (sub_nonneg.mpr hpx')
  have hpadC:=mul_le_mul_of_nonneg_left (pair_upper c hc) (sub_nonneg.mpr hpc')
  have hline:=sum_lines h hA hx hb hc
  have hbudget : (budget d : ℝ)≤4999/5000 := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hbd
  unfold budget at hbudget
  push_cast at hbudget
  nlinarith only [hline,hmass,hpadX,hpadC,hbudget]

end
end DiskCovering.N23.Lower.Geometry.MixedCarrierTwoStepPriceCertificate
