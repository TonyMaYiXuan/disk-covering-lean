module

public import DiskCovering.N21.Lower.Classification.MarkedCalculus
public import DiskCovering.N21.Lower.Classification.ScalarPointCertificate
public import DiskCovering.Energy.SupportCapacity.SupportCapacityMarkedPointCertificate

@[expose] public section

namespace DiskCovering.N21.Lower.Classification.Capacity.MarkedPointCertificate

open DiskCovering.N21.Lower.Classification.Capacity.MarkedCalculus DiskCovering.N21.Lower.Classification.Capacity.RadialCalculus
open DiskCovering.N21.Lower.Classification.Capacity.ScalarPointCertificate (rationalU rationalCap rationalU_cast)

export Energy.SupportCapacity.MarkedPointCertificate (Certificate)

abbrev check := Energy.SupportCapacity.MarkedPointCertificate.check rationalU rationalCap

theorem base_checked (c : Certificate) (hc : check c = true) :
    DiskCovering.N21.Lower.Classification.Capacity.ScalarPointCertificate.check c.base = true :=
  Energy.SupportCapacity.MarkedPointCertificate.base_checked
    (r := rationalU) (cap := rationalCap) (c := c) hc

theorem check_sound (c : Certificate) (hc : check c = true) :
    CapacityLine (if c.double then .markedDouble else .markedSingle)
      (c.price : ℝ) (c.intercept : ℝ) := by
  have hcap : Real.arcsin (rationalU : ℝ) / Real.pi ≤ (rationalCap : ℝ) := by
    simpa [rationalU_cast, rationalCap, arcCap] using DiskCovering.N21.Lower.Classification.Capacity.ScalarPointCertificate.cap_bound
  cases hdouble : c.double
  · intro x hx
    have hxM : x ∈ markedDomain U := ⟨⟨hx.1, hx.2.1⟩, hx.2.2 (Or.inl rfl)⟩
    have h := Energy.SupportCapacity.MarkedPointCertificate.check_sound
      (by norm_num [rationalU]) (by norm_num [rationalU]) hcap c hc x
      (by simpa only [rationalU_cast] using hxM)
    simpa only [hdouble, Bool.false_eq_true, ite_false, rationalU_cast, markedSingle_at_U]
      using h
  · intro x hx
    have hxM : x ∈ markedDomain U := ⟨⟨hx.1, hx.2.1⟩, hx.2.2 (Or.inr (Or.inl rfl))⟩
    have h := Energy.SupportCapacity.MarkedPointCertificate.check_sound
      (by norm_num [rationalU]) (by norm_num [rationalU]) hcap c hc x
      (by simpa only [rationalU_cast] using hxM)
    simpa only [hdouble, ite_true, rationalU_cast, markedDouble_at_U hxM.1] using h

end DiskCovering.N21.Lower.Classification.Capacity.MarkedPointCertificate
